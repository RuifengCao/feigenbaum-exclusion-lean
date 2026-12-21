"""Untrusted fraction-free Gram-Schmidt certificate generator.

Lean checks the integer orthogonality, diagonal, margins and interval bounds;
the external generation algorithm is outside the proof's trust boundary.
"""
from pathlib import Path
from fractions import Fraction
from math import gcd, isqrt
from functools import reduce
import argparse, json, sys, time

ROOT = Path(__file__).resolve().parents[1]


def integer(x):
    return str(x) if x >= 0 else f'({x})'


def vector(xs):
    return '![' + ',\n  '.join(integer(x) for x in xs) + ']'


def triangular_dual(B):
    """Bareiss elimination on [B B^T | B], followed by row gcd reduction."""
    n = len(B)
    M = [[sum(x*y for x, y in zip(B[i], B[j])) for j in range(n)] + B[i][:]
         for i in range(n)]
    previous = 1
    columns = []
    q = []
    for k in range(n):
        pivot = M[k][k]
        assert pivot > 0
        column = M[k][n:]
        g = reduce(gcd, column)
        column = [x//g for x in column]
        columns.append(column)
        q.append(sum(x*y for x, y in zip(B[k], column)))
        assert all(sum(x*y for x, y in zip(B[i], column)) == 0 for i in range(k))
        for i in range(k+1, n):
            multiplier = M[i][k]
            for j in range(k+1, 2*n+1):
                numerator = pivot*M[i][j] - multiplier*M[k][j]
                value, remainder = divmod(numerator, previous)
                assert remainder == 0, 'Bareiss division was not exact'
                M[i][j] = value
            M[i][k] = 0
        previous = pivot
    return [list(row) for row in zip(*columns)], q


def generate(name, emit_lean=True):
    start = time.monotonic()
    source = ROOT/'certificates'/(name+'.json')
    c = json.loads(source.read_text())
    n = c['degree']+1
    B = [list(map(int, row)) for row in c['reduced_basis']]
    V = [list(map(int, row)) for row in c['U_inverse']]
    C, q = triangular_dual(B)
    norms = [sum(row[j]**2 for row in C) for j in range(n)]
    H = min(isqrt((qj*qj-1)//((n+1)*sj)) for qj, sj in zip(q, norms))
    old_manifest = json.loads((ROOT/'results/lean_matrix_manifest.json').read_text())
    original = int(next(r['height'] for r in old_manifest if r['json'] == source.name))
    assert H >= original > 0
    assert all((n+1)*H*H*sj < qj*qj for qj, sj in zip(q, norms))
    ns = ''.join(x.title() for x in name.split('_'))
    full = 'Feigenbaum.TriangularDualCertificates.'+ns
    payload = dict(source_json=source.name, degree=n-1, height=str(H),
        original_height=str(original), q=list(map(str,q)),
        dual=[[str(x) for x in row] for row in C], method='primitive integer triangular dual via Bareiss',
        max_dual_decimal_digits=max(len(str(abs(x))) for row in C for x in row),
        max_q_decimal_digits=max(len(str(x)) for x in q),
        generation_seconds=round(time.monotonic()-start,6))
    d = ROOT/'certificates_triangular_dual'
    d.mkdir(exist_ok=True)
    target = d/(name+'.json')
    target.write_text(json.dumps(payload,indent=2)+'\n')
    row = dict(source_json=source.name, certificate=str(target.relative_to(ROOT)),
        module=full, degree=n-1, height=str(H), original_height=str(original),
        status='generated_not_certified', max_dual_decimal_digits=payload['max_dual_decimal_digits'],
        max_q_decimal_digits=payload['max_q_decimal_digits'],
        generation_seconds=payload['generation_seconds'], json_bytes=target.stat().st_size)
    if emit_lean:
        lo, hi = map(Fraction,c['interval'])
        s = ('import Feigenbaum.TriangularDualPolynomial\nset_option maxHeartbeats 0\n'
             'set_option maxRecDepth 1000000\nset_option Elab.async false\nnamespace '+full+'\n')
        for field,mat,width in [('rows',B,n+1),('inverse',V,n),('dual',C,n)]:
            for i,r in enumerate(mat):
                s += f'private noncomputable def {field}_{i} : Fin {width} → ℤ :=\n  {vector(r)}\n'
        s += f'''noncomputable def data : TriangularDualData {n} where
  lo_num := {lo.numerator}
  lo_den := {lo.denominator}
  hi_num := {hi.numerator}
  hi_den := {hi.denominator}
  N := {c['N']}
  H := {H}
  q := {vector(q)}
  coeffs := {vector(list(map(int,c['m'])))}
'''
        for field,count in [('rows',n),('inverse',n),('dual',n+1)]:
            s += '  '+field+' := !['+', '.join(field+'_'+str(i) for i in range(count))+']\n'
        s += f'''
theorem valid : data.Valid := by decide +kernel

open scoped BigOperators
theorem excludes (x : ℝ) (hx : data.lower ≤ x ∧ x ≤ data.upper)
    (P : Polynomial ℤ) (hP : P ≠ 0) (hd : P.natDegree ≤ {n-1})
    (hh : (∑ i : Fin {n}, (P.coeff i.val : ℝ)^2) ≤ ({H} : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) x ≠ 0 :=
  data.polynomial_excludes valid x hx P hP (Nat.lt_succ_of_le hd) hh
#print axioms valid
#print axioms excludes
end {full}
'''
        p = ROOT/'lean/Feigenbaum/TriangularDualCertificates'/(ns+'.lean')
        p.parent.mkdir(exist_ok=True)
        p.write_text(s)
        row['lean_bytes'] = p.stat().st_size
    manifest = ROOT/'results/lean_triangular_dual_manifest.json'
    items = json.loads(manifest.read_text()) if manifest.exists() else []
    items = [r for r in items if r['source_json'] != row['source_json']] + [row]
    manifest.write_text(json.dumps(items,indent=2)+'\n')
    print(json.dumps(row),flush=True)


if __name__ == '__main__':
    sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser()
    parser.add_argument('names',nargs='+')
    parser.add_argument('--no-lean',action='store_true')
    args = parser.parse_args()
    for name in args.names:
        generate(name,not args.no_lean)
