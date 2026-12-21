"""Generate bounded, literal-list-backed Horner proof obligations.

Generation and Python checks are NOT Lean certification. The generated source
uses the already proved HornerMatrix.mul_sound_cached theorem, checks every
cached integer in Lean, and never uses native_decide or additional axioms.

Columns are encoded in small blocks. Numeric left-row checks are independently
compiled in small row blocks. Thus no witness has the full 121-column radix
length of the previous degree-120 candidate. All modules, including the final
conditional polynomial theorem, are generated; none is imported by the main
certified entry point automatically.
"""

from pathlib import Path
from fractions import Fraction
import argparse
import hashlib
import json
import sys
import time

ROOT = Path(__file__).resolve().parents[1]


def integer(x):
    x = int(x)
    return hex(x) if x >= 0 else "(-" + hex(-x) + ")"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def matrix(rows, name):
    n = len(rows[0])
    text = ""
    for i, row in enumerate(rows):
        text += f"noncomputable def {name}Row{i} : List ℤ :=\n  ["
        text += ",\n   ".join(map(integer, row)) + "]\n"
    text += f"noncomputable def {name} : ListBackedMatrix.Matrix {len(rows)} {n} where\n"
    text += "  rows := [" + ", ".join(f"{name}Row{i}" for i in range(len(rows))) + "]\n"
    text += "  outer_length := by decide +kernel\n  row_lengths := by decide +kernel\n"
    return text


def vector(xs, name):
    return (f"noncomputable def {name}List : List ℤ :=\n  [" +
            ",\n   ".join(map(integer, xs)) + "]\n" +
            f"noncomputable def {name} : Fin {len(xs)} → ℤ :=\n" +
            f"  ListBackedMatrix.asFin {name}List (by decide +kernel)\n")


def encode(row, bits):
    value = 0
    for digit in reversed(row):
        value = (value << bits) + digit
    return value


def maxabs(rows):
    return max(abs(x) for row in rows for x in row)


def exact_product(a, b):
    return [[sum(x*y for x, y in zip(row, column)) for column in zip(*b)] for row in a]


def generate(name, column_width, row_width):
    started = time.monotonic()
    cp = ROOT / 'certificates' / (name + '.json')
    dp = ROOT / 'certificates_triangular_dual' / (name + '.json')
    c, d = json.loads(cp.read_text()), json.loads(dp.read_text())
    n = c['degree'] + 1
    b = [list(map(int, r)) for r in c['reduced_basis']]
    inverse = [list(map(int, r)) for r in c['U_inverse']]
    dual = [list(map(int, r)) for r in d['dual']]
    coeffs, q = list(map(int, c['m'])), list(map(int, d['q']))
    height, scale = int(d['height']), int(c['N'])
    lo, hi = map(Fraction, c['interval'])
    assert len(b) == len(inverse) == len(q) == len(coeffs) == n
    assert all(len(r) == n+1 for r in b)
    assert all(len(r) == n for r in inverse)
    assert len(dual) == n+1 and all(len(r) == n for r in dual)
    assert lo >= 0 and lo <= hi and scale > 0 and height > 0
    recovery = [[int(i == j) for j in range(n)] + [coeffs[i]] for i in range(n)]
    assert exact_product(inverse, b) == recovery
    product = exact_product(b, dual)
    assert all(product[i][j] == (q[j] if i == j else 0)
               for i in range(n) for j in range(i, n))
    margins = [q[j]**2 - (n+1)*height**2*sum(r[j]**2 for r in dual) for j in range(n)]
    assert min(margins) > 0
    assert all((coeffs[i]-1)*lo.denominator**i <= scale*lo.numerator**i and
               scale*hi.numerator**i <= (coeffs[i]+1)*hi.denominator**i for i in range(n))
    basename = ''.join(x.title() for x in name.split('_')) + 'ListBlocked'
    ns = 'Feigenbaum.TriangularDualCertificates.' + basename
    folder = ROOT / 'lean' / ns.replace('.', '/')
    folder.mkdir(parents=True, exist_ok=True)
    modules, source_rows, block_rows = [], [], []
    header = (f'namespace {ns}\nopen scoped BigOperators\n'
              'set_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n'
              'set_option Elab.async false\n')

    def write(module, imports, body, nested=None):
        fullname = ns + ('.' + module if module else '')
        path = ROOT / 'lean' / (fullname.replace('.', '/') + '.lean')
        path.parent.mkdir(parents=True, exist_ok=True)
        text = ''.join('import ' + imp + '\n' for imp in imports)
        text += '-- GENERATED CANDIDATE: NOT LEAN CERTIFIED UNTIL A SUCCESSFUL TRUST-ZERO AUDIT.\n'
        text += header
        if nested:
            text += 'namespace ' + nested + '\n'
        text += body
        if nested:
            text += 'end ' + nested + '\n'
        text += 'end ' + ns + '\n'
        if path.exists():
            # A new generator must not silently replace a certified artifact.
            old_hash = sha(path)
            audit = ROOT / 'results/lean_final_audit.json'
            if audit.exists():
                old = json.loads(audit.read_text())
                rows = old if isinstance(old, list) else old.get('modules', [])
                if any(r.get('module') == fullname and r.get('exit_code') == 0 and
                       r.get('source_sha256') == old_hash for r in rows):
                    assert hashlib.sha256(text.encode()).hexdigest() == old_hash, fullname
        path.write_text(text)
        modules.append(fullname)
        source_rows.append(dict(module=fullname, path=str(path.relative_to(ROOT)),
                                bytes=path.stat().st_size, sha256=sha(path),
                                status='generated_uncompiled'))
        return fullname

    base = matrix(b, 'basis') + matrix(inverse, 'inverse') + vector(coeffs, 'coeffs') + vector(q, 'q')
    base += f'noncomputable def basisBound : ℤ := {integer(maxabs(b))}\n'
    base += f'noncomputable def inverseBound : ℤ := {integer(maxabs(inverse))}\n'
    base_module = write('BaseData', ['Feigenbaum.ListBackedMatrix'], base)
    dual_module = write('DualData', ['Feigenbaum.ListBackedMatrix'], matrix(dual, 'dual'))
    data = f'''noncomputable def data : TriangularDualData {n} where
  lo_num := {integer(lo.numerator)}
  lo_den := {integer(lo.denominator)}
  hi_num := {integer(hi.numerator)}
  hi_den := {integer(hi.denominator)}
  N := {scale}
  H := {height}
  q := q
  coeffs := coeffs
  rows := basis.toFin
  inverse := inverse.toFin
  dual := dual.toFin

noncomputable def recovery (i : Fin {n}) (j : Fin {n+1}) : ℤ :=
  if j.val = {n} then data.coeffs i else if i.val = j.val then 1 else 0
'''
    data_module = write('Data', [base_module, dual_module, 'Feigenbaum.TriangularDualPolynomial',
                                  'Mathlib.Tactic.FinCases'], data)
    shared = f'''theorem basis_bound : ∀ i k, |basis.toFin i k| ≤ basisBound := by decide +kernel
theorem inverse_bound : ∀ i k, |inverse.toFin i k| ≤ inverseBound := by decide +kernel
theorem basis_bound_nonneg : 0 ≤ basisBound := by decide +kernel
theorem inverse_bound_nonneg : 0 ≤ inverseBound := by decide +kernel
theorem scalar_checks :
  0 ≤ data.lo_num ∧ 0 < data.lo_den ∧ 0 < data.hi_den ∧
  data.lo_num*data.hi_den ≤ data.hi_num*data.lo_den ∧ 0 < data.N := by decide +kernel
#print axioms basis_bound
#print axioms inverse_bound
#print axioms scalar_checks
'''
    shared_module = write('SharedChecks', [data_module], shared)
    complete = {'Recover': [], 'Tri': []}
    for tag, a, full_b, full_r, left_name, right_name, width, bound_name in [
        ('Recover', inverse, b, recovery, 'inverse', 'basis', n+1, 'inverse'),
        ('Tri', b, dual, product, 'basis', 'dual', n, 'basis'),
    ]:
        inner = len(full_b)
        for col in range(0, width, column_width):
            cw = min(column_width, width-col)
            blockname = tag + 'C' + str(col)
            right = [r[col:col+cw] for r in full_b]
            target = [r[col:col+cw] for r in full_r]
            abound, bbound, rbound = maxabs(a), maxabs(right), maxabs(target)
            budget = inner*abound*bbound+rbound
            bits = max(2, budget.bit_length())
            radix = 1 << bits
            v, w = [encode(r, bits) for r in right], [encode(r, bits) for r in target]
            assert budget < radix and radix > 1
            assert all(sum(x*y for x, y in zip(row, v)) == y for row, y in zip(a, w))
            setup = f'def columnIndex (j : Fin {cw}) : Fin {width} := ⟨{col}+j.val, by omega⟩\n'
            setup += matrix(right, 'right') + matrix(target, 'target') + vector(v, 'v') + vector(w, 'w')
            setup += f'''noncomputable def radix : ℤ := {integer(radix)}
noncomputable def boundB : ℤ := {integer(bbound)}
noncomputable def boundR : ℤ := {integer(rbound)}
theorem radix_gt_one : 1 < radix := by decide +kernel
theorem boundB_nonneg : 0 ≤ boundB := by decide +kernel
theorem right_bound : ∀ k j, |right.toFin k j| ≤ boundB := by decide +kernel
theorem target_bound : ∀ i j, |target.toFin i j| ≤ boundR := by decide +kernel
theorem radix_size : ({inner} : ℤ)*{bound_name}Bound*boundB+boundR < radix := by decide +kernel
theorem right_matches : ∀ k j, right.toFin k j = {right_name}.toFin k (columnIndex j) := by decide +kernel
theorem v_matches : ∀ k, v k = HornerMatrix.horner radix (List.ofFn (right.toFin k)) := by
  simp only [right.ofFn_row]
  decide +kernel
theorem w_matches : ∀ i, w i = HornerMatrix.horner radix (List.ofFn (target.toFin i)) := by
  simp only [target.ofFn_row]
  decide +kernel
'''
            if tag == 'Recover':
                setup += 'theorem target_matches : ∀ i j, target.toFin i j = recovery i (columnIndex j) := by decide +kernel\n'
            else:
                setup += '''theorem target_diagonal : ∀ j, target.toFin (columnIndex j) j = data.q (columnIndex j) := by decide +kernel
theorem target_upper : ∀ i j, i < columnIndex j → target.toFin i j = 0 := by decide +kernel
'''
            setup += '#print axioms right_matches\n#print axioms v_matches\n#print axioms w_matches\n'
            setup_module = write(blockname+'.Setup', [shared_module], setup, blockname)
            row_modules = []
            for row in range(0, n, row_width):
                rw = min(row_width, n-row)
                idx = f'(⟨{row}+r.val, by omega⟩ : Fin {n})'
                body = f'''theorem dot_block_{row} : ∀ r : Fin {rw},
    FastIntMatrix.dot ({left_name}.row {idx}) vList = w {idx} := by decide +kernel
#print axioms dot_block_{row}
'''
                row_modules.append(write(blockname+'.Rows'+str(row), [setup_module], body, blockname))
            finish = f'''theorem dot_check : ∀ i : Fin {n}, FastIntMatrix.dot ({left_name}.row i) vList = w i := by
  intro i
  fin_cases i
'''
            for row in range(n):
                start = row//row_width*row_width
                rw = min(row_width, n-start)
                finish += f'  · exact dot_block_{start} ({row-start} : Fin {rw})\n'
            finish += f'''theorem sum_check : ∀ i : Fin {n}, (∑ k, {left_name}.toFin i k * v k) = w i := by
  have hvlist : List.ofFn v = vList := ListBackedMatrix.ofFn_asFin _ _
  intro i
  rw [← FastIntMatrix.dot_ofFn, {left_name}.ofFn_row, hvlist]
  exact dot_check i

theorem checked : ∀ i : Fin {n}, ∀ j : Fin {cw},
    (∑ k, {left_name}.toFin i k * {right_name}.toFin k (columnIndex j)) = '''
            finish += 'recovery i (columnIndex j)' if tag == 'Recover' else 'target.toFin i j'
            finish += f''' := by
  have h := HornerMatrix.mul_sound_cached {left_name}.toFin right.toFin target.toFin
    radix {bound_name}Bound boundB boundR v w
    radix_gt_one {bound_name}_bound_nonneg boundB_nonneg
    {bound_name}_bound right_bound target_bound radix_size v_matches w_matches sum_check
  intro i j
  simpa only [right_matches{', target_matches' if tag == 'Recover' else ''}] using h i j
#print axioms checked
'''
            cm = write(blockname+'.Complete', row_modules, finish, blockname)
            complete[tag].append((col, cw, blockname, cm))
            block_rows.append(dict(kind=tag, column_start=col, column_count=cw,
                                   inner_dimension=inner, row_count=n, base_bits=bits,
                                   max_witness_bits=max(abs(x).bit_length() for x in v+w),
                                   witness_hex_digits=sum(len(hex(abs(x)))-2 for x in v+w),
                                   checked_scalar_products=n*inner,
                                   python_radix_witness_replay=True,
                                   lean_status='generated_uncompiled', module=cm))
    auxiliary_modules = []
    for start in range(0, n, row_width):
        rw = min(row_width, n-start)
        idx = f'(⟨{start}+r.val, by omega⟩ : Fin {n})'
        body = f'''theorem margin_block_{start} : ∀ r : Fin {rw},
    (((({n}+1)*data.H^2 : ℕ) : ℤ)*(∑ t, data.dual t {idx}^2)) < (data.q {idx})^2 := by decide +kernel
theorem error_block_{start} : ∀ r : Fin {rw},
    (data.coeffs {idx}-1)*data.lo_den^{idx}.val ≤ (data.N : ℤ)*data.lo_num^{idx}.val ∧
    (data.N : ℤ)*data.hi_num^{idx}.val ≤ (data.coeffs {idx}+1)*data.hi_den^{idx}.val := by decide +kernel
#print axioms margin_block_{start}
#print axioms error_block_{start}
'''
        auxiliary_modules.append(write('Auxiliary'+str(start), [data_module], body))
    aggregate_imports = [r[3] for tag in complete.values() for r in tag] + auxiliary_modules
    agg = f'''theorem recovery_check : ∀ i : Fin {n}, ∀ j : Fin {n+1},
    (∑ k, data.inverse i k * data.rows k j) = recovery i j := by
  intro i j
  fin_cases j
'''
    for j in range(n+1):
        col, cw, block, _ = next(r for r in complete['Recover'] if r[0] <= j < r[0]+r[1])
        agg += f'  · exact {block}.checked i ({j-col} : Fin {cw})\n'
    agg += f'''theorem diagonal_check : ∀ j : Fin {n}, (∑ t, data.rows j t * data.dual t j) = data.q j := by
  intro j
  fin_cases j
'''
    for j in range(n):
        col, cw, block, _ = next(r for r in complete['Tri'] if r[0] <= j < r[0]+r[1])
        jj = f'({j-col} : Fin {cw})'
        agg += f'  · exact ({block}.checked ({j} : Fin {n}) {jj}).trans ({block}.target_diagonal {jj})\n'
    agg += f'''theorem upper_check : ∀ i j : Fin {n}, i < j → (∑ t, data.rows i t * data.dual t j) = 0 := by
  intro i j hij
  fin_cases j
'''
    for j in range(n):
        col, cw, block, _ = next(r for r in complete['Tri'] if r[0] <= j < r[0]+r[1])
        jj = f'({j-col} : Fin {cw})'
        agg += f'  · exact ({block}.checked i {jj}).trans ({block}.target_upper i {jj} hij)\n'
    for tag in ['margin', 'error']:
        formula = (f'(((({n}+1)*data.H^2 : ℕ) : ℤ)*(∑ t, data.dual t i^2)) < (data.q i)^2' if tag == 'margin'
                   else '(data.coeffs i-1)*data.lo_den^i.val ≤ (data.N : ℤ)*data.lo_num^i.val ∧\n'
                        '    (data.N : ℤ)*data.hi_num^i.val ≤ (data.coeffs i+1)*data.hi_den^i.val')
        agg += f'theorem {tag}_check : ∀ i : Fin {n}, {formula} := by\n  intro i\n  fin_cases i\n'
        for i in range(n):
            start = i//row_width*row_width
            rw = min(row_width, n-start)
            agg += f'  · exact {tag}_block_{start} ({i-start} : Fin {rw})\n'
    agg += f'''theorem valid : data.Valid := by
  rcases scalar_checks with ⟨h1,h2,h3,h4,h5⟩
  refine ⟨h1,h2,h3,h4,h5,?_,?_,diagonal_check,upper_check,margin_check,error_check⟩
  · intro i j
    simpa [recovery, Fin.ext_iff, Nat.ne_of_lt j.isLt] using recovery_check i j.castSucc
  · intro i
    simpa [recovery] using recovery_check i (Fin.last {n})

theorem excludes (x : ℝ) (hx : data.lower ≤ x ∧ x ≤ data.upper)
    (P : Polynomial ℤ) (hP : P ≠ 0) (hd : P.natDegree ≤ {n-1})
    (hh : (∑ i : Fin {n}, (P.coeff i.val : ℝ)^2) ≤ ({height} : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) x ≠ 0 :=
  data.polynomial_excludes valid x hx P hP (Nat.lt_succ_of_le hd) hh
#print axioms valid
#print axioms excludes
'''
    write('', aggregate_imports, agg)
    metadata = dict(
        source_json=name+'.json', degree=n-1, height=height,
        row_width=row_width, column_width=column_width, module=ns,
        status='generated_uncompiled', lean_kernel_checked=False,
        enclosure_status='conditional on the exact original real interval',
        input_sources=[dict(path=str(p.relative_to(ROOT)),sha256=sha(p)) for p in (cp,dp)],
        exact_python_checks=dict(dimensions=True, inverse_recovery=True,
                                 triangular_product=True, all_strict_margins=True,
                                 all_endpoint_bounds=True, radix_witnesses=True),
        full_recovery_entry_count=n*(n+1), full_triangular_entry_count=n*n,
        checked_scalar_products=sum(r['checked_scalar_products'] for r in block_rows),
        max_witness_bits=max(r['max_witness_bits'] for r in block_rows),
        generation_and_python_replay_seconds=round(time.monotonic()-started,6),
        modules=modules, sources=source_rows, blocks=block_rows,
        bytes=sum(r['bytes'] for r in source_rows),
        largest_witness_full_row_probe_module=max(block_rows,key=lambda r:r['max_witness_bits'])['module'].removesuffix('.Complete')+'.Rows'+str(max(0,(n//row_width-1)*row_width)),
        probe_selection='largest encoded witness, final full row block; cost is unmeasured',
        intended_verification=['python3','scripts/verify_lean.py',
                               '--trust-zero','--timeout','300','--output',
                               'results/list_blocked_'+name+'_lean_audit.json',ns])
    out = ROOT / 'results' / ('list_blocked_'+name+'_generation.json')
    out.write_text(json.dumps(metadata,indent=2)+'\n')
    (ROOT/'results'/('list_blocked_'+name+'_modules.json')).write_text(json.dumps(modules,indent=2)+'\n')
    print(json.dumps({k:v for k,v in metadata.items() if k not in ['modules','sources','blocks']}),flush=True)
    return metadata


if __name__ == '__main__':
    sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('names',nargs='+')
    parser.add_argument('--column-width',type=int,default=16)
    parser.add_argument('--row-width',type=int,default=8)
    args = parser.parse_args()
    if args.column_width <= 0 or args.row_width <= 0:
        parser.error('block widths must be positive')
    for name in args.names:
        generate(name,args.column_width,args.row_width)
