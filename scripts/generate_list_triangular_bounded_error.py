"""Generate uncompiled H=318/329 wrappers with coordinatewise error budgets.

The complete matrix equalities are reused from ListBlocked.valid. Only the new
integer margins and denominator-scaled endpoint bounds are recomputed. This is
source generation and exact Python replay, never a Lean certification claim.
"""

from pathlib import Path
from fractions import Fraction
import argparse
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def generate(name, row_width):
    cp = ROOT/'certificates'/(name+'.json')
    tp = ROOT/'certificates_triangular_dual'/(name+'.json')
    ep = ROOT/'certificates_triangular_bounded_error'/(name+'.json')
    c, t, e = (json.loads(p.read_text()) for p in (cp,tp,ep))
    n = c['degree']+1
    H, denominator = int(e['height']), int(e['error_denominator'])
    nums = list(map(int,e['error_numerators']))
    coeffs, q = list(map(int,c['m'])),list(map(int,t['q']))
    dual = [list(map(int,r)) for r in t['dual']]
    lo,hi = map(Fraction,c['interval'])
    N = int(c['N'])
    assert len(nums) == n and denominator > 0 and min(nums) >= 0
    factor = denominator**2 + sum(x*x for x in nums)
    assert all(factor*H**2*sum(r[j]**2 for r in dual) < denominator**2*q[j]**2 for j in range(n))
    assert all((denominator*coeffs[i]-nums[i])*lo.denominator**i <= denominator*N*lo.numerator**i
               and denominator*N*hi.numerator**i <= (denominator*coeffs[i]+nums[i])*hi.denominator**i
               for i in range(n))
    assert factor == int(e['error_factor_numerator'])
    assert denominator**2 == int(e['error_factor_denominator'])
    old = 'Feigenbaum.TriangularDualCertificates.'+''.join(x.title() for x in name.split('_'))+'ListBlocked'
    ns = old+'BoundedError'
    header = f'''namespace {ns}
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
'''
    sources, modules = [], []

    def write(suffix, imports, body):
        module = ns+('.'+suffix if suffix else '')
        path = ROOT/'lean'/(module.replace('.','/')+'.lean')
        path.parent.mkdir(parents=True,exist_ok=True)
        text = ''.join('import '+i+'\n' for i in imports)
        text += '-- GENERATED CANDIDATE: NOT LEAN CERTIFIED UNTIL A SUCCESSFUL TRUST-ZERO AUDIT.\n'
        text += header+body+'end '+ns+'\n'
        auditpath = ROOT/'results/lean_final_audit.json'
        if path.exists() and auditpath.exists():
            oldhash = sha(path)
            audits = json.loads(auditpath.read_text())
            if any(a.get('module') == module and a.get('exit_code') == 0 and
                   a.get('source_sha256') == oldhash for a in audits):
                assert hashlib.sha256(text.encode()).hexdigest() == oldhash, module
        path.write_text(text)
        sources.append(dict(module=module,path=str(path.relative_to(ROOT)),sha256=sha(path),
                            bytes=path.stat().st_size,status='generated_uncompiled'))
        modules.append(module)
        return module

    data = f'''noncomputable def errorNumeratorsList : List ℕ := [{', '.join(map(str,nums))}]
noncomputable def errorNumerators : Fin {n} → ℕ :=
  ListBackedMatrix.asFin errorNumeratorsList (by decide +kernel)
noncomputable def data : BoundedErrorTriangularData {n} :=
  BoundedErrorTriangularData.ofCertificate {old}.data {H} {denominator} errorNumerators
'''
    dm = write('Data',[old,'Feigenbaum.BoundedErrorTriangularPolynomial'],data)
    aux = []
    for start in range(0,n,row_width):
        rw = min(row_width,n-start)
        idx = f'(⟨{start}+r.val, by omega⟩ : Fin {n})'
        body = f'''theorem margin_block_{start} : ∀ r : Fin {rw},
    ((((data.errorDenom^2 + ∑ i, data.errorNumerators i^2)*data.H^2 : ℕ) : ℤ) *
      (∑ t, data.dual t {idx}^2)) < (data.errorDenom : ℤ)^2*(data.q {idx})^2 := by decide +kernel
theorem error_block_{start} : ∀ r : Fin {rw},
    ((data.errorDenom : ℤ)*data.coeffs {idx}-(data.errorNumerators {idx} : ℤ))*data.lo_den^{idx}.val ≤
      (data.errorDenom : ℤ)*(data.N : ℤ)*data.lo_num^{idx}.val ∧
    (data.errorDenom : ℤ)*(data.N : ℤ)*data.hi_num^{idx}.val ≤
      ((data.errorDenom : ℤ)*data.coeffs {idx}+(data.errorNumerators {idx} : ℤ))*data.hi_den^{idx}.val := by decide +kernel
#print axioms margin_block_{start}
#print axioms error_block_{start}
'''
        aux.append(write('Auxiliary'+str(start),[dm],body))
    out = ''
    for tag in ['margin','error']:
        formula = ('''((((data.errorDenom^2 + ∑ i, data.errorNumerators i^2)*data.H^2 : ℕ) : ℤ) *
      (∑ t, data.dual t j^2)) < (data.errorDenom : ℤ)^2*(data.q j)^2''' if tag == 'margin' else
                   '''((data.errorDenom : ℤ)*data.coeffs j-(data.errorNumerators j : ℤ))*data.lo_den^j.val ≤
      (data.errorDenom : ℤ)*(data.N : ℤ)*data.lo_num^j.val ∧
    (data.errorDenom : ℤ)*(data.N : ℤ)*data.hi_num^j.val ≤
      ((data.errorDenom : ℤ)*data.coeffs j+(data.errorNumerators j : ℤ))*data.hi_den^j.val''')
        out += f'theorem {tag}_check : ∀ j : Fin {n}, {formula} := by\n  intro j\n  fin_cases j\n'
        for j in range(n):
            start = j//row_width*row_width
            rw = min(row_width,n-start)
            out += f'  · exact {tag}_block_{start} ({j-start} : Fin {rw})\n'
    out += f'''theorem valid : data.Valid := by
  exact BoundedErrorTriangularData.ofCertificate_valid {old}.data {old}.valid
    {H} {denominator} errorNumerators (by decide +kernel) margin_check error_check

theorem excludes (x : ℝ) (hx : data.lower ≤ x ∧ x ≤ data.upper)
    (P : Polynomial ℤ) (hP : P ≠ 0) (hd : P.natDegree ≤ {n-1})
    (hh : (∑ i : Fin {n}, (P.coeff i.val : ℝ)^2) ≤ ({H} : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) x ≠ 0 :=
  data.polynomial_excludes valid x hx P hP (Nat.lt_succ_of_le hd) hh
#print axioms valid
#print axioms excludes
'''
    write('',aux,out)
    record = dict(source_json=name+'.json',degree=n-1,height=H,error_denominator=denominator,
                  module=ns,matrix_dependency=old,row_width=row_width,
                  status='generated_uncompiled',lean_kernel_checked=False,
                  enclosure_status='conditional on the exact original real interval',
                  input_sources=[dict(path=str(p.relative_to(ROOT)),sha256=sha(p)) for p in (cp,tp,ep)],
                  exact_python_checks=dict(all_strict_margins=True,all_scaled_endpoint_bounds=True,
                                           numerator_count=True,error_factor=True),
                  modules=modules,sources=sources,bytes=sum(s['bytes'] for s in sources),
                  intended_verification=['python3','scripts/verify_lean.py','--trust-zero','--timeout','300',
                                         '--output','results/list_blocked_bounded_error_'+name+'_lean_audit.json',ns])
    target = ROOT/'results'/('list_blocked_bounded_error_'+name+'_generation.json')
    target.write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps({k:v for k,v in record.items() if k not in ['modules','sources']}),flush=True)


if __name__ == '__main__':
    sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('names',nargs='+')
    parser.add_argument('--row-width',type=int,default=8)
    args = parser.parse_args()
    if args.row_width <= 0:
        parser.error('row width must be positive')
    for name in args.names:
        generate(name,args.row_width)
