"""Generate an integer right-inverse certificate; Lean must check every identity.
The l2 height may be weaker than the LDL certificate's height.
"""
from pathlib import Path
from fractions import Fraction
from math import isqrt
import sys,json,hashlib
ROOT=Path(__file__).resolve().parents[1]
def integer(x):
    x=int(x);return str(x) if x>=0 else f'({x})'
def vector(xs):return '!['+',\n  '.join(integer(x) for x in xs)+']'
def generate(name):
    c=json.loads((ROOT/'certificates'/(name+'.json')).read_text());n=c['degree']+1
    m=list(map(int,c['m']));V=[list(map(int,r)) for r in c['U_inverse']];B=[list(map(int,r)) for r in c['reduced_basis']]
    q=1+sum(x*x for x in m)
    w=[sum(m[i]*V[i][j] for i in range(n)) for j in range(n)]
    C=[[q*V[i][j]-m[i]*w[j] for j in range(n)] for i in range(n)]+[w]
    S=max(sum(C[t][j]**2 for t in range(n+1)) for j in range(n))
    H=isqrt((q*q-1)//((n+1)*S));assert H>0, 'No nonvacuous height from this dual certificate'
    assert all(sum(B[i][t]*C[t][j] for t in range(n+1))==(q if i==j else 0) for i in range(n) for j in range(n))
    lo,hi=map(Fraction,c['interval']);ns=''.join(x.title() for x in name.split('_'));full='Feigenbaum.DualCertificates.'+ns
    s='import Feigenbaum.DualPolynomial\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nset_option Elab.async false\nnamespace '+full+'\n'
    for field,mat,width in [('rows',B,n+1),('inverse',V,n),('dual',C,n)]:
        for i,row in enumerate(mat):s+=f'private noncomputable def {field}_{i} : Fin {width} → ℤ :=\n  {vector(row)}\n'
    s+=f'''noncomputable def data : DualData {n} where
  lo_num := {lo.numerator}
  lo_den := {lo.denominator}
  hi_num := {hi.numerator}
  hi_den := {hi.denominator}
  N := {c['N']}
  H := {H}
  S := {S}
  q := {q}
  coeffs := {vector(m)}
'''
    for field,count in [('rows',n),('inverse',n),('dual',n+1)]:s+='  '+field+' := !['+', '.join(field+'_'+str(i) for i in range(count))+']\n'
    s+='''
theorem valid : data.Valid := by decide +kernel

open scoped BigOperators
'''
    s+=f'''theorem excludes (x : ℝ) (hx : data.lower ≤ x ∧ x ≤ data.upper)
    (P : Polynomial ℤ) (hP : P ≠ 0) (hd : P.natDegree ≤ {n-1})
    (hh : (∑ i : Fin {n}, (P.coeff i.val : ℝ)^2) ≤ ({H} : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) x ≠ 0 :=
  data.polynomial_excludes valid x hx P hP (Nat.lt_succ_of_le hd) hh
#print axioms valid
#print axioms excludes
end {full}
'''
    p=ROOT/'lean/Feigenbaum/DualCertificates'/(ns+'.lean');p.parent.mkdir(exist_ok=True);p.write_text(s)
    payload={'source_json':name+'.json','degree':n-1,'height':str(H),'q':str(q),'S':str(S),'dual':[[str(x) for x in row] for row in C],'method':'integer right inverse and uniform column norm bound'}
    d=ROOT/'certificates_dual';d.mkdir(exist_ok=True);(d/(name+'.json')).write_text(json.dumps(payload,indent=2)+'\n')
    row={'source_json':name+'.json','certificate':'certificates_dual/'+name+'.json','module':full,'degree':n-1,'height':str(H),'status':'generated_not_certified'}
    f=ROOT/'results/lean_dual_manifest.json';items=json.loads(f.read_text()) if f.exists() else [];items=[r for r in items if r['source_json']!=row['source_json']]+[row];f.write_text(json.dumps(items,indent=2)+'\n');print(row)
if __name__=='__main__':
    sys.set_int_max_str_digits(0)
    for name in sys.argv[1:]:generate(name)
