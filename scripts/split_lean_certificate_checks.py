"""Split generated finite Lean checks into independently kernel-checked rows.

Usage: python scripts/split_lean_certificate_checks.py CERTIFICATE_BASENAME
Optional second positional argument writes a preview source to that path.
No numerical condition or trust boundary is weakened.
"""
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parents[1]
name=sys.argv[1]
c=json.loads((root/'certificates'/(name+'.json')).read_text());n=c['degree']+1
module=''.join(x.title() for x in name.split('_'))
p=root/'lean/Feigenbaum/Certificates'/(module+'.lean')
s=p.read_text()
parts=['/- Split finite checks release each theorem-checking cache independently. -/','open scoped BigOperators']
for i in range(n):
 ii=f'({i} : Fin {n})'
 parts += [f'''private theorem coeff_row_{i} : ∀ j : Fin {n},
    (∑ k : Fin {n}, data.inverse {ii} k * data.rows k j.castSucc) =
      if {ii} = j then 1 else 0 := by decide +kernel''',
 f'''private theorem gram_row_{i} : ∀ j : Fin {n},
    (∑ k : Fin {n+1}, (data.rows {ii} k : ℚ) * (data.rows j k : ℚ)) =
      ∑ k : Fin {n}, data.lower {ii} k * data.diag k * data.lower j k := by decide +kernel''',
 f'''private theorem error_row_{i} :
    (data.coeffs {ii} : ℚ)-1 ≤ (data.N : ℚ)*data.lo^{i} ∧
      (data.N : ℚ)*data.hi^{i} ≤ (data.coeffs {ii} : ℚ)+1 := by decide +kernel''']
def finite_cases(prefix):
 t='(fun i => Fin.elim0 i)'
 for i in reversed(range(n)):t=f'(Fin.cases {prefix}_{i} {t})'
 return t
parts.append('''theorem valid : data.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact '''+finite_cases('coeff_row')+'''
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact '''+finite_cases('gram_row')+'''
  · decide +kernel
  · decide +kernel
  · exact '''+finite_cases('error_row'))
a='theorem valid : data.Valid := by decide +kernel'
if a not in s: raise ValueError('Unsplit validity theorem not found')
s=s.replace(a,'\n\n'.join(parts))
out=Path(sys.argv[2]) if len(sys.argv)>2 else p
out.write_text(s)
print(out)
