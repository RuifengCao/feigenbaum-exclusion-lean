"""Split all-integer certificate checks into independently kernel-checked rows."""
from pathlib import Path
import argparse,re
p=argparse.ArgumentParser();p.add_argument('names',nargs='+');a=p.parse_args()
root=Path(__file__).resolve().parents[1]
for name in a.names:
 f=root/'lean/Feigenbaum/DualCertificates'/f'{name}.lean'
 s=f.read_text()
 if 'private theorem inverse_check_0' in s:continue
 n=int(re.search(r'data : DualData (\d+)',s).group(1))
 s='import Mathlib.Tactic.FinCases\n'+s
 checks=[('inverse',f'∀ j : Fin {n}, (∑ k, data.inverse i k*data.rows k j.castSucc) = if i=j then 1 else 0'),('dual',f'∀ j : Fin {n}, (∑ t, data.rows i t*data.dual t j) = if i=j then data.q else 0')]
 out='open scoped BigOperators\n'
 for kind,formula in checks:
  for i in range(n):
   expr=formula.replace(' i ',f' ({i} : Fin {n}) ').replace('if i=',f'if ({i} : Fin {n})=')
   out+=f'private theorem {kind}_check_{i} : {expr} := by decide +kernel\n'
  out+=f'private theorem {kind}_check : ∀ i : Fin {n}, {formula} := by\n  intro i\n  fin_cases i\n'
  out+=''.join(f'  · exact {kind}_check_{i}\n' for i in range(n))
 out+='''theorem valid : data.Valid := by
  unfold DualData.Valid
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    inverse_check, by decide +kernel, dual_check, by decide +kernel,
    by decide +kernel, by decide +kernel⟩'''
 s=s.replace('theorem valid : data.Valid := by decide +kernel',out)
 f.write_text(s)
