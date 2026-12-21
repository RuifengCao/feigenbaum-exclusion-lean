"""Generate bounded row-block checks without repeating data reduction per row."""
from pathlib import Path
import argparse,re,json
p=argparse.ArgumentParser();p.add_argument('names',nargs='+');a=p.parse_args()
root=Path(__file__).resolve().parents[1]
for name in a.names:
 f=root/'lean/Feigenbaum/DualCertificates'/f'{name}.lean';s=f.read_text();n=int(re.search(r'data : DualData (\d+)',s).group(1))
 start=s.index('open scoped BigOperators\nprivate theorem inverse_check_0')
 end=s.index('open scoped BigOperators\ntheorem excludes',start)
 checks=[('inverse',f'∀ j : Fin {n}, (∑ k, data.inverse i k*data.rows k j.castSucc) = if i=j then 1 else 0'),('dual',f'∀ j : Fin {n}, (∑ t, data.rows i t*data.dual t j) = if i=j then data.q else 0')]
 out='open scoped BigOperators\n'
 blocks=list(range(0,n,8))
 for kind,formula in checks:
  for lo in blocks:
   hi=min(lo+8,n)
   out+=f'private theorem {kind}_block_{lo} : ∀ i : Fin {n}, {lo} ≤ i.val → i.val < {hi} → {formula} := by decide +kernel\n'
  out+=f'private theorem {kind}_check : ∀ i : Fin {n}, {formula} := by\n  intro i\n'
  for lo in blocks[:-1]:
   hi=min(lo+8,n)
   out+=f'  by_cases h{hi} : i.val < {hi}\n  · exact {kind}_block_{lo} i (by omega) h{hi}\n'
  out+=f'  exact {kind}_block_{blocks[-1]} i (by omega) i.isLt\n'
 out+='''theorem valid : data.Valid := by
  unfold DualData.Valid
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    inverse_check, by decide +kernel, dual_check, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

'''
 s=(s[:start]+out+s[end:]).replace('Feigenbaum.DualCertificates.'+name,'Feigenbaum.DualCertificates.'+name+'Chunked')
 target=f.with_name(name+'Chunked.lean');target.write_text(s)
 manifest=root/'results/lean_dual_manifest.json';items=json.loads(manifest.read_text())
 for item in items:
  if item['module']=='Feigenbaum.DualCertificates.'+name:
   item['module']+='Chunked';item['status']='generated_not_certified'
 manifest.write_text(json.dumps(items,indent=2)+'\n')
