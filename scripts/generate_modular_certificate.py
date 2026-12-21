"""Split a certificate into data, small proof modules, and a semantic aggregate.
Every condition is retained. Generated files must be compiled by Lean.
"""
from pathlib import Path
import sys,json,re
from generate_integer_error_lean import generate as generate_errors
root=Path(__file__).resolve().parents[1]
name=sys.argv[1];c=json.loads((root/'certificates'/(name+'.json')).read_text());n=c['degree']+1
old=''.join(x.title() for x in name.split('_'));new=old+'Modular'
source=root/'lean/Feigenbaum/Certificates'/(old+'Serial.lean')
s=source.read_text();ns='Feigenbaum.Certificates.'+new
out=root/'lean/Feigenbaum/Certificates'/new;out.mkdir(exist_ok=True)
data=s.split('/- Split finite checks',1)[0]
data=data.replace('Feigenbaum.Certificates.'+old+'Serial',ns)
(out/'Data.lean').write_text(data+'\nend '+ns+'\n')
generate_errors(name,ns)
checks=s.split('/- Split finite checks',1)[1].split('theorem valid :',1)[0]
checks=checks[checks.index('private theorem coeff_row_0'):]
parts=re.split(r'(?=private theorem coeff_row_\d+\s*:)',checks)
groups=[]
for g,start in enumerate(range(0,n,8)):
 rows=[part for part in parts if part.strip() and start<=int(re.search(r'coeff_row_(\d+)',part).group(1))<min(start+8,n)]
 text='import '+ns+'.Data\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nset_option Elab.async false\nnamespace '+ns+'\nopen scoped BigOperators\n'
 for part in rows:
  i=re.search(r'coeff_row_(\d+)',part).group(1)
  part=re.sub(r'private theorem error_row_\d+[\s\S]*', '', part)
  text+=part.replace('private theorem','theorem')+f'\n#eval IO.eprintln "row {i} checked"\n'
 text+=f'\n#print axioms gram_row_{min(start+7,n-1)}\nend '+ns+'\n'
 module=ns+'.Proof'+str(g);groups.append(module)
 (out/f'Proof{g}.lean').write_text(text)
valid='theorem valid : data.Valid := by\n  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩\n'
for k in range(11):
 if k == 10:
  valid+='  · exact errors\n'
 elif k in [3,7]:
  prefix={3:'coeff_row',7:'gram_row',10:'error_row'}[k]
  valid+='  · intro i\n    fin_cases i\n'+''.join(f'    · exact {prefix}_{i}\n' for i in range(n))
 else:valid+='  · decide +kernel\n'
tail=s[s.index('open scoped BigOperators',s.index('theorem valid :')):]
tail=tail.replace('Feigenbaum.Certificates.'+old+'Serial',ns)
agg='import '+ns+'.Errors\n'+''.join('import '+m+'\n' for m in groups)+'import Mathlib.Tactic.FinCases\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nset_option Elab.async false\nnamespace '+ns+'\nopen scoped BigOperators\n'+valid+'\n'+tail
(root/'lean/Feigenbaum/Certificates'/(new+'.lean')).write_text(agg)
manifest={'json':name+'.json','module':ns,'modules':[ns+'.Data',ns+'.Errors']+groups+[ns]}
(root/'results'/('modular_'+name+'.json')).write_text(json.dumps(manifest,indent=2)+'\n');print(manifest)
