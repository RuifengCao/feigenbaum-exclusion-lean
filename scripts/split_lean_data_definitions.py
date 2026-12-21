"""Split a certificate's large matrix data declaration into named rows.

Each row remains an ordinary reducible definition; all original numerical
conditions are still kernel checked. No native proof evaluation is introduced.
"""
from pathlib import Path
import sys,json
from generate_matrix_lean import number
root=Path(__file__).resolve().parents[1]
name=sys.argv[1];c=json.loads((root/'certificates'/(name+'.json')).read_text());n=c['degree']+1
ns=''.join(s.title() for s in name.split('_'));p=root/'lean/Feigenbaum/Certificates'/(ns+'.lean')
s=p.read_text();start=s.index('noncomputable def data :');end=s.index('/- Split finite checks',start)
old=s[start:end];parts=[]
def vec(xs):return '!['+',\n  '.join(number(x) for x in xs)+']'
for field,key,width,typ in [('rows','reduced_basis',n+1,'ℤ'),('inverse','U_inverse',n,'ℤ'),('lower','ldl_L',n,'ℚ')]:
 for i,row in enumerate(c[key]):parts.append(f'private noncomputable def {field}_{i} : Fin {width} → {typ} :=\n  {vec(row)}\n')
header=old[:old.index('  rows :=')]
# The original header contains scalar fields and the coefficient vector.
parts.append(header.rstrip())
for field in ['rows','inverse','lower']:
 parts.append('  '+field+' := !['+', '.join(field+'_'+str(i) for i in range(n))+']')
parts.append('  diag := '+vec(c['ldl_D']))
s=s[:start]+'\n'.join(parts)+'\n\n'+s[end:]
if 'set_option Elab.async false' not in s:
 s=s.replace('set_option maxHeartbeats 0','set_option maxHeartbeats 0\nset_option Elab.async false')
out=Path(sys.argv[2]) if len(sys.argv)>2 else p
if out.stem != ns:
 s=s.replace('namespace Feigenbaum.Certificates.'+ns+'\n',
             'namespace Feigenbaum.Certificates.'+out.stem+'\n')
 s=s.replace('end Feigenbaum.Certificates.'+ns+'\n',
             'end Feigenbaum.Certificates.'+out.stem+'\n')
out.write_text(s);print(out)
