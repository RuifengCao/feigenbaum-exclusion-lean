"""Independent source/input identity audit, not a replacement for Lean checking."""
from pathlib import Path
from fractions import Fraction
import hashlib,json,re,sys
sys.set_int_max_str_digits(0)
ROOT=Path(__file__).resolve().parents[1]
records=[]
for item in json.loads((ROOT/'results/lean_dual_manifest.json').read_text()):
 original=json.loads((ROOT/'certificates'/item['source_json']).read_text())
 derived=json.loads((ROOT/item['certificate']).read_text())
 source=ROOT/'lean'/(item.get('data_module',item['module']).replace('.','/')+'.lean')
 text=source.read_text();data=text.split('noncomputable def data :',1)[1]
 scalar=lambda key:int(re.search(r'^  '+key+r' := (-?\d+)$',data,re.M).group(1))
 lo,hi=map(Fraction,original['interval'])
 expected={'lo_num':lo.numerator,'lo_den':lo.denominator,'hi_num':hi.numerator,'hi_den':hi.denominator,'N':int(original['N']),'H':int(item['height']),'q':int(derived['q']),'S':int(derived['S'])}
 assert all(scalar(k)==v for k,v in expected.items())
 n=original['degree']+1
 assert re.search(r'data : DualData '+str(n)+r'\b',text)
 matrices={'rows':original['reduced_basis'],'inverse':original['U_inverse'],'dual':derived['dual']}
 for field,matrix in matrices.items():
  found=re.findall(r'private noncomputable def '+field+r'_(\d+) : Fin \d+ → ℤ :=\s*!\[(.*?)\]',text,re.S)
  assert len(found)==len(matrix)
  for index,body in found:
   assert list(map(int,re.findall(r'-?\d+',body)))==list(map(int,matrix[int(index)]))
  selector='  '+field+' := !['+', '.join(field+'_'+str(i) for i in range(len(matrix)))+']'
  assert selector in data
 coeff_body=re.search(r'  coeffs := !\[(.*?)\]',data,re.S).group(1)
 assert list(map(int,re.findall(r'-?\d+',coeff_body)))==list(map(int,original['m']))
 records.append({'module':item['module'],'data_source':str(source.relative_to(ROOT)),'data_source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'degree':n-1,'height':item['height'],'input_identity':'exact scalar, endpoint, coefficient and matrix match','lean_status_separate':True})
(ROOT/'results/dual_input_identity_audit.json').write_text(json.dumps(records,indent=2)+'\n')
print(f'{len(records)} exact source/input identity audits passed; Lean status remains separate.')
