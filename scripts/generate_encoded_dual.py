"""Generate exact radix-encoded checks for a global dual certificate."""
from pathlib import Path
import json,re,sys
sys.set_int_max_str_digits(0)
ROOT=Path(__file__).resolve().parents[1]
def integer(x):return hex(x) if x>=0 else f'(-{hex(-x)})'
def vec(xs):return '!['+',\n  '.join(integer(x) for x in xs)+']'
for name in sys.argv[1:]:
 original=ROOT/'lean/Feigenbaum/DualCertificates'/f'{name}.lean';s=original.read_text();n=int(re.search(r'data : DualData (\d+)',s).group(1));start=s.index('open scoped BigOperators\nprivate theorem inverse_check_0');end=s.index('open scoped BigOperators\ntheorem excludes',start)
 jsonname={'DeltaPpublishedD50':'delta_ppublished_d50','AlphaPositivePpublishedD50':'alpha_positive_ppublished_d50'}[name]
 orig=json.loads((ROOT/'certificates'/(jsonname+'.json')).read_text());der=json.loads((ROOT/'certificates_dual'/(jsonname+'.json')).read_text())
 V=[[int(x) for x in r] for r in orig['U_inverse']];B=[[int(x) for x in r] for r in orig['reduced_basis']];C=[[int(x) for x in r] for r in der['dual']];m=list(map(int,orig['m']));q=int(der['q'])
 targets=[[[int(i==j) for j in range(n)]+[m[i]] for i in range(n)],[[q if i==j else 0 for j in range(n)] for i in range(n)]]
 out='open scoped BigOperators\n';stats=[]
 for tag,a,b,r,af,bf in [('recover',V,B,targets[0],'data.inverse','data.rows'),('dual',B,C,targets[1],'data.rows','data.dual')]:
  inner=len(b);width=len(b[0]);amax=max(abs(x) for row in a for x in row);bmax=max(abs(x) for row in b for x in row);rmax=max(abs(x) for row in r for x in row)
  base=1<<(inner*amax*bmax+rmax+1).bit_length();powers=[base**j for j in range(width)];v=[sum(x*y for x,y in zip(row,powers)) for row in b];w=[sum(x*y for x,y in zip(row,powers)) for row in r]
  assert all(sum(x*y for x,y in zip(row,v))==wi for row,wi in zip(a,w))
  for i,row in enumerate(r):out+=f'private noncomputable def {tag}Target_{i} : Fin {width} → ℤ := {vec(row)}\n'
  out+=f'private noncomputable def {tag}Target : Fin {n} → Fin {width} → ℤ := !['+', '.join(tag+'Target_'+str(i) for i in range(n))+']\n'
  out+=f'private noncomputable def {tag}V : Fin {inner} → ℤ := {vec(v)}\n'
  out+=f'private noncomputable def {tag}W : Fin {n} → ℤ := {vec(w)}\n'
  out+=f'''private theorem {tag}Product : ∀ i j, (∑ k, {af} i k*{bf} k j) = {tag}Target i j := by
  apply EncodedMatrix.mul_sound_cached {af} {bf} {tag}Target ({integer(base)}) ({integer(amax)}) ({integer(bmax)}) ({integer(rmax)}) {tag}V {tag}W <;> decide +kernel
'''
  stats.append({'tag':tag,'base_bits':base.bit_length(),'max_encoded_bits':max(abs(x).bit_length() for x in v+w)})
 out+=f'''private theorem recoverLeft : ∀ i j : Fin {n}, recoverTarget i j.castSucc = if i=j then 1 else 0 := by decide +kernel
private theorem recoverLast : ∀ i : Fin {n}, recoverTarget i (Fin.last {n}) = data.coeffs i := by decide +kernel
private theorem dualTarget_spec : ∀ i j : Fin {n}, dualTarget i j = if i=j then data.q else 0 := by decide +kernel

theorem valid : data.Valid := by
  unfold DualData.Valid
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro i j
    exact (recoverProduct i j.castSucc).trans (recoverLeft i j)
  · intro i
    exact (recoverProduct i (Fin.last {n})).trans (recoverLast i)
  · intro i j
    exact (dualProduct i j).trans (dualTarget_spec i j)

'''
 text=('import Feigenbaum.EncodedMatrix\n'+s[:start]+out+s[end:]).replace('Feigenbaum.DualCertificates.'+name,'Feigenbaum.DualCertificates.'+name+'Encoded')
 dest=original.with_name(name+'Encoded.lean');dest.write_text(text);print(name,len(text.encode()),stats,flush=True)
