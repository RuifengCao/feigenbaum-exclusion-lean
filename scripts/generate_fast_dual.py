"""Generate list-matrix certificate checks; only Lean compilation certifies them."""
from pathlib import Path
import re,sys
ROOT=Path(__file__).resolve().parents[1]
for name in sys.argv[1:]:
 p=ROOT/'lean/Feigenbaum/DualCertificates'/f'{name}.lean';s=p.read_text();n=int(re.search(r'data : DualData (\d+)',s).group(1))
 start=s.index('open scoped BigOperators\nprivate theorem inverse_check_0')
 end=s.index('open scoped BigOperators\ntheorem excludes',start)
 code=f'''open scoped BigOperators
private theorem inverse_check : ∀ i j : Fin {n}, (∑ k, data.inverse i k*data.rows k j.castSucc) = if i=j then 1 else 0 := by
  apply FastIntMatrix.mul_sound data.inverse (fun k j => data.rows k j.castSucc)
  decide +kernel
private theorem dual_check : ∀ i j : Fin {n}, (∑ t, data.rows i t*data.dual t j) = if i=j then data.q else 0 := by
  apply FastIntMatrix.mul_sound data.rows data.dual
  decide +kernel

theorem valid : data.Valid := by
  unfold DualData.Valid
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    inverse_check, by decide +kernel, dual_check, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

'''
 s=('import Feigenbaum.FastIntMatrix\n'+s[:start]+code+s[end:]).replace('Feigenbaum.DualCertificates.'+name,'Feigenbaum.DualCertificates.'+name+'FastLists')
 p.with_name(name+'FastLists.lean').write_text(s)
