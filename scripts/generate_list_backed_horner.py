"""List-backed Horner instance; symbolic row-cache rewrites avoid numeric rebuilds."""
from pathlib import Path
import re
ROOT=Path(__file__).resolve().parents[1]
s=(ROOT/'lean/Feigenbaum/DualCertificates/DeltaPpublishedD50Horner.lean').read_text()
s=s[s.index('private noncomputable def recoverTarget_0'):]
s=s.replace('end Feigenbaum.DualCertificates.DeltaPpublishedD50Horner','end Feigenbaum.ListBackedDeltaD50.CertifiedHorner')
for tag,width,inner,left,right in [('recover',52,51,'inverse','basis'),('dual',51,52,'basis','dual')]:
 # Store target rows and witnesses as lists, with symbolically invertible Fin views.
 s=re.sub(r'private noncomputable def '+tag+r'Target_(\d+) : Fin '+str(width)+r' → ℤ := !\[',lambda m:'private noncomputable def '+tag+'Target_'+m.group(1)+' : List ℤ := [',s)
 old=re.search(r'private noncomputable def '+tag+r'Target : Fin 51 → Fin '+str(width)+r' → ℤ := !\[(.*?)\]\n',s).group()
 body=re.search(r':= !\[(.*?)\]',old).group(1)
 new=f'''private noncomputable def {tag}TargetMatrix : ListBackedMatrix.Matrix 51 {width} where
  rows := [{body}]
  outer_length := by decide +kernel
  row_lengths := by decide +kernel
private noncomputable def {tag}Target : Fin 51 → Fin {width} → ℤ := {tag}TargetMatrix.toFin
'''
 s=s.replace(old,new)
 for suffix,size in [('V',inner),('W',51)]:
  pat=r'private noncomputable def '+tag+suffix+r' : Fin '+str(size)+r' → ℤ := !\[([\s\S]*?)\]\n'
  mo=re.search(pat,s);new=f'private noncomputable def {tag}{suffix}List : List ℤ := ['+mo.group(1)+f']\nprivate noncomputable def {tag}{suffix} : Fin {size} → ℤ := ListBackedMatrix.asFin {tag}{suffix}List (by decide +kernel)\n'
  s=s[:mo.start()]+new+s[mo.end():]
 pat=r'(  apply HornerMatrix.mul_sound_cached [^\n]*?'+tag+r'V '+tag+r'W) <;> decide \+kernel'
 mo=re.search(pat,s);call=mo.group(1);base=re.search(tag+r'Target \((0x[0-9a-f]+)\)',call).group(1)
 proof=call+'\n'+''.join('  · decide +kernel\n' for _ in range(7))
 proof+=f'''  · change ∀ k, {tag}V k = HornerMatrix.horner ({base} : ℤ) (List.ofFn ({right}.toFin k))
    simp only [{right}.ofFn_row]
    decide +kernel
  · change ∀ i, {tag}W i = HornerMatrix.horner ({base} : ℤ) (List.ofFn ({tag}TargetMatrix.toFin i))
    simp only [{tag}TargetMatrix.ofFn_row]
    decide +kernel
  · have hvlist : List.ofFn {tag}V = {tag}VList := ListBackedMatrix.ofFn_asFin _ _
    have hc : ∀ i : Fin 51, FastIntMatrix.dot ({left}.row i) {tag}VList = {tag}W i := by decide +kernel
    intro i
    change (∑ k, {left}.toFin i k * {tag}V k) = {tag}W i
    rw [← FastIntMatrix.dot_ofFn, {left}.ofFn_row, hvlist]
    exact hc i
'''
 s=s[:mo.start()]+proof+s[mo.end():]
s='''import Feigenbaum.ListBackedDeltaD50
import Feigenbaum.DualPolynomial
namespace Feigenbaum.ListBackedDeltaD50.CertifiedHorner
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
noncomputable abbrev data := Feigenbaum.ListBackedDeltaD50.data
'''+s
(ROOT/'lean/Feigenbaum/ListBackedHornerD50.lean').write_text(s)
