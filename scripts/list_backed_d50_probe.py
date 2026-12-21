"""Generate a D50 list-backed DualData and bounded Horner cache probes.

Numeric matrices are stored solely as literal nested lists. Conversion to finite
functions carries dimensions; the list reconstruction theorem is symbolic.
"""
from pathlib import Path
from fractions import Fraction
import argparse,json,sys
sys.set_int_max_str_digits(0)
ROOT=Path(__file__).resolve().parents[1]
def z(x):return str(x) if int(x)>=0 else '('+str(x)+')'
def ls(xs):return '['+',\n  '.join(z(x) for x in xs)+']'
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--stem',default='delta_ppublished_d50');a=p.parse_args();orig=json.loads((ROOT/'certificates'/f'{a.stem}.json').read_text());der=json.loads((ROOT/'certificates_dual'/f'{a.stem}.json').read_text());n=orig['degree']+1;ns='Feigenbaum.ListBackedDeltaD50';out=ROOT/'lean/Feigenbaum/ListBackedDeltaD50.lean'
s=f'import Feigenbaum.ListBackedMatrix\nnamespace {ns}\nopen ListBackedMatrix\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option Elab.async false\n'
matrices={'basis':orig['reduced_basis'],'inverse':orig['U_inverse'],'dual':der['dual']}
for tag,rows in matrices.items():
 m=len(rows);width=len(rows[0])
 for i,row in enumerate(rows):s+=f'noncomputable def {tag}Row{i} : List ℤ := {ls(row)}\n'
 s+=f'noncomputable def {tag}Rows : List (List ℤ) := ['+', '.join(tag+'Row'+str(i) for i in range(m))+']\n'
 s+=f'noncomputable def {tag} : ListBackedMatrix.Matrix {m} {width} where\n  rows := {tag}Rows\n  outer_length := by decide +kernel\n  row_lengths := by decide +kernel\n'
s+=f'noncomputable def coeffsList : List ℤ := {ls(orig["m"])}\n'
lo,hi=map(Fraction,orig['interval'])
s+=f'''noncomputable def data : DualData {n} where
  lo_num := {lo.numerator}
  lo_den := {lo.denominator}
  hi_num := {hi.numerator}
  hi_den := {hi.denominator}
  N := {orig['N']}
  H := {der['height']}
  q := {der['q']}
  S := {der['S']}
  coeffs := asFin coeffsList (by decide +kernel)
  rows := basis.toFin
  inverse := inverse.toFin
  dual := dual.toFin
end {ns}
'''
out.write_text(s)
probe=f'''import {ns}
namespace {ns}
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem basis_rows_cache_symbolic :
    (List.ofFn fun i => List.ofFn (data.rows i)) = basisRows := by
  exact basis.ofFn_rows

theorem inverse_rows_cache_symbolic :
    (List.ofFn fun i => List.ofFn (data.inverse i)) = inverseRows := by
  exact inverse.ofFn_rows

theorem dual_rows_cache_symbolic :
    (List.ofFn fun i => List.ofFn (data.dual i)) = dualRows := by
  exact dual.ofFn_rows

#print axioms basis_rows_cache_symbolic
#print axioms inverse_rows_cache_symbolic
#print axioms dual_rows_cache_symbolic
end {ns}
'''
(ROOT/'lean/Feigenbaum/ListBackedD50CacheProbe.lean').write_text(probe)
print(out.stat().st_size)
