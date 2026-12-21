"""Generate integer-only endpoint-power checks with a proved rational bridge."""
from pathlib import Path
from fractions import Fraction
import json,sys
ROOT=Path(__file__).resolve().parents[1]
def generate(name,ns=None):
    c=json.loads((ROOT/'certificates'/(name+'.json')).read_text());lo,hi=map(Fraction,c['interval']);n=c['degree']+1
    ns=ns or 'Feigenbaum.Certificates.'+''.join(x.title() for x in name.split('_'))+'Modular'
    s=f'''import {ns}.Data
import Feigenbaum.RationalPowerBounds
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace {ns}
private def lower_num : ℤ := {lo.numerator}
private def lower_den : ℤ := {lo.denominator}
private def upper_num : ℤ := {hi.numerator}
private def upper_den : ℤ := {hi.denominator}

theorem integer_errors : ∀ i : Fin {n},
    (data.coeffs i-1)*lower_den^i.val ≤ (data.N : ℤ)*lower_num^i.val ∧
    (data.N : ℤ)*upper_num^i.val ≤ (data.coeffs i+1)*upper_den^i.val := by decide +kernel

theorem errors : ∀ i : Fin {n},
    (data.coeffs i : ℚ)-1 ≤ (data.N : ℚ)*data.lo^i.val ∧
    (data.N : ℚ)*data.hi^i.val ≤ (data.coeffs i : ℚ)+1 := by
  intro i
  constructor
  · have h := rational_power_lower lower_num lower_den (data.coeffs i) (data.N : ℤ) i.val
      (by decide +kernel) (integer_errors i).1
    simpa only [data, lower_num, lower_den, Int.cast_natCast, Int.cast_ofNat] using h
  · have h := rational_power_upper upper_num upper_den (data.coeffs i) (data.N : ℤ) i.val
      (by decide +kernel) (integer_errors i).2
    simpa only [data, upper_num, upper_den, Int.cast_natCast, Int.cast_ofNat] using h
#print axioms errors
end {ns}
'''
    out=ROOT/'lean'/(ns.replace('.','/')+'/Errors.lean');out.parent.mkdir(parents=True,exist_ok=True);out.write_text(s)
    return out
if __name__=='__main__':print(generate(sys.argv[1]))
