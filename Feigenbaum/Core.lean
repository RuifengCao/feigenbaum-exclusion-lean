import Std

/-!
Exact integer rounding and square certificates.
Compiled with official Lean 4.19.0 in the second certification round.
This file has only a Lean/Std dependency, independent of mathlib downloads.
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Feigenbaum

/-- Euclidean division is floor division when the denominator is positive. -/
def floorDiv (a b : Int) : Int := a / b

/-- Ceiling division, including negative numerators. -/
def ceilDiv (a b : Int) : Int := -((-a) / b)

theorem floorDiv_mul_le (a b : Int) (hb : 0 < b) :
    floorDiv a b * b ≤ a :=
  Int.ediv_mul_le a (Int.ne_of_gt hb)

theorem lt_floorDiv_add_one_mul (a b : Int) (hb : 0 < b) :
    a < (floorDiv a b + 1) * b :=
  Int.lt_ediv_add_one_mul_self a hb

theorem le_ceilDiv_mul (a b : Int) (hb : 0 < b) :
    a ≤ ceilDiv a b * b := by
  have h := Int.neg_le_neg (Int.ediv_mul_le (-a) (Int.ne_of_gt hb))
  simpa [ceilDiv, Int.neg_mul] using h

/-- A binary scale of 200 fractional bits. -/
def sqrtTwoScale : Nat := 2 ^ 200

/-- Integer square-root candidate, checked by its two square inequalities. -/
def sqrtTwoNumerator : Nat :=
  2272553576084360916141657902949647315979581976043234410928602

theorem sqrtTwo_square_certificate :
    sqrtTwoNumerator ^ 2 ≤ 2 * sqrtTwoScale ^ 2 ∧
      2 * sqrtTwoScale ^ 2 < (sqrtTwoNumerator + 1) ^ 2 := by
  decide

theorem sqrtTwo_scale_exceeds_decimal50 :
    10 ^ 50 < sqrtTwoScale := by
  decide

/-- The decimal prefix is validated separately from interval width. -/
def sqrtTwoDecimalPrefix : Nat :=
  141421356237309504880168872420969807856967187537694

theorem sqrtTwo_decimal50_square_certificate :
    sqrtTwoDecimalPrefix ^ 2 ≤ 2 * (10 ^ 50) ^ 2 ∧
      2 * (10 ^ 50) ^ 2 < (sqrtTwoDecimalPrefix + 1) ^ 2 := by
  decide

#print axioms floorDiv_mul_le
#print axioms lt_floorDiv_add_one_mul
#print axioms le_ceilDiv_mul
#print axioms sqrtTwo_square_certificate
#print axioms sqrtTwo_scale_exceeds_decimal50
#print axioms sqrtTwo_decimal50_square_certificate

end Feigenbaum
