import Feigenbaum.Core
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Fixed-scale dyadic intervals with exact integer endpoints.
Scope: signed rational rounding, inclusion, addition, negation, subtraction,
general signed multiplication, natural powers, and sqrt(2) enclosures.
A certified integer-square-root interval operation is included.
Interval division requires that the denominator interval excludes zero.
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Feigenbaum

def scale (p : Nat) : Int := 2 ^ p

theorem scale_pos (p : Nat) : 0 < scale p := by
  unfold scale
  positivity

/-- Bare endpoints permit empty intervals; membership implies consistency. -/
structure DyadicInterval where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

/-- Endpoints represent lo / 2^p and hi / 2^p, using exact integer storage. -/
def Contains (p : Nat) (I : DyadicInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x * (scale p : ℝ) ∧
    x * (scale p : ℝ) ≤ (I.hi : ℝ)

theorem contains_iff_bounds (p : Nat) (I : DyadicInterval) (x : ℝ) :
    Contains p I x ↔ (I.lo : ℝ) / (scale p : ℝ) ≤ x ∧
      x ≤ (I.hi : ℝ) / (scale p : ℝ) := by
  have hs : (0 : ℝ) < (scale p : ℝ) := by exact_mod_cast scale_pos p
  simp only [Contains, div_le_iff₀ hs, le_div_iff₀ hs]

def intervalAdd (I J : DyadicInterval) : DyadicInterval :=
  ⟨I.lo + J.lo, I.hi + J.hi⟩

def intervalNeg (I : DyadicInterval) : DyadicInterval :=
  ⟨-I.hi, -I.lo⟩

def intervalMulNonneg (p : Nat) (I J : DyadicInterval) : DyadicInterval :=
  ⟨floorDiv (I.lo * J.lo) (scale p), ceilDiv (I.hi * J.hi) (scale p)⟩

/-- Numerator and denominator need not be reduced. Require b > 0 for soundness. -/
def roundRational (p : Nat) (a b : Int) : DyadicInterval :=
  ⟨floorDiv (a * scale p) b, ceilDiv (a * scale p) b⟩

theorem contains_add {p : Nat} {I J : DyadicInterval} {x y : ℝ}
    (hx : Contains p I x) (hy : Contains p J y) :
    Contains p (intervalAdd I J) (x + y) := by
  dsimp only [Contains, intervalAdd] at *
  push_cast
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

theorem contains_neg {p : Nat} {I : DyadicInterval} {x : ℝ}
    (hx : Contains p I x) : Contains p (intervalNeg I) (-x) := by
  dsimp only [Contains, intervalNeg] at *
  push_cast
  constructor <;> nlinarith [hx.1, hx.2]

theorem floorDiv_le_real (a b : Int) (hb : 0 < b) :
    (floorDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  apply (le_div_iff₀ hbR).2
  exact_mod_cast floorDiv_mul_le a b hb

theorem real_le_ceilDiv (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  apply (div_le_iff₀ hbR).2
  exact_mod_cast le_ceilDiv_mul a b hb

theorem contains_roundRational (p : Nat) (a b : Int) (hb : 0 < b) :
    Contains p (roundRational p a b) ((a : ℝ) / (b : ℝ)) := by
  dsimp only [Contains, roundRational]
  constructor
  · calc
      _ ≤ ((a * scale p : Int) : ℝ) / (b : ℝ) := floorDiv_le_real _ _ hb
      _ = _ := by push_cast; ring
  · calc
      _ = ((a * scale p : Int) : ℝ) / (b : ℝ) := by push_cast; ring
      _ ≤ _ := real_le_ceilDiv _ _ hb

theorem contains_mul_nonneg {p : Nat} {I J : DyadicInterval} {x y : ℝ}
    (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo)
    (hx : Contains p I x) (hy : Contains p J y) :
    Contains p (intervalMulNonneg p I J) (x * y) := by
  have hs : (0 : ℝ) < (scale p : ℝ) := by exact_mod_cast scale_pos p
  have hIR : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hI
  have hJR : (0 : ℝ) ≤ (J.lo : ℝ) := by exact_mod_cast hJ
  have hx0 : 0 ≤ x * (scale p : ℝ) := le_trans hIR hx.1
  have hy0 : 0 ≤ y * (scale p : ℝ) := le_trans hJR hy.1
  have hIu0 : (0 : ℝ) ≤ (I.hi : ℝ) := le_trans hx0 hx.2
  have hLower := mul_le_mul hx.1 hy.1 hJR hx0
  have hUpper := mul_le_mul hx.2 hy.2 hy0 hIu0
  have hRoundL :
      (floorDiv (I.lo * J.lo) (scale p) : ℝ) * (scale p : ℝ) ≤
        (I.lo : ℝ) * (J.lo : ℝ) := by
    exact_mod_cast floorDiv_mul_le (I.lo * J.lo) (scale p) (scale_pos p)
  have hRoundU :
      (I.hi : ℝ) * (J.hi : ℝ) ≤
        (ceilDiv (I.hi * J.hi) (scale p) : ℝ) * (scale p : ℝ) := by
    exact_mod_cast le_ceilDiv_mul (I.hi * J.hi) (scale p) (scale_pos p)
  dsimp only [Contains, intervalMulNonneg]
  constructor
  · apply le_of_mul_le_mul_right (a := (scale p : ℝ)) _ hs
    nlinarith [hLower, hRoundL]
  · apply le_of_mul_le_mul_right (a := (scale p : ℝ)) _ hs
    nlinarith [hUpper, hRoundU]

/-- Endpoint inclusion is a decidable, integer-only condition. -/
def IntervalSubset (I J : DyadicInterval) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

instance (I J : DyadicInterval) : Decidable (IntervalSubset I J) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem contains_of_subset {p : Nat} {I J : DyadicInterval} {x : ℝ}
    (hIJ : IntervalSubset I J) (hx : Contains p I x) : Contains p J x := by
  have hlo : (J.lo : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hIJ.1
  have hhi : (I.hi : ℝ) ≤ (J.hi : ℝ) := by exact_mod_cast hIJ.2
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

theorem contains_consistent {p : Nat} {I : DyadicInterval} {x : ℝ}
    (hx : Contains p I x) : I.lo ≤ I.hi := by
  exact_mod_cast hx.1.trans hx.2

def intervalSub (I J : DyadicInterval) : DyadicInterval := intervalAdd I (intervalNeg J)

theorem contains_sub {p : Nat} {I J : DyadicInterval} {x y : ℝ}
    (hx : Contains p I x) (hy : Contains p J y) :
    Contains p (intervalSub I J) (x - y) := by
  simpa [intervalSub, sub_eq_add_neg] using contains_add hx (contains_neg hy)

/-- Minimum and maximum of all four products are required for arbitrary signs. -/
def productLo (I J : DyadicInterval) : Int :=
  min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))

def productHi (I J : DyadicInterval) : Int :=
  max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))

def intervalMul (p : Nat) (I J : DyadicInterval) : DyadicInterval :=
  ⟨floorDiv (productLo I J) (scale p), ceilDiv (productHi I J) (scale p)⟩

private theorem mul_lower_from_endpoints {a b x y L : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (ha : L ≤ a * y) (hb : L ≤ b * y) : L ≤ x * y := by
  by_cases hy : 0 ≤ y
  · exact ha.trans (mul_le_mul_of_nonneg_right hx.1 hy)
  · exact hb.trans (mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hy))

private theorem mul_upper_from_endpoints {a b x y U : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (ha : a * y ≤ U) (hb : b * y ≤ U) : x * y ≤ U := by
  by_cases hy : 0 ≤ y
  · exact (mul_le_mul_of_nonneg_right hx.2 hy).trans hb
  · exact (mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hy)).trans ha

theorem contains_mul {p : Nat} {I J : DyadicInterval} {x y : ℝ}
    (hx : Contains p I x) (hy : Contains p J y) :
    Contains p (intervalMul p I J) (x * y) := by
  have hs : (0 : ℝ) < (scale p : ℝ) := by exact_mod_cast scale_pos p
  have hLZ : productLo I J ≤ I.lo * J.lo ∧ productLo I J ≤ I.lo * J.hi ∧
      productLo I J ≤ I.hi * J.lo ∧ productLo I J ≤ I.hi * J.hi := by
    dsimp [productLo]
    omega
  have hUZ : I.lo * J.lo ≤ productHi I J ∧ I.lo * J.hi ≤ productHi I J ∧
      I.hi * J.lo ≤ productHi I J ∧ I.hi * J.hi ≤ productHi I J := by
    dsimp [productHi]
    omega
  have hL : (productLo I J : ℝ) ≤ (I.lo : ℝ) * (J.lo : ℝ) ∧
      (productLo I J : ℝ) ≤ (I.lo : ℝ) * (J.hi : ℝ) ∧
      (productLo I J : ℝ) ≤ (I.hi : ℝ) * (J.lo : ℝ) ∧
      (productLo I J : ℝ) ≤ (I.hi : ℝ) * (J.hi : ℝ) := by exact_mod_cast hLZ
  have hU : (I.lo : ℝ) * (J.lo : ℝ) ≤ (productHi I J : ℝ) ∧
      (I.lo : ℝ) * (J.hi : ℝ) ≤ (productHi I J : ℝ) ∧
      (I.hi : ℝ) * (J.lo : ℝ) ≤ (productHi I J : ℝ) ∧
      (I.hi : ℝ) * (J.hi : ℝ) ≤ (productHi I J : ℝ) := by exact_mod_cast hUZ
  have hLower : (productLo I J : ℝ) ≤
      (x * (scale p : ℝ)) * (y * (scale p : ℝ)) := by
    apply mul_lower_from_endpoints hx
    · simpa only [mul_comm] using
        mul_lower_from_endpoints hy (by simpa only [mul_comm] using hL.1)
          (by simpa only [mul_comm] using hL.2.1)
    · simpa only [mul_comm] using
        mul_lower_from_endpoints hy (by simpa only [mul_comm] using hL.2.2.1)
          (by simpa only [mul_comm] using hL.2.2.2)
  have hUpper : (x * (scale p : ℝ)) * (y * (scale p : ℝ)) ≤
      (productHi I J : ℝ) := by
    apply mul_upper_from_endpoints hx
    · simpa only [mul_comm] using
        mul_upper_from_endpoints hy (by simpa only [mul_comm] using hU.1)
          (by simpa only [mul_comm] using hU.2.1)
    · simpa only [mul_comm] using
        mul_upper_from_endpoints hy (by simpa only [mul_comm] using hU.2.2.1)
          (by simpa only [mul_comm] using hU.2.2.2)
  have hRoundL : (floorDiv (productLo I J) (scale p) : ℝ) * (scale p : ℝ) ≤
      (productLo I J : ℝ) := by
    exact_mod_cast floorDiv_mul_le (productLo I J) (scale p) (scale_pos p)
  have hRoundU : (productHi I J : ℝ) ≤
      (ceilDiv (productHi I J) (scale p) : ℝ) * (scale p : ℝ) := by
    exact_mod_cast le_ceilDiv_mul (productHi I J) (scale p) (scale_pos p)
  constructor
  · change (floorDiv (productLo I J) (scale p) : ℝ) ≤ x * y * (scale p : ℝ)
    apply le_of_mul_le_mul_right (a := (scale p : ℝ)) _ hs
    nlinarith only [hRoundL, hLower]
  · change x * y * (scale p : ℝ) ≤ (ceilDiv (productHi I J) (scale p) : ℝ)
    apply le_of_mul_le_mul_right (a := (scale p : ℝ)) _ hs
    nlinarith only [hRoundU, hUpper]

/-- Reciprocal of a positive interval, rounded outwards at the same scale. -/
def intervalInvPositive (p : Nat) (I : DyadicInterval) : DyadicInterval :=
  ⟨floorDiv (scale p ^ 2) I.hi, ceilDiv (scale p ^ 2) I.lo⟩

theorem contains_inv_positive {p : Nat} {I : DyadicInterval} {x : ℝ}
    (hI : 0 < I.lo) (hx : Contains p I x) :
    Contains p (intervalInvPositive p I) x⁻¹ := by
  have hs : (0 : ℝ) < (scale p : ℝ) := by exact_mod_cast scale_pos p
  have hloR : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hI
  have hhiZ : 0 < I.hi := hI.trans_le (contains_consistent hx)
  have hhiR : (0 : ℝ) < (I.hi : ℝ) := by exact_mod_cast hhiZ
  have hxpos : 0 < x := by nlinarith only [hx.1, hloR, hs]
  constructor
  · change (floorDiv (scale p ^ 2) I.hi : ℝ) ≤ x⁻¹ * (scale p : ℝ)
    calc
      _ ≤ ((scale p ^ 2 : Int) : ℝ) / (I.hi : ℝ) := floorDiv_le_real _ _ hhiZ
      _ ≤ (scale p : ℝ) / x := by
        push_cast
        apply (div_le_div_iff₀ hhiR hxpos).2
        nlinarith only [mul_le_mul_of_nonneg_left hx.2 hs.le]
      _ = _ := by ring
  · change x⁻¹ * (scale p : ℝ) ≤ (ceilDiv (scale p ^ 2) I.lo : ℝ)
    calc
      _ = (scale p : ℝ) / x := by ring
      _ ≤ ((scale p ^ 2 : Int) : ℝ) / (I.lo : ℝ) := by
        push_cast
        apply (div_le_div_iff₀ hxpos hloR).2
        nlinarith only [mul_le_mul_of_nonneg_left hx.1 hs.le]
      _ ≤ _ := real_le_ceilDiv _ _ hI

/-- Reciprocal for either sign. Soundness excludes zero from the input interval. -/
def intervalInv (p : Nat) (I : DyadicInterval) : DyadicInterval :=
  if 0 < I.lo then intervalInvPositive p I
  else intervalNeg (intervalInvPositive p (intervalNeg I))

theorem contains_inv {p : Nat} {I : DyadicInterval} {x : ℝ}
    (hI : 0 < I.lo ∨ I.hi < 0) (hx : Contains p I x) :
    Contains p (intervalInv p I) x⁻¹ := by
  by_cases hp : 0 < I.lo
  · simpa [intervalInv, hp] using contains_inv_positive hp hx
  · have hn : I.hi < 0 := hI.resolve_left hp
    have hneg : 0 < (intervalNeg I).lo := by dsimp [intervalNeg]; omega
    simpa [intervalInv, hp] using
      contains_neg (contains_inv_positive hneg (contains_neg hx))

def intervalDiv (p : Nat) (I J : DyadicInterval) : DyadicInterval :=
  intervalMul p I (intervalInv p J)

theorem contains_div {p : Nat} {I J : DyadicInterval} {x y : ℝ}
    (hJ : 0 < J.lo ∨ J.hi < 0) (hx : Contains p I x) (hy : Contains p J y) :
    Contains p (intervalDiv p I J) (x / y) := by
  simpa [intervalDiv, div_eq_mul_inv] using contains_mul hx (contains_inv hJ hy)

/-- Natural powers use the signed multiplication theorem and need no sign premise. -/
def intervalPow (p : Nat) (I : DyadicInterval) : Nat → DyadicInterval
  | 0 => ⟨scale p, scale p⟩
  | n + 1 => intervalMul p (intervalPow p I n) I

theorem contains_pow {p : Nat} {I : DyadicInterval} {x : ℝ}
    (hx : Contains p I x) (n : Nat) : Contains p (intervalPow p I n) (x ^ n) := by
  induction n with
  | zero => simp [intervalPow, Contains]
  | succ n ih => simpa [intervalPow, pow_succ] using contains_mul ih hx

/-- Concrete crossing-zero arithmetic is checked by kernel reduction. -/
theorem signed_mul_example :
    intervalMul 3 ⟨-12, 8⟩ ⟨-4, 16⟩ = ⟨-24, 16⟩ := by decide

theorem negative_rational_rounding_example :
    roundRational 3 (-1) 3 = ⟨-3, -2⟩ := by decide

/-- A generic square-root certificate interface; no square-root computation is trusted. -/
theorem contains_sqrt_of_square_bounds {p : Nat} {I : DyadicInterval} {x : ℝ}
    (hx : 0 ≤ x) (hhi : 0 ≤ I.hi)
    (hl : (I.lo : ℝ) ^ 2 ≤ x * (scale p : ℝ) ^ 2)
    (hu : x * (scale p : ℝ) ^ 2 ≤ (I.hi : ℝ) ^ 2) :
    Contains p I (Real.sqrt x) := by
  have hs : (0 : ℝ) < (scale p : ℝ) := by exact_mod_cast scale_pos p
  have hhiR : (0 : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast hhi
  have hsqrt : 0 ≤ Real.sqrt x * (scale p : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) hs.le
  have hsq : (Real.sqrt x * (scale p : ℝ)) ^ 2 = x * (scale p : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hx]
  exact ⟨le_of_sq_le_sq (hl.trans_eq hsq.symm) hsqrt,
    le_of_sq_le_sq (hsq.trans_le hu) hhiR⟩

/-- Computable square root with outward rounding; its soundness requires I.lo ≥ 0. -/
def intervalSqrt (p : Nat) (I : DyadicInterval) : DyadicInterval :=
  ⟨Nat.sqrt (I.lo.toNat * 2 ^ p), Nat.sqrt (I.hi.toNat * 2 ^ p) + 1⟩

theorem contains_sqrt {p : Nat} {I : DyadicInterval} {x : ℝ}
    (hI : 0 ≤ I.lo) (hx : Contains p I x) :
    Contains p (intervalSqrt p I) (Real.sqrt x) := by
  have hs : (0 : ℝ) < (scale p : ℝ) := by exact_mod_cast scale_pos p
  have hloR : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hI
  have hhi : 0 ≤ I.hi := hI.trans (contains_consistent hx)
  have hx0 : 0 ≤ x := by nlinarith only [hx.1, hloR, hs]
  have hloNat : (I.lo.toNat : ℝ) = (I.lo : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hI
  have hhiNat : (I.hi.toNat : ℝ) = (I.hi : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hhi
  have hLower : (Nat.sqrt (I.lo.toNat * 2 ^ p) : ℝ) ^ 2 ≤
      (I.lo : ℝ) * (scale p : ℝ) := by
    have h : (Nat.sqrt (I.lo.toNat * 2 ^ p) : ℝ) ^ 2 ≤
        (I.lo.toNat : ℝ) * (2 : ℝ) ^ p := by
      exact_mod_cast Nat.sqrt_le' (I.lo.toNat * 2 ^ p)
    simpa only [hloNat, scale, Int.cast_pow, Int.cast_ofNat] using h
  have hUpper : (I.hi : ℝ) * (scale p : ℝ) ≤
      ((Nat.sqrt (I.hi.toNat * 2 ^ p) : ℝ) + 1) ^ 2 := by
    have h : (I.hi.toNat : ℝ) * (2 : ℝ) ^ p ≤
        ((Nat.sqrt (I.hi.toNat * 2 ^ p) : ℝ) + 1) ^ 2 := by
      exact_mod_cast (Nat.lt_succ_sqrt' (I.hi.toNat * 2 ^ p)).le
    simpa only [hhiNat, scale, Int.cast_pow, Int.cast_ofNat] using h
  apply contains_sqrt_of_square_bounds hx0
  · dsimp [intervalSqrt]
    positivity
  · dsimp [intervalSqrt]
    push_cast
    have hmul := mul_le_mul_of_nonneg_right hx.1 hs.le
    nlinarith only [hLower, hmul]
  · dsimp [intervalSqrt]
    push_cast
    have hmul := mul_le_mul_of_nonneg_right hx.2 hs.le
    nlinarith only [hUpper, hmul]

/-- The 200-bit enclosure is a value of the reusable interval type. -/
def sqrtTwoInterval : DyadicInterval := ⟨sqrtTwoNumerator, sqrtTwoNumerator + 1⟩

theorem sqrtTwo_algorithm_certificate :
    intervalSqrt 200 ⟨2 * scale 200, 2 * scale 200⟩ = sqrtTwoInterval := by
  have hInput : (2 * scale 200).toNat * (2 : Nat) ^ 200 =
      2 * sqrtTwoScale ^ 2 := by decide
  have hSqrt : Nat.sqrt (2 * sqrtTwoScale ^ 2) = sqrtTwoNumerator :=
    (Nat.eq_sqrt'.2 sqrtTwo_square_certificate).symm
  simp only [intervalSqrt, sqrtTwoInterval, hInput, hSqrt]

theorem sqrtTwo_dyadic_contains : Contains 200 sqrtTwoInterval (Real.sqrt 2) := by
  rw [← sqrtTwo_algorithm_certificate]
  apply contains_sqrt
  · dsimp
    have hs := scale_pos 200
    omega
  · simp [Contains]

/-- This bridges exact squared endpoint checks to the real square root. -/
theorem sqrtTwo_enclosed :
    (sqrtTwoNumerator : ℝ) / (sqrtTwoScale : ℝ) ≤ Real.sqrt 2 ∧
      Real.sqrt 2 < ((sqrtTwoNumerator + 1 : Nat) : ℝ) / (sqrtTwoScale : ℝ) := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num [sqrtTwoNumerator, sqrtTwoScale]
  · apply (Real.sqrt_lt (by norm_num)
      (by norm_num [sqrtTwoNumerator, sqrtTwoScale])).2
    norm_num [sqrtTwoNumerator, sqrtTwoScale]

theorem sqrtTwo_interval_width_lt_decimal50 :
    ((sqrtTwoNumerator + 1 : Nat) : ℝ) / (sqrtTwoScale : ℝ) -
        (sqrtTwoNumerator : ℝ) / (sqrtTwoScale : ℝ) < 1 / (10 : ℝ) ^ 50 := by
  norm_num [sqrtTwoNumerator, sqrtTwoScale]

theorem sqrtTwo_decimal50_enclosed :
    (sqrtTwoDecimalPrefix : ℝ) / (10 : ℝ) ^ 50 ≤ Real.sqrt 2 ∧
      Real.sqrt 2 < ((sqrtTwoDecimalPrefix + 1 : Nat) : ℝ) / (10 : ℝ) ^ 50 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num [sqrtTwoDecimalPrefix]
  · apply (Real.sqrt_lt (by norm_num) (by positivity)).2
    norm_num [sqrtTwoDecimalPrefix]

#print axioms contains_iff_bounds
#print axioms signed_mul_example
#print axioms negative_rational_rounding_example
#print axioms contains_add
#print axioms contains_neg
#print axioms contains_sub
#print axioms contains_of_subset
#print axioms contains_consistent
#print axioms contains_roundRational
#print axioms contains_mul_nonneg
#print axioms contains_mul
#print axioms contains_inv_positive
#print axioms contains_inv
#print axioms contains_div
#print axioms contains_pow
#print axioms contains_sqrt_of_square_bounds
#print axioms contains_sqrt
#print axioms sqrtTwo_algorithm_certificate
#print axioms sqrtTwo_dyadic_contains
#print axioms sqrtTwo_enclosed
#print axioms sqrtTwo_interval_width_lt_decimal50
#print axioms sqrtTwo_decimal50_enclosed

end Feigenbaum
