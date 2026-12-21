import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

namespace Feigenbaum.IntegerRadix

open scoped BigOperators

/-- A bounded integer multiple of a positive base must be zero. -/
theorem digit_eq_zero_of_dvd (base digit : ℤ)
    (hbound : |digit| < base) (hdiv : base ∣ digit) : digit = 0 := by
  apply abs_eq_zero.mp
  exact Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg digit) hbound
    ((dvd_abs base digit).mpr hdiv)

/-- A zero integer radix expansion with every signed digit strictly smaller
than the positive base has all digits zero. -/
theorem zero_unique {n : ℕ} (base : ℤ) (a : Fin n → ℤ)
    (hb : 1 < base) (ha : ∀ i, |a i| < base)
    (hz : (∑ i, a i * base ^ i.val) = 0) : ∀ i, a i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hz
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at hz
    have htail : (∑ i : Fin n, a i.succ * (base ^ i.val * base)) =
        base * (∑ i : Fin n, a i.succ * base ^ i.val) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [htail] at hz
    have hdiv : base ∣ a 0 := by
      refine ⟨-(∑ i : Fin n, a i.succ * base ^ i.val), ?_⟩
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_left hz
    have hzero : a 0 = 0 := digit_eq_zero_of_dvd base (a 0) (ha 0) hdiv
    have hb0 : base ≠ 0 := by omega
    have hrest : (∑ i : Fin n, a i.succ * base ^ i.val) = 0 := by
      rw [hzero, zero_add] at hz
      exact (mul_eq_zero.mp hz).resolve_left hb0
    have hall := ih (fun i => a i.succ) (fun i => ha i.succ) hrest
    exact Fin.cases hzero hall

#print axioms zero_unique

end Feigenbaum.IntegerRadix
