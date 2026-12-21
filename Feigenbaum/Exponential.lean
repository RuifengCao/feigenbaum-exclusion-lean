import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.Linarith

/-!
Kernel-checkable analytic bounds on the actual mathlib real numbers.
The e proof uses factorial-tail lemmas. Pi witnesses are outward rational
bounds for the iterated square roots in mathlib's proved trigonometric bounds.
Witness generation is untrusted: each rational inequality is proved by norm_num.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Feigenbaum
open Real

/-- A 54-digit interval for mathlib's actual `Real.exp 1`. -/
theorem exp_one_interval54 :
    (2718281828459045235360287471352662497757247093699959574 : ℝ) / 10^54 ≤ Real.exp 1 ∧
      Real.exp 1 ≤ (2718281828459045235360287471352662497757247093699959575 : ℝ) / 10^54 := by
  have h : |Real.exp 1 - (5436563656918090470720574942705324995514494187399919149 : ℝ) / (2 * 10^54)| ≤ 1 / (2 * 10^54) := by
    apply exp_approx_start
    iterate 46 refine exp_1_approx_succ_eq (by norm_num1; rfl) (by norm_cast) ?_
    norm_num1
    refine exp_approx_end' _ (by norm_num1; rfl) _ (by norm_cast) (by simp) ?_
    rw [_root_.abs_one, abs_of_pos] <;> norm_num1
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

#print axioms exp_one_interval54
end Feigenbaum
