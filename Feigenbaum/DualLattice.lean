import Feigenbaum.Exclusion
namespace Feigenbaum
open scoped BigOperators

/-- An integer right-inverse certificate gives a lower bound without rational
Gram-Schmidt arithmetic. -/
theorem dual_lattice_lower_bound {n : ℕ}
    (z : Fin n → ℤ) (b : Fin n → Fin (n+1) → ℤ)
    (C : Fin (n+1) → Fin n → ℤ) (q : ℤ) (S : ℝ)
    (hz : ∃ j, z j ≠ 0)
    (hdual : ∀ i j, (∑ t, b i t * C t j) = if i = j then q else 0)
    (hS : ∀ j, (∑ t, (C t j : ℝ)^2) ≤ S) :
    (q : ℝ)^2 ≤ sqNorm (rowCombination z (fun i t => (b i t : ℝ))) * S := by
  obtain ⟨j,hj⟩ := hz
  have hid : (∑ t, (∑ i, z i * b i t) * C t j) = z j * q := by
    calc
      _ = ∑ i, z i * (∑ t, b i t * C t j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by simp [hdual, mul_ite]
  let v := rowCombination z (fun i t => (b i t : ℝ))
  have hidR : (∑ t, v t * (C t j : ℝ)) = (z j : ℝ)*(q : ℝ) := by
    dsimp [v, rowCombination]
    exact_mod_cast hid
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun t => (C t j : ℝ))
  have hzq := mul_le_mul_of_nonneg_right (nonzero_int_sq_ge_one (z j) hj) (sq_nonneg (q : ℝ))
  have hl : (q : ℝ)^2 ≤ ((z j : ℝ)*(q : ℝ))^2 := by nlinarith
  have hu := mul_le_mul_of_nonneg_left (hS j) (sqNorm_nonneg v)
  rw [hidR] at hc
  exact hl.trans (hc.trans hu)

#print axioms dual_lattice_lower_bound
end Feigenbaum
