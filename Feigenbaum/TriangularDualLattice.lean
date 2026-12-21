import Feigenbaum.Exclusion

namespace Feigenbaum
open scoped BigOperators

/-- Integer triangular dual vectors certify a strict lattice lower bound.
Only the last nonzero coefficient is used; a global right inverse is unnecessary. -/
theorem triangular_dual_lattice_lower_bound {n : ℕ}
    (z : Fin n → ℤ) (b : Fin n → Fin (n+1) → ℤ)
    (C : Fin (n+1) → Fin n → ℤ) (q : Fin n → ℤ) (A : ℝ)
    (hz : ∃ j, z j ≠ 0)
    (hdiag : ∀ j, (∑ t, b j t * C t j) = q j)
    (hupper : ∀ i j, i < j → (∑ t, b i t * C t j) = 0)
    (hmargin : ∀ j, A * (∑ t, (C t j : ℝ)^2) < (q j : ℝ)^2) :
    A < sqNorm (rowCombination z (fun i t => (b i t : ℝ))) := by
  classical
  obtain ⟨j, hj, hlast⟩ := exists_last_nonzero z hz
  have hid : (∑ t, (∑ i, z i * b i t) * C t j) = z j * q j := by
    calc
      _ = ∑ i, z i * (∑ t, b i t * C t j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by
        rw [Finset.sum_eq_single j]
        · rw [hdiag]
        · intro i _ hij
          rcases lt_or_gt_of_ne hij with hi | hi
          · simp [hupper i j hi]
          · simp [hlast i hi]
        · simp
  let v := rowCombination z (fun i t => (b i t : ℝ))
  have hidR : (∑ t, v t * (C t j : ℝ)) = (z j : ℝ)*(q j : ℝ) := by
    dsimp [v, rowCombination]
    exact_mod_cast hid
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun t => (C t j : ℝ))
  have hzq := mul_le_mul_of_nonneg_right (nonzero_int_sq_ge_one (z j) hj)
    (sq_nonneg (q j : ℝ))
  have hl : (q j : ℝ)^2 ≤ ((z j : ℝ)*(q j : ℝ))^2 := by nlinarith
  rw [hidR] at hc
  by_contra hbad
  have hn : (0 : ℝ) ≤ ∑ t, (C t j : ℝ)^2 :=
    Finset.sum_nonneg (fun t _ => sq_nonneg (C t j : ℝ))
  have hu := mul_le_mul_of_nonneg_right (le_of_not_gt hbad)
    hn
  exact (not_lt_of_ge (hl.trans (hc.trans hu))) (hmargin j)

#print axioms triangular_dual_lattice_lower_bound
end Feigenbaum
