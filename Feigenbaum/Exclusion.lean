import Feigenbaum.Lattice
import Mathlib.Algebra.BigOperators.Fin

/-!
# Algebraic-relation exclusion from finite lattice certificates

The real tuple `y` can be instantiated by `(1,x,...,x^D)`.  Its enclosure
is an explicit hypothesis; no claim about the true Feigenbaum constants
is silently introduced.
-/

namespace Feigenbaum

open scoped BigOperators

def changeCoefficients {n : ℕ} (a : Fin n → ℤ) (V : Fin n → Fin n → ℤ)
    (k : Fin n) : ℤ := ∑ i, a i * V i k

theorem changeCoefficients_mul {n : ℕ} (a : Fin n → ℤ)
    (V : Fin n → Fin n → ℤ) (b : Fin n → ℤ) :
    (∑ k, changeCoefficients a V k * b k) =
      ∑ i, a i * (∑ k, V i k * b k) := by
  unfold changeCoefficients
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem recover_coefficient {n : ℕ} (a : Fin n → ℤ)
    (V : Fin n → Fin n → ℤ) (b : Fin n → Fin (n + 1) → ℤ)
    (hcoeff : ∀ i j, (∑ k, V i k * b k j.castSucc) = if i = j then 1 else 0)
    (j : Fin n) :
    (∑ k, changeCoefficients a V k * b k j.castSucc) = a j := by
  rw [changeCoefficients_mul]
  simp [hcoeff, mul_ite]

theorem recover_last_coordinate {n : ℕ} (a m : Fin n → ℤ)
    (V : Fin n → Fin n → ℤ) (b : Fin n → Fin (n + 1) → ℤ)
    (hlast : ∀ i, (∑ k, V i k * b k (Fin.last n)) = m i) :
    (∑ k, changeCoefficients a V k * b k (Fin.last n)) = ∑ i, a i * m i := by
  rw [changeCoefficients_mul]
  simp_rw [hlast]

theorem changed_coefficients_nonzero {n : ℕ} (a : Fin n → ℤ)
    (V : Fin n → Fin n → ℤ) (b : Fin n → Fin (n + 1) → ℤ)
    (hcoeff : ∀ i j, (∑ k, V i k * b k j.castSucc) = if i = j then 1 else 0)
    (ha : ∃ i, a i ≠ 0) : ∃ k, changeCoefficients a V k ≠ 0 := by
  by_contra hz
  push_neg at hz
  obtain ⟨j, hj⟩ := ha
  have h := recover_coefficient a V b hcoeff j
  apply hj
  simpa [hz] using h.symm

theorem recovered_sqNorm {n : ℕ} (a m : Fin n → ℤ)
    (V : Fin n → Fin n → ℤ) (b : Fin n → Fin (n + 1) → ℤ)
    (hcoeff : ∀ i j, (∑ k, V i k * b k j.castSucc) = if i = j then 1 else 0)
    (hlast : ∀ i, (∑ k, V i k * b k (Fin.last n)) = m i) :
    sqNorm (rowCombination (changeCoefficients a V) (fun i j => (b i j : ℝ))) =
      sqNorm (fun i => (a i : ℝ)) + (∑ i, (a i : ℝ) * (m i : ℝ)) ^ 2 := by
  unfold sqNorm rowCombination
  rw [Fin.sum_univ_castSucc]
  have hc (j : Fin n) :
      (∑ i, (changeCoefficients a V i : ℝ) * (b i j.castSucc : ℝ)) = (a j : ℝ) := by
    exact_mod_cast recover_coefficient a V b hcoeff j
  have hl :
      (∑ i, (changeCoefficients a V i : ℝ) * (b i (Fin.last n) : ℝ)) =
        ∑ i, (a i : ℝ) * (m i : ℝ) := by
    exact_mod_cast recover_last_coordinate a m V b hlast
  simp_rw [hc, hl]

/-- `B = V B'` suffices: checking a determinant or a second inverse identity
is unnecessary for the exclusion theorem. -/
theorem certified_lift_lower_bound {n : ℕ} (a m : Fin n → ℤ)
    (V : Fin n → Fin n → ℤ) (b : Fin n → Fin (n + 1) → ℤ)
    (L : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (T : ℝ)
    (ha : ∃ i, a i ≠ 0)
    (hcoeff : ∀ i j, (∑ k, V i k * b k j.castSucc) = if i = j then 1 else 0)
    (hlast : ∀ i, (∑ k, V i k * b k (Fin.last n)) = m i)
    (hdiag : ∀ i, L i i = 1) (hupper : ∀ i j, i < j → L i j = 0)
    (hd : ∀ i, 0 ≤ d i) (hT : ∀ i, T ≤ d i)
    (hgram : ∀ i j, (∑ t, (b i t : ℝ) * (b j t : ℝ)) =
      ∑ k, L i k * d k * L j k) :
    T ≤ sqNorm (fun i => (a i : ℝ)) + (∑ i, (a i : ℝ) * (m i : ℝ)) ^ 2 := by
  rw [← recovered_sqNorm a m V b hcoeff hlast]
  exact gram_certificate_lower_bound (changeCoefficients a V) (fun i j => (b i j : ℝ))
    L d T (changed_coefficients_nonzero a V b hcoeff ha) hdiag hupper hd hT hgram

theorem relation_dot_error {ι : Type*} [Fintype ι]
    (a m : ι → ℤ) (y : ι → ℝ) (N : ℝ)
    (hroot : (∑ i, (a i : ℝ) * y i) = 0) :
    (∑ i, (a i : ℝ) * (m i : ℝ)) =
      ∑ i, (a i : ℝ) * ((m i : ℝ) - N * y i) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have he : (∑ i, (a i : ℝ) * (N * y i)) = N * ∑ i, (a i : ℝ) * y i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, hroot, mul_zero, sub_zero]

/-- Squared Cauchy--Schwarz retains every coordinate's actual error. -/
theorem relation_lift_upper_bound {ι : Type*} [Fintype ι]
    (a m : ι → ℤ) (y : ι → ℝ) (N A S : ℝ)
    (hroot : (∑ i, (a i : ℝ) * y i) = 0)
    (hheight : sqNorm (fun i => (a i : ℝ)) ≤ A)
    (herror : sqNorm (fun i => (m i : ℝ) - N * y i) ≤ S) :
    sqNorm (fun i => (a i : ℝ)) + (∑ i, (a i : ℝ) * (m i : ℝ)) ^ 2 ≤
      (1 + S) * A := by
  have hna := sqNorm_nonneg (fun i => (a i : ℝ))
  have hnS : 0 ≤ S := (sqNorm_nonneg _).trans herror
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => (a i : ℝ)) (fun i => (m i : ℝ) - N * y i)
  have hmul := mul_le_mul_of_nonneg_left herror hna
  rw [relation_dot_error a m y N hroot]
  unfold sqNorm at *
  nlinarith [mul_nonneg (sub_nonneg.mpr hheight) hnS]

/-- End-to-end exclusion, conditional only on explicitly supplied finite
certificate identities and a bound on the real input errors. -/
theorem lattice_exclusion {n : ℕ} (a m : Fin n → ℤ)
    (V : Fin n → Fin n → ℤ) (b : Fin n → Fin (n + 1) → ℤ)
    (L : Fin n → Fin n → ℝ) (d : Fin n → ℝ)
    (y : Fin n → ℝ) (N A S T : ℝ)
    (ha : ∃ i, a i ≠ 0)
    (hcoeff : ∀ i j, (∑ k, V i k * b k j.castSucc) = if i = j then 1 else 0)
    (hlast : ∀ i, (∑ k, V i k * b k (Fin.last n)) = m i)
    (hdiag : ∀ i, L i i = 1) (hupper : ∀ i j, i < j → L i j = 0)
    (hd : ∀ i, 0 ≤ d i) (hT : ∀ i, T ≤ d i)
    (hgram : ∀ i j, (∑ t, (b i t : ℝ) * (b j t : ℝ)) =
      ∑ k, L i k * d k * L j k)
    (hheight : sqNorm (fun i => (a i : ℝ)) ≤ A)
    (herror : sqNorm (fun i => (m i : ℝ) - N * y i) ≤ S)
    (hmargin : (1 + S) * A < T) :
    (∑ i, (a i : ℝ) * y i) ≠ 0 := by
  intro hroot
  have hl := certified_lift_lower_bound a m V b L d T ha hcoeff hlast
    hdiag hupper hd hT hgram
  have hu := relation_lift_upper_bound a m y N A S hroot hheight herror
  exact (not_lt_of_ge (hl.trans hu)) hmargin

theorem uniform_error_sqNorm {n : ℕ} (m : Fin n → ℤ) (y : Fin n → ℝ) (N : ℝ)
    (herror : ∀ i, |(m i : ℝ) - N * y i| ≤ 1) :
    sqNorm (fun i => (m i : ℝ) - N * y i) ≤ n := by
  unfold sqNorm
  calc
    (∑ i, ((m i : ℝ) - N * y i) ^ 2) ≤ ∑ _ : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have he := abs_le.mp (herror i)
      nlinarith [mul_nonneg (sub_nonneg.mpr he.2) (by linarith :
        0 ≤ 1 + ((m i : ℝ) - N * y i))]
    _ = n := by simp

#print axioms lattice_exclusion

end Feigenbaum
