import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Kernel-checkable lower bounds from triangular Gram certificates

No lattice-reduction algorithm is trusted.  The only certificate hypotheses
are finite equalities, triangularity, and inequalities on the diagonal.
-/

namespace Feigenbaum

open scoped BigOperators

def sqNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ i, v i ^ 2

def rowCombination {ι κ : Type*} [Fintype ι]
    (z : ι → ℤ) (b : ι → κ → ℝ) (j : κ) : ℝ := ∑ i, (z i : ℝ) * b i j

theorem sqNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem nonzero_int_sq_ge_one (z : ℤ) (hz : z ≠ 0) : 1 ≤ (z : ℝ) ^ 2 := by
  have h : z ≤ -1 ∨ 1 ≤ z := by omega
  rcases h with h | h
  · have hr : (z : ℝ) ≤ -1 := by exact_mod_cast h
    nlinarith [sq_nonneg ((z : ℝ) + 1)]
  · have hr : (1 : ℝ) ≤ z := by exact_mod_cast h
    nlinarith [sq_nonneg ((z : ℝ) - 1)]

theorem exists_last_nonzero {ι : Type*} [Fintype ι] [LinearOrder ι]
    (z : ι → ℤ) (hz : ∃ i, z i ≠ 0) :
    ∃ k, z k ≠ 0 ∧ ∀ i, k < i → z i = 0 := by
  classical
  let s := Finset.univ.filter fun i => z i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hz
    exact ⟨i, by simp [s, hi]⟩
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image id hs
  refine ⟨k, (Finset.mem_filter.mp hk).2, ?_⟩
  intro i hki
  by_contra hi
  have hik : i ≤ k := hmax i (by simp [s, hi])
  exact (not_lt_of_ge hik) hki

/-- A last nonzero integer coefficient survives multiplication by a unit
lower-triangular matrix on the right. -/
theorem last_coordinate {ι : Type*} [Fintype ι] [LinearOrder ι]
    (z : ι → ℤ) (L : ι → ι → ℝ) (k : ι)
    (hdiag : ∀ i, L i i = 1) (hupper : ∀ i j, i < j → L i j = 0)
    (hlast : ∀ i, k < i → z i = 0) :
    (∑ i, (z i : ℝ) * L i k) = z k := by
  classical
  rw [Finset.sum_eq_single k]
  · simp [hdiag]
  · intro i _ hik
    rcases lt_or_gt_of_ne hik with hi | hi
    · simp [hupper i k hi]
    · simp [hlast i hi]
  · simp

/-- The core short-vector lemma; it uses the last nonzero coefficient,
not a claim that the smallest eigenvalue bounds the pivots. -/
theorem triangular_energy_lower_bound {ι : Type*} [Fintype ι] [LinearOrder ι]
    (z : ι → ℤ) (L : ι → ι → ℝ) (d : ι → ℝ) (T : ℝ)
    (hz : ∃ i, z i ≠ 0) (hdiag : ∀ i, L i i = 1)
    (hupper : ∀ i j, i < j → L i j = 0)
    (hd : ∀ i, 0 ≤ d i) (hT : ∀ i, T ≤ d i) :
    T ≤ ∑ k, d k * (∑ i, (z i : ℝ) * L i k) ^ 2 := by
  classical
  obtain ⟨k, hk, hlast⟩ := exists_last_nonzero z hz
  have hc := last_coordinate z L k hdiag hupper hlast
  calc
    T ≤ d k := hT k
    _ ≤ d k * (z k : ℝ) ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left (nonzero_int_sq_ge_one (z k) hk) (hd k)
    _ = d k * (∑ i, (z i : ℝ) * L i k) ^ 2 := by rw [hc]
    _ ≤ ∑ j, d j * (∑ i, (z i : ℝ) * L i j) ^ 2 :=
      Finset.single_le_sum (fun j _ =>
        mul_nonneg (hd j) (sq_nonneg (∑ i, (z i : ℝ) * L i j))) (Finset.mem_univ k)

theorem sum_products_of_sums {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c e : ι → ℝ) (b : ι → κ → ℝ) :
    (∑ t, (∑ i, c i * b i t) * (∑ j, e j * b j t)) =
      ∑ i, ∑ j, c i * e j * (∑ t, b i t * b j t) := by
  classical
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem gram_energy_identity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → ℝ) (b : ι → κ → ℝ) (L : ι → ι → ℝ) (d : ι → ℝ)
    (hgram : ∀ i j, (∑ t, b i t * b j t) = ∑ k, L i k * d k * L j k) :
    sqNorm (fun t => ∑ i, c i * b i t) =
      ∑ k, d k * (∑ i, c i * L i k) ^ 2 := by
  classical
  unfold sqNorm
  simp_rw [pow_two]
  rw [sum_products_of_sums]
  simp_rw [hgram]
  symm
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- A Gram identity and positive diagonal certify a bound for every
nonzero integral combination of the supplied rows. -/
theorem gram_certificate_lower_bound {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype κ] (z : ι → ℤ) (b : ι → κ → ℝ)
    (L : ι → ι → ℝ) (d : ι → ℝ) (T : ℝ)
    (hz : ∃ i, z i ≠ 0) (hdiag : ∀ i, L i i = 1)
    (hupper : ∀ i j, i < j → L i j = 0)
    (hd : ∀ i, 0 ≤ d i) (hT : ∀ i, T ≤ d i)
    (hgram : ∀ i j, (∑ t, b i t * b j t) = ∑ k, L i k * d k * L j k) :
    T ≤ sqNorm (rowCombination z b) := by
  rw [show sqNorm (rowCombination z b) =
      ∑ k, d k * (∑ i, (z i : ℝ) * L i k) ^ 2 from
    gram_energy_identity (fun i => (z i : ℝ)) b L d hgram]
  exact triangular_energy_lower_bound z L d T hz hdiag hupper hd hT

#print axioms gram_certificate_lower_bound

end Feigenbaum
