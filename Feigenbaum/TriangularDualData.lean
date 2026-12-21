import Feigenbaum.TriangularDualLattice
import Mathlib.Data.Fin.VecNotation
namespace Feigenbaum
open scoped BigOperators

structure TriangularDualData (n : ℕ) where
  lo_num : ℤ
  lo_den : ℤ
  hi_num : ℤ
  hi_den : ℤ
  N : ℕ
  H : ℕ
  q : Fin n → ℤ
  coeffs : Fin n → ℤ
  rows : Fin n → Fin (n+1) → ℤ
  inverse : Fin n → Fin n → ℤ
  dual : Fin (n+1) → Fin n → ℤ

noncomputable def TriangularDualData.lower {n} (c : TriangularDualData n) : ℝ := (c.lo_num : ℝ)/(c.lo_den : ℝ)
noncomputable def TriangularDualData.upper {n} (c : TriangularDualData n) : ℝ := (c.hi_num : ℝ)/(c.hi_den : ℝ)

def TriangularDualData.Valid {n} (c : TriangularDualData n) : Prop :=
  0 ≤ c.lo_num ∧ 0 < c.lo_den ∧ 0 < c.hi_den ∧
  c.lo_num*c.hi_den ≤ c.hi_num*c.lo_den ∧ 0 < c.N ∧
  (∀ i j : Fin n, (∑ k, c.inverse i k*c.rows k j.castSucc) = if i=j then 1 else 0) ∧
  (∀ i : Fin n, (∑ k, c.inverse i k*c.rows k (Fin.last n)) = c.coeffs i) ∧
  (∀ j : Fin n, (∑ t, c.rows j t*c.dual t j) = c.q j) ∧
  (∀ i j : Fin n, i < j → (∑ t, c.rows i t*c.dual t j) = 0) ∧
  (∀ j : Fin n, (((n+1)*c.H^2 : ℕ) : ℤ)*(∑ t, c.dual t j^2) < (c.q j)^2) ∧
  (∀ i : Fin n, (c.coeffs i-1)*c.lo_den^i.val ≤ (c.N : ℤ)*c.lo_num^i.val ∧
    (c.N : ℤ)*c.hi_num^i.val ≤ (c.coeffs i+1)*c.hi_den^i.val)

instance instDecidableTriangularDualValid {n} (c : TriangularDualData n) : Decidable c.Valid := by
  unfold TriangularDualData.Valid
  infer_instance

theorem TriangularDualData.excludes {n} (c : TriangularDualData n) (hc : c.Valid)
    (x : ℝ) (hx : c.lower ≤ x ∧ x ≤ c.upper)
    (a : Fin n → ℤ) (ha : ∃ i, a i ≠ 0)
    (hh : sqNorm (fun i => (a i : ℝ)) ≤ (c.H : ℝ)^2) :
    (∑ i, (a i : ℝ)*x^i.val) ≠ 0 := by
  rcases hc with ⟨hlo,hld,hud,_horder,_hN,hcoeff,hlast,hdiag,hupper,hmargin,herror⟩
  have hldR : (0 : ℝ) < c.lo_den := by exact_mod_cast hld
  have hudR : (0 : ℝ) < c.hi_den := by exact_mod_cast hud
  have hloR : 0 ≤ c.lower := div_nonneg (by exact_mod_cast hlo) hldR.le
  have hN0 : (0 : ℝ) ≤ c.N := Nat.cast_nonneg _
  have herr : ∀ i : Fin n, |(c.coeffs i : ℝ)-(c.N : ℝ)*x^i.val| ≤ 1 := by
    intro i
    have heL : (c.coeffs i : ℝ)-1 ≤ (c.N : ℝ)*c.lower^i.val := by
      rw [TriangularDualData.lower, div_pow, ← mul_div_assoc]
      apply (le_div_iff₀ (pow_pos hldR i.val)).2
      exact_mod_cast (herror i).1
    have heU : (c.N : ℝ)*c.upper^i.val ≤ (c.coeffs i : ℝ)+1 := by
      rw [TriangularDualData.upper, div_pow, ← mul_div_assoc]
      apply (div_le_iff₀ (pow_pos hudR i.val)).2
      exact_mod_cast (herror i).2
    have hmL := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hloR hx.1 i.val) hN0
    have hmU := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hloR.trans hx.1) hx.2 i.val) hN0
    apply abs_le.mpr
    constructor <;> linarith
  have hmR : ∀ j : Fin n, ((1+(n : ℝ))*(c.H : ℝ)^2)*
      (∑ t, (c.dual t j : ℝ)^2) < (c.q j : ℝ)^2 := by
    intro j
    have h : (((n : ℝ)+1)*(c.H : ℝ)^2)*(∑ t, (c.dual t j : ℝ)^2)
        < (c.q j : ℝ)^2 := by
      exact_mod_cast hmargin j
    simpa only [add_comm] using h
  intro hroot
  have hl := triangular_dual_lattice_lower_bound (changeCoefficients a c.inverse)
    c.rows c.dual c.q ((1+(n : ℝ))*(c.H : ℝ)^2)
    (changed_coefficients_nonzero a c.inverse c.rows hcoeff ha) hdiag hupper hmR
  rw [recovered_sqNorm a c.coeffs c.inverse c.rows hcoeff hlast] at hl
  have hu := relation_lift_upper_bound a c.coeffs (fun i => x^i.val) (c.N : ℝ)
    ((c.H : ℝ)^2) (n : ℝ) hroot hh
    (uniform_error_sqNorm c.coeffs (fun i => x^i.val) (c.N : ℝ) herr)
  exact (not_lt_of_ge hu) hl

#print axioms TriangularDualData.excludes
end Feigenbaum
