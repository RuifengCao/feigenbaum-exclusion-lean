import Feigenbaum.MatrixData
import Feigenbaum.Exclusion

namespace Feigenbaum

open scoped BigOperators

/-- A finite exact matrix certificate implies exclusion throughout the entire
closed real input interval. No target-specific enclosure is assumed elsewhere. -/
theorem MatrixData.excludes {n : ℕ} (c : MatrixData n) (hc : c.Valid)
    (x : ℝ) (hx : (c.lo : ℝ) ≤ x ∧ x ≤ (c.hi : ℝ))
    (a : Fin n → ℤ) (ha : ∃ i, a i ≠ 0)
    (hheight : sqNorm (fun i => (a i : ℝ)) ≤ (c.H : ℝ)^2) :
    (∑ i : Fin n, (a i : ℝ) * x^i.val) ≠ 0 := by
  rcases hc with ⟨hlo, _horder, _hN, hcoeff, hlast, hdiag,
    hupper, hgram, hT, hmargin, herror⟩
  have hdiagR : ∀ i : Fin n, (c.lower i i : ℝ) = 1 := by
    intro i
    exact_mod_cast hdiag i
  have hupperR : ∀ i j : Fin n, i < j → (c.lower i j : ℝ) = 0 := by
    intro i j hij
    exact_mod_cast hupper i j hij
  have hTR : ∀ i : Fin n, (c.T : ℝ) ≤ (c.diag i : ℝ) := by
    intro i
    exact_mod_cast hT i
  have hdR : ∀ i : Fin n, (0 : ℝ) ≤ (c.diag i : ℝ) := by
    intro i
    exact (Nat.cast_nonneg c.T).trans (hTR i)
  have hgramR : ∀ i j : Fin n,
      (∑ t : Fin (n+1), (c.rows i t : ℝ) * (c.rows j t : ℝ)) =
        ∑ k : Fin n, (c.lower i k : ℝ) * (c.diag k : ℝ) * (c.lower j k : ℝ) := by
    intro i j
    have h := congrArg (Rat.castHom ℝ) (hgram i j)
    simpa only [map_sum, map_mul, Rat.cast_intCast] using h
  have hloR : (0 : ℝ) ≤ (c.lo : ℝ) := by exact_mod_cast hlo
  have hN0 : (0 : ℝ) ≤ (c.N : ℝ) := Nat.cast_nonneg c.N
  have herrorR : ∀ i : Fin n, |(c.coeffs i : ℝ)-(c.N : ℝ)*x^i.val| ≤ 1 := by
    intro i
    have hpL := pow_le_pow_left₀ hloR hx.1 i.val
    have hpU := pow_le_pow_left₀ (hloR.trans hx.1) hx.2 i.val
    have heL : (c.coeffs i : ℝ)-1 ≤ (c.N : ℝ)*(c.lo : ℝ)^i.val := by
      exact_mod_cast (herror i).1
    have heU : (c.N : ℝ)*(c.hi : ℝ)^i.val ≤ (c.coeffs i : ℝ)+1 := by
      exact_mod_cast (herror i).2
    have hmL := mul_le_mul_of_nonneg_left hpL hN0
    have hmU := mul_le_mul_of_nonneg_left hpU hN0
    apply abs_le.mpr
    constructor <;> linarith
  have hmR : (1+(n : ℝ))*(c.H : ℝ)^2 < (c.T : ℝ) := by
    have hm : ((n : ℝ)+1)*(c.H : ℝ)^2 < (c.T : ℝ) := by
      exact_mod_cast hmargin
    simpa [add_comm] using hm
  exact lattice_exclusion a c.coeffs c.inverse c.rows
    (fun i j => (c.lower i j : ℝ)) (fun i => (c.diag i : ℝ))
    (fun i => x^i.val) (c.N : ℝ) ((c.H : ℝ)^2) (n : ℝ) (c.T : ℝ)
    ha hcoeff hlast hdiagR hupperR hdR hTR hgramR hheight
    (uniform_error_sqNorm c.coeffs (fun i => x^i.val) (c.N : ℝ) herrorR) hmR

#print axioms MatrixData.excludes

end Feigenbaum
