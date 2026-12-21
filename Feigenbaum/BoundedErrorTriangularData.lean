import Feigenbaum.TriangularDualData

/-!
# Coordinate error budgets for triangular dual certificates

STATUS: UNCOMPILED SOURCE CANDIDATE.  This file has not been checked by Lean in
the restored round-five environment and is deliberately absent from the main
certified entry point.  Its proof scripts contain no admitted obligations.

The old certificate uses the uniform bound `|m_i - N*x^i| ≤ 1`.  Here each
coordinate has a separately checked nonnegative rational bound `e_i / d`.
All instance obligations remain integer equalities or inequalities.  The
result remains conditional on the explicitly supplied interval for `x`.
-/

namespace Feigenbaum

open scoped BigOperators

structure BoundedErrorTriangularData (n : ℕ) extends TriangularDualData n where
  errorDenom : ℕ
  errorNumerators : Fin n → ℕ

noncomputable def BoundedErrorTriangularData.lower {n : ℕ}
    (c : BoundedErrorTriangularData n) : ℝ := c.toTriangularDualData.lower

noncomputable def BoundedErrorTriangularData.upper {n : ℕ}
    (c : BoundedErrorTriangularData n) : ℝ := c.toTriangularDualData.upper

/-- The squared norm budget for the vector of approximation errors. -/
noncomputable def BoundedErrorTriangularData.errorBudget {n : ℕ}
    (c : BoundedErrorTriangularData n) : ℝ :=
  (∑ i, (c.errorNumerators i : ℝ)^2) / (c.errorDenom : ℝ)^2

/-- Every obligation is over integers and finite index types.  In particular,
the source of the error numerators is not trusted: endpoint inequalities and
the complete strict lattice margin must both be checked. -/
def BoundedErrorTriangularData.Valid {n : ℕ}
    (c : BoundedErrorTriangularData n) : Prop :=
  0 ≤ c.lo_num ∧ 0 < c.lo_den ∧ 0 < c.hi_den ∧
  c.lo_num*c.hi_den ≤ c.hi_num*c.lo_den ∧ 0 < c.N ∧
  0 < c.errorDenom ∧
  (∀ i j : Fin n, (∑ k, c.inverse i k*c.rows k j.castSucc) = if i=j then 1 else 0) ∧
  (∀ i : Fin n, (∑ k, c.inverse i k*c.rows k (Fin.last n)) = c.coeffs i) ∧
  (∀ j : Fin n, (∑ t, c.rows j t*c.dual t j) = c.q j) ∧
  (∀ i j : Fin n, i < j → (∑ t, c.rows i t*c.dual t j) = 0) ∧
  (∀ j : Fin n,
    ((((c.errorDenom^2 + ∑ i, c.errorNumerators i^2)*c.H^2 : ℕ) : ℤ) *
      (∑ t, c.dual t j^2)) < (c.errorDenom : ℤ)^2*(c.q j)^2) ∧
  (∀ i : Fin n,
    ((c.errorDenom : ℤ)*c.coeffs i-(c.errorNumerators i : ℤ))*c.lo_den^i.val ≤
      (c.errorDenom : ℤ)*(c.N : ℤ)*c.lo_num^i.val ∧
    (c.errorDenom : ℤ)*(c.N : ℤ)*c.hi_num^i.val ≤
      ((c.errorDenom : ℤ)*c.coeffs i+(c.errorNumerators i : ℤ))*c.hi_den^i.val)

instance instDecidableBoundedErrorTriangularValid {n : ℕ}
    (c : BoundedErrorTriangularData n) : Decidable c.Valid := by
  unfold BoundedErrorTriangularData.Valid
  infer_instance

/-- Keep the already supplied lattice data and change only the height and
error budget.  This avoids duplicating the large integer matrices. -/
def BoundedErrorTriangularData.ofCertificate {n : ℕ}
    (c : TriangularDualData n) (H d : ℕ) (e : Fin n → ℕ) :
    BoundedErrorTriangularData n where
  toTriangularDualData := { c with H := H }
  errorDenom := d
  errorNumerators := e

/-- Reuse a uniform-error certificate's matrix identities and interval signs.
The new height is unrestricted by the old height: new strict margins and new
endpoint error inequalities must be supplied and checked independently. -/
theorem BoundedErrorTriangularData.ofCertificate_valid {n : ℕ}
    (c : TriangularDualData n) (hc : c.Valid) (H d : ℕ) (e : Fin n → ℕ)
    (hd : 0 < d)
    (hmargin : ∀ j : Fin n,
      ((((d^2 + ∑ i, e i^2)*H^2 : ℕ) : ℤ)*(∑ t, c.dual t j^2)) <
        (d : ℤ)^2*(c.q j)^2)
    (herror : ∀ i : Fin n,
      ((d : ℤ)*c.coeffs i-(e i : ℤ))*c.lo_den^i.val ≤
        (d : ℤ)*(c.N : ℤ)*c.lo_num^i.val ∧
      (d : ℤ)*(c.N : ℤ)*c.hi_num^i.val ≤
        ((d : ℤ)*c.coeffs i+(e i : ℤ))*c.hi_den^i.val) :
    (BoundedErrorTriangularData.ofCertificate c H d e).Valid := by
  rcases hc with
    ⟨hlo,hld,hud,horder,hN,hcoeff,hlast,hdiag,hupper,_oldmargin,_olderror⟩
  dsimp only [BoundedErrorTriangularData.Valid, BoundedErrorTriangularData.ofCertificate]
  exact ⟨hlo,hld,hud,horder,hN,hd,hcoeff,hlast,hdiag,hupper,hmargin,herror⟩

/-- Convert separately bounded, denominator-scaled errors to a squared norm
bound.  This is a finite real inequality, independent of lattice structure. -/
theorem bounded_error_sqNorm {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (e : ι → ℕ) (d : ℕ) (hd : 0 < d)
    (he : ∀ i, |(d : ℝ)*f i| ≤ (e i : ℝ)) :
    sqNorm f ≤ (∑ i, (e i : ℝ)^2)/(d : ℝ)^2 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (d : ℝ)^2 := pow_pos hdR 2
  apply (le_div_iff₀ hd2).2
  calc
    sqNorm f*(d : ℝ)^2 = ∑ i, ((d : ℝ)*f i)^2 := by
      unfold sqNorm
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, (e i : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := abs_le.mp (he i)
      have hp : 0 ≤ ((e i : ℝ)-(d : ℝ)*f i)*((e i : ℝ)+(d : ℝ)*f i) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith

/-- Soundness of the integer certificate with a coordinatewise error budget. -/
theorem BoundedErrorTriangularData.excludes {n : ℕ}
    (c : BoundedErrorTriangularData n) (hc : c.Valid)
    (x : ℝ) (hx : c.lower ≤ x ∧ x ≤ c.upper)
    (a : Fin n → ℤ) (ha : ∃ i, a i ≠ 0)
    (hh : sqNorm (fun i => (a i : ℝ)) ≤ (c.H : ℝ)^2) :
    (∑ i, (a i : ℝ)*x^i.val) ≠ 0 := by
  rcases hc with
    ⟨hlo,hld,hud,_horder,_hN,hd,hcoeff,hlast,hdiag,hupper,hmargin,herror⟩
  have hldR : (0 : ℝ) < c.lo_den := by exact_mod_cast hld
  have hudR : (0 : ℝ) < c.hi_den := by exact_mod_cast hud
  have hdR : (0 : ℝ) < c.errorDenom := by exact_mod_cast hd
  have hd2 : (0 : ℝ) < (c.errorDenom : ℝ)^2 := pow_pos hdR 2
  have hloR : 0 ≤ c.lower :=
    div_nonneg (by exact_mod_cast hlo) hldR.le
  have hdN : (0 : ℝ) ≤ (c.errorDenom : ℝ)*(c.N : ℝ) :=
    mul_nonneg hdR.le (Nat.cast_nonneg _)
  have herr : ∀ i : Fin n,
      |(c.errorDenom : ℝ)*((c.coeffs i : ℝ)-(c.N : ℝ)*x^i.val)| ≤
        (c.errorNumerators i : ℝ) := by
    intro i
    have heL : (c.errorDenom : ℝ)*(c.coeffs i : ℝ)-(c.errorNumerators i : ℝ) ≤
        (c.errorDenom : ℝ)*(c.N : ℝ)*c.lower^i.val := by
      rw [BoundedErrorTriangularData.lower, TriangularDualData.lower,
        div_pow, ← mul_div_assoc]
      apply (le_div_iff₀ (pow_pos hldR i.val)).2
      exact_mod_cast (herror i).1
    have heU : (c.errorDenom : ℝ)*(c.N : ℝ)*c.upper^i.val ≤
        (c.errorDenom : ℝ)*(c.coeffs i : ℝ)+(c.errorNumerators i : ℝ) := by
      rw [BoundedErrorTriangularData.upper, TriangularDualData.upper,
        div_pow, ← mul_div_assoc]
      apply (div_le_iff₀ (pow_pos hudR i.val)).2
      exact_mod_cast (herror i).2
    have hmL := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hloR hx.1 i.val) hdN
    have hmU := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hloR.trans hx.1) hx.2 i.val) hdN
    apply abs_le.mpr
    constructor <;> nlinarith
  have hbudget : c.errorBudget*(c.errorDenom : ℝ)^2 =
      ∑ i, (c.errorNumerators i : ℝ)^2 := by
    unfold BoundedErrorTriangularData.errorBudget
    exact div_mul_cancel₀ _ (ne_of_gt hd2)
  have hfactor : (1+c.errorBudget)*(c.errorDenom : ℝ)^2 =
      (c.errorDenom : ℝ)^2 + ∑ i, (c.errorNumerators i : ℝ)^2 := by
    rw [add_mul, one_mul, hbudget]
  have hmR : ∀ j : Fin n,
      ((1+c.errorBudget)*(c.H : ℝ)^2)*(∑ t, (c.dual t j : ℝ)^2) <
        (c.q j : ℝ)^2 := by
    intro j
    have hm : (((c.errorDenom : ℝ)^2 + ∑ i, (c.errorNumerators i : ℝ)^2)*
        (c.H : ℝ)^2)*(∑ t, (c.dual t j : ℝ)^2) <
        (c.errorDenom : ℝ)^2*(c.q j : ℝ)^2 := by
      exact_mod_cast hmargin j
    apply (mul_lt_mul_right hd2).mp
    calc
      (((1+c.errorBudget)*(c.H : ℝ)^2)*(∑ t, (c.dual t j : ℝ)^2))*
          (c.errorDenom : ℝ)^2 =
          (((1+c.errorBudget)*(c.errorDenom : ℝ)^2)*(c.H : ℝ)^2)*
            (∑ t, (c.dual t j : ℝ)^2) := by ring
      _ = (((c.errorDenom : ℝ)^2 + ∑ i, (c.errorNumerators i : ℝ)^2)*
          (c.H : ℝ)^2)*(∑ t, (c.dual t j : ℝ)^2) := by rw [hfactor]
      _ < (c.errorDenom : ℝ)^2*(c.q j : ℝ)^2 := hm
      _ = (c.q j : ℝ)^2*(c.errorDenom : ℝ)^2 := mul_comm _ _
  intro hroot
  have hl := triangular_dual_lattice_lower_bound (changeCoefficients a c.inverse)
    c.rows c.dual c.q ((1+c.errorBudget)*(c.H : ℝ)^2)
    (changed_coefficients_nonzero a c.inverse c.rows hcoeff ha) hdiag hupper hmR
  rw [recovered_sqNorm a c.coeffs c.inverse c.rows hcoeff hlast] at hl
  have hu := relation_lift_upper_bound a c.coeffs (fun i => x^i.val) (c.N : ℝ)
    ((c.H : ℝ)^2) c.errorBudget hroot hh
    (bounded_error_sqNorm (fun i => (c.coeffs i : ℝ)-(c.N : ℝ)*x^i.val)
      c.errorNumerators c.errorDenom hd herr)
  exact (not_lt_of_ge hu) hl

#print axioms bounded_error_sqNorm
#print axioms BoundedErrorTriangularData.ofCertificate_valid
#print axioms BoundedErrorTriangularData.excludes

end Feigenbaum
