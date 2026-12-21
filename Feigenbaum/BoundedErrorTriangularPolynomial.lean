import Feigenbaum.BoundedErrorTriangularData
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
STATUS: UNCOMPILED SOURCE CANDIDATE.  The round-five environment does not have
the pinned Lean runtime.  This file is absent from the certified entry point.
-/

namespace Feigenbaum

open scoped BigOperators

/-- Standard `Polynomial ℤ` interface to the coordinate-error certificate.
For a degree bound `D`, instantiate the certificate with `n = D + 1`.
The height convention is squared Euclidean coefficient norm, not maximum
coefficient height. -/
theorem BoundedErrorTriangularData.polynomial_excludes {n : ℕ}
    (c : BoundedErrorTriangularData n) (hc : c.Valid)
    (x : ℝ) (hx : c.lower ≤ x ∧ x ≤ c.upper)
    (P : Polynomial ℤ) (hP : P ≠ 0) (hdegree : P.natDegree < n)
    (hheight : (∑ i : Fin n, (P.coeff i.val : ℝ)^2) ≤ (c.H : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) x ≠ 0 := by
  have ha : ∃ i : Fin n, P.coeff i.val ≠ 0 := by
    refine ⟨⟨P.natDegree, hdegree⟩, ?_⟩
    simpa using (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have h := c.excludes hc x hx (fun i => P.coeff i.val) ha hheight
  rw [Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℝ) hdegree x]
  rw [← Fin.sum_univ_eq_sum_range]
  simpa using h

#print axioms BoundedErrorTriangularData.polynomial_excludes

end Feigenbaum
