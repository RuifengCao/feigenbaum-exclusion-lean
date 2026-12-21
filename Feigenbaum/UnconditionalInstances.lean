import Feigenbaum.Analytic
import Feigenbaum.LatticeInstances
import Feigenbaum.PolynomialExclusion

namespace Feigenbaum
open scoped BigOperators

theorem e_plus_pi_matrix_enclosure :
    (Certificates.EPlusPiP50D5.data.lo : ℝ) ≤ Real.exp 1 + Real.pi ∧
      Real.exp 1 + Real.pi ≤ (Certificates.EPlusPiP50D5.data.hi : ℝ) := by
  convert e_plus_pi_original_enclosure using 1 <;>
    norm_num [Certificates.EPlusPiP50D5.data, e_plus_piFarey,
      FareyCertificate.lower, FareyCertificate.upper]

theorem e_times_pi_matrix_enclosure :
    (Certificates.ETimesPiP50D5.data.lo : ℝ) ≤ Real.exp 1 * Real.pi ∧
      Real.exp 1 * Real.pi ≤ (Certificates.ETimesPiP50D5.data.hi : ℝ) := by
  convert e_times_pi_original_enclosure using 1 <;>
    norm_num [Certificates.ETimesPiP50D5.data, e_times_piFarey,
      FareyCertificate.lower, FareyCertificate.upper]

/-- A complete, unconditional finite exclusion for the actual real e+pi. -/
theorem e_plus_pi_degree5_exclusion
    (a : Fin 6 → ℤ) (ha : ∃ i, a i ≠ 0)
    (hheight : (∑ i, (a i : ℝ)^2) ≤ (113462122 : ℝ)^2) :
    (∑ i : Fin 6, (a i : ℝ)*(Real.exp 1 + Real.pi)^i.val) ≠ 0 :=
  e_plus_pi_degree5_conditional _ e_plus_pi_matrix_enclosure a ha hheight

/-- A complete, unconditional finite exclusion for the actual real e*pi. -/
theorem e_times_pi_degree5_exclusion
    (a : Fin 6 → ℤ) (ha : ∃ i, a i ≠ 0)
    (hheight : (∑ i, (a i : ℝ)^2) ≤ (92907995 : ℝ)^2) :
    (∑ i : Fin 6, (a i : ℝ)*(Real.exp 1 * Real.pi)^i.val) ≠ 0 :=
  e_times_pi_degree5_conditional _ e_times_pi_matrix_enclosure a ha hheight

theorem e_plus_pi_polynomial_degree5_exclusion
    (P : Polynomial ℤ) (hP : P ≠ 0) (hdegree : P.natDegree ≤ 5)
    (hheight : (∑ i : Fin 6, (P.coeff i.val : ℝ)^2) ≤ (113462122 : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) (Real.exp 1 + Real.pi) ≠ 0 :=
  Certificates.EPlusPiP50D5.data.polynomial_excludes
    Certificates.EPlusPiP50D5.valid _ e_plus_pi_matrix_enclosure P hP
    (Nat.lt_succ_of_le hdegree) hheight

theorem e_times_pi_polynomial_degree5_exclusion
    (P : Polynomial ℤ) (hP : P ≠ 0) (hdegree : P.natDegree ≤ 5)
    (hheight : (∑ i : Fin 6, (P.coeff i.val : ℝ)^2) ≤ (92907995 : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) (Real.exp 1 * Real.pi) ≠ 0 :=
  Certificates.ETimesPiP50D5.data.polynomial_excludes
    Certificates.ETimesPiP50D5.valid _ e_times_pi_matrix_enclosure P hP
    (Nat.lt_succ_of_le hdegree) hheight

#print axioms e_plus_pi_degree5_exclusion
#print axioms e_times_pi_degree5_exclusion
#print axioms e_plus_pi_polynomial_degree5_exclusion
#print axioms e_times_pi_polynomial_degree5_exclusion
end Feigenbaum
