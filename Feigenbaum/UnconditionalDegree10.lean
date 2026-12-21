import Feigenbaum.Analytic104
import Feigenbaum.PolynomialExclusion
import Feigenbaum.Certificates.EPlusPiP100D10
import Feigenbaum.Certificates.ETimesPiP100D10

namespace Feigenbaum
open scoped BigOperators

theorem e_plus_pi_degree10_matrix_enclosure :
    (Certificates.EPlusPiP100D10.data.lo : ℝ) ≤ Real.exp 1 + Real.pi ∧
      Real.exp 1 + Real.pi ≤ (Certificates.EPlusPiP100D10.data.hi : ℝ) := by
  convert e_plus_pi_original_enclosure100 using 1 <;>
    norm_num [Certificates.EPlusPiP100D10.data]

theorem e_plus_pi_degree10_exclusion
    (a : Fin 11 → ℤ) (ha : ∃ i, a i ≠ 0)
    (hheight : (∑ i, (a i : ℝ)^2) ≤ (551950131 : ℝ)^2) :
    (∑ i : Fin 11, (a i : ℝ)*(Real.exp 1 + Real.pi)^i.val) ≠ 0 :=
  Certificates.EPlusPiP100D10.data.excludes Certificates.EPlusPiP100D10.valid _
    e_plus_pi_degree10_matrix_enclosure a ha hheight

theorem e_plus_pi_polynomial_degree10_exclusion
    (P : Polynomial ℤ) (hP : P ≠ 0) (hdegree : P.natDegree ≤ 10)
    (hheight : (∑ i : Fin 11, (P.coeff i.val : ℝ)^2) ≤ (551950131 : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) (Real.exp 1 + Real.pi) ≠ 0 :=
  Certificates.EPlusPiP100D10.data.polynomial_excludes Certificates.EPlusPiP100D10.valid _
    e_plus_pi_degree10_matrix_enclosure P hP (Nat.lt_succ_of_le hdegree) hheight

#print axioms e_plus_pi_degree10_exclusion
#print axioms e_plus_pi_polynomial_degree10_exclusion

theorem e_times_pi_degree10_matrix_enclosure :
    (Certificates.ETimesPiP100D10.data.lo : ℝ) ≤ Real.exp 1 * Real.pi ∧
      Real.exp 1 * Real.pi ≤ (Certificates.ETimesPiP100D10.data.hi : ℝ) := by
  convert e_times_pi_original_enclosure100 using 1 <;>
    norm_num [Certificates.ETimesPiP100D10.data]

theorem e_times_pi_degree10_exclusion
    (a : Fin 11 → ℤ) (ha : ∃ i, a i ≠ 0)
    (hheight : (∑ i, (a i : ℝ)^2) ≤ (479483468 : ℝ)^2) :
    (∑ i : Fin 11, (a i : ℝ)*(Real.exp 1 * Real.pi)^i.val) ≠ 0 :=
  Certificates.ETimesPiP100D10.data.excludes Certificates.ETimesPiP100D10.valid _
    e_times_pi_degree10_matrix_enclosure a ha hheight

theorem e_times_pi_polynomial_degree10_exclusion
    (P : Polynomial ℤ) (hP : P ≠ 0) (hdegree : P.natDegree ≤ 10)
    (hheight : (∑ i : Fin 11, (P.coeff i.val : ℝ)^2) ≤ (479483468 : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) (Real.exp 1 * Real.pi) ≠ 0 :=
  Certificates.ETimesPiP100D10.data.polynomial_excludes Certificates.ETimesPiP100D10.valid _
    e_times_pi_degree10_matrix_enclosure P hP (Nat.lt_succ_of_le hdegree) hheight

#print axioms e_times_pi_degree10_exclusion
#print axioms e_times_pi_polynomial_degree10_exclusion

end Feigenbaum
