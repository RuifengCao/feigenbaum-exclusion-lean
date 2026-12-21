import Feigenbaum.Analytic512
import Feigenbaum.DualCertificates.EPlusPiP500D40
import Feigenbaum.DualCertificates.ETimesPiP500D40

namespace Feigenbaum
open scoped BigOperators

theorem e_plus_pi_dual40_enclosure :
    DualCertificates.EPlusPiP500D40.data.lower ≤ Real.exp 1 + Real.pi ∧
      Real.exp 1 + Real.pi ≤ DualCertificates.EPlusPiP500D40.data.upper := by
  convert e_plus_pi_original_enclosure500 using 1 <;>
    norm_num [DualData.lower, DualData.upper, DualCertificates.EPlusPiP500D40.data]

theorem e_plus_pi_polynomial_degree40_exclusion
    (P : Polynomial ℤ) (hP : P ≠ 0) (hd : P.natDegree ≤ 40)
    (hh : (∑ i : Fin 41, (P.coeff i.val : ℝ)^2) ≤ (17433475778 : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) (Real.exp 1 + Real.pi) ≠ 0 :=
  DualCertificates.EPlusPiP500D40.excludes _ e_plus_pi_dual40_enclosure P hP hd hh
#print axioms e_plus_pi_polynomial_degree40_exclusion

theorem e_times_pi_dual40_enclosure :
    DualCertificates.ETimesPiP500D40.data.lower ≤ Real.exp 1 * Real.pi ∧
      Real.exp 1 * Real.pi ≤ DualCertificates.ETimesPiP500D40.data.upper := by
  convert e_times_pi_original_enclosure500 using 1 <;>
    norm_num [DualData.lower, DualData.upper, DualCertificates.ETimesPiP500D40.data]

theorem e_times_pi_polynomial_degree40_exclusion
    (P : Polynomial ℤ) (hP : P ≠ 0) (hd : P.natDegree ≤ 40)
    (hh : (∑ i : Fin 41, (P.coeff i.val : ℝ)^2) ≤ (15221894379 : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) (Real.exp 1 * Real.pi) ≠ 0 :=
  DualCertificates.ETimesPiP500D40.excludes _ e_times_pi_dual40_enclosure P hP hd hh
#print axioms e_times_pi_polynomial_degree40_exclusion

end Feigenbaum
