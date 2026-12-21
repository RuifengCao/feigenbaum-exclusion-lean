import Feigenbaum.Analytic512
import Feigenbaum.PolynomialExclusion
import Feigenbaum.Certificates.EPlusPiP500D20
import Feigenbaum.Certificates.ETimesPiP500D20

namespace Feigenbaum
open scoped BigOperators

theorem e_plus_pi_degree20_matrix_enclosure :
    (Certificates.EPlusPiP500D20.data.lo : ℝ) ≤ Real.exp 1 + Real.pi ∧
      Real.exp 1 + Real.pi ≤ (Certificates.EPlusPiP500D20.data.hi : ℝ) := by
  convert e_plus_pi_original_enclosure500 using 1 <;>
    norm_num [Certificates.EPlusPiP500D20.data]

theorem e_plus_pi_degree20_exclusion
    (a : Fin 21 → ℤ) (ha : ∃ i, a i ≠ 0)
    (hheight : (∑ i, (a i : ℝ)^2) ≤ (124556712582885668542785 : ℝ)^2) :
    (∑ i : Fin 21, (a i : ℝ)*(Real.exp 1 + Real.pi)^i.val) ≠ 0 :=
  Certificates.EPlusPiP500D20.data.excludes Certificates.EPlusPiP500D20.valid _
    e_plus_pi_degree20_matrix_enclosure a ha hheight

theorem e_plus_pi_polynomial_degree20_exclusion
    (P : Polynomial ℤ) (hP : P ≠ 0) (hdegree : P.natDegree ≤ 20)
    (hheight : (∑ i : Fin 21, (P.coeff i.val : ℝ)^2) ≤ (124556712582885668542785 : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) (Real.exp 1 + Real.pi) ≠ 0 :=
  Certificates.EPlusPiP500D20.data.polynomial_excludes Certificates.EPlusPiP500D20.valid _
    e_plus_pi_degree20_matrix_enclosure P hP (Nat.lt_succ_of_le hdegree) hheight

#print axioms e_plus_pi_degree20_exclusion
#print axioms e_plus_pi_polynomial_degree20_exclusion

theorem e_times_pi_degree20_matrix_enclosure :
    (Certificates.ETimesPiP500D20.data.lo : ℝ) ≤ Real.exp 1 * Real.pi ∧
      Real.exp 1 * Real.pi ≤ (Certificates.ETimesPiP500D20.data.hi : ℝ) := by
  convert e_times_pi_original_enclosure500 using 1 <;>
    norm_num [Certificates.ETimesPiP500D20.data]

theorem e_times_pi_degree20_exclusion
    (a : Fin 21 → ℤ) (ha : ∃ i, a i ≠ 0)
    (hheight : (∑ i, (a i : ℝ)^2) ≤ (108063503524067395521583 : ℝ)^2) :
    (∑ i : Fin 21, (a i : ℝ)*(Real.exp 1 * Real.pi)^i.val) ≠ 0 :=
  Certificates.ETimesPiP500D20.data.excludes Certificates.ETimesPiP500D20.valid _
    e_times_pi_degree20_matrix_enclosure a ha hheight

theorem e_times_pi_polynomial_degree20_exclusion
    (P : Polynomial ℤ) (hP : P ≠ 0) (hdegree : P.natDegree ≤ 20)
    (hheight : (∑ i : Fin 21, (P.coeff i.val : ℝ)^2) ≤ (108063503524067395521583 : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) (Real.exp 1 * Real.pi) ≠ 0 :=
  Certificates.ETimesPiP500D20.data.polynomial_excludes Certificates.ETimesPiP500D20.valid _
    e_times_pi_degree20_matrix_enclosure P hP (Nat.lt_succ_of_le hdegree) hheight

#print axioms e_times_pi_degree20_exclusion
#print axioms e_times_pi_polynomial_degree20_exclusion

end Feigenbaum
