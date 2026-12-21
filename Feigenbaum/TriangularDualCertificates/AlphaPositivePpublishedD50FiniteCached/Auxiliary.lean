import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Data
namespace Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem scalar_checks :
  0 ≤ data.lo_num ∧ 0 < data.lo_den ∧ 0 < data.hi_den ∧
  data.lo_num*data.hi_den ≤ data.hi_num*data.lo_den ∧ 0 < data.N := by decide +kernel
theorem last_check : ∀ i : Fin 51,
  (∑ k, data.inverse i k*data.rows k (Fin.last 51)) = data.coeffs i := by decide +kernel
theorem product_diagonal : ∀ j : Fin 51, product j j = data.q j := by
  intro j
  simp [product]
theorem product_upper : ∀ i j : Fin 51, i < j → product i j = 0 := by
  intro i j hij
  simp [product,hij]
theorem error_check : ∀ i : Fin 51,
  (data.coeffs i-1)*data.lo_den^i.val ≤ (data.N : ℤ)*data.lo_num^i.val ∧
  (data.N : ℤ)*data.hi_num^i.val ≤ (data.coeffs i+1)*data.hi_den^i.val := by decide +kernel
#print axioms scalar_checks
#print axioms last_check
#print axioms product_diagonal
#print axioms product_upper
#print axioms error_check
end Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
