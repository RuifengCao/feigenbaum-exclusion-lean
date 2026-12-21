import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Data
namespace Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem scalar_checks :
  0 ≤ data.lo_num ∧ 0 < data.lo_den ∧ 0 < data.hi_den ∧
  data.lo_num * data.hi_den ≤ data.hi_num * data.lo_den ∧
  0 < data.N ∧ 0 < data.q := by decide +kernel

theorem last_check : ∀ i : Fin 51,
  (∑ k, data.inverse i k * data.rows k (Fin.last 51)) = data.coeffs i := by decide +kernel

theorem norm_check : ∀ j : Fin 51,
  (∑ t, data.dual t j ^ 2) ≤ (data.S : ℤ) := by decide +kernel

theorem margin_check : ((((51+1) * data.H^2 * data.S : ℕ) : ℤ) < data.q^2) := by decide +kernel

theorem error_check : ∀ i : Fin 51,
  (data.coeffs i - 1) * data.lo_den ^ i.val ≤ (data.N : ℤ) * data.lo_num ^ i.val ∧
  (data.N : ℤ) * data.hi_num ^ i.val ≤ (data.coeffs i + 1) * data.hi_den ^ i.val := by decide +kernel
#print axioms scalar_checks
#print axioms last_check
#print axioms norm_check
#print axioms margin_check
#print axioms error_check

end Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks
