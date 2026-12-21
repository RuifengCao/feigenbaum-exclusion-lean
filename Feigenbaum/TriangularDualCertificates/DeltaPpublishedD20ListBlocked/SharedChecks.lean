import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked.Data
-- GENERATED CANDIDATE: NOT LEAN CERTIFIED UNTIL A SUCCESSFUL TRUST-ZERO AUDIT.
namespace Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
theorem basis_bound : ∀ i k, |basis.toFin i k| ≤ basisBound := by decide +kernel
theorem inverse_bound : ∀ i k, |inverse.toFin i k| ≤ inverseBound := by decide +kernel
theorem basis_bound_nonneg : 0 ≤ basisBound := by decide +kernel
theorem inverse_bound_nonneg : 0 ≤ inverseBound := by decide +kernel
theorem scalar_checks :
  0 ≤ data.lo_num ∧ 0 < data.lo_den ∧ 0 < data.hi_den ∧
  data.lo_num*data.hi_den ≤ data.hi_num*data.lo_den ∧ 0 < data.N := by decide +kernel
#print axioms basis_bound
#print axioms inverse_bound
#print axioms scalar_checks
end Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked
