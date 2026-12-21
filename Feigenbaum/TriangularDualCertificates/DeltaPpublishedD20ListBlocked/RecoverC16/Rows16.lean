import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked.RecoverC16.Setup
-- GENERATED CANDIDATE: NOT LEAN CERTIFIED UNTIL A SUCCESSFUL TRUST-ZERO AUDIT.
namespace Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace RecoverC16
theorem dot_block_16 : ∀ r : Fin 5,
    FastIntMatrix.dot (inverse.row (⟨16+r.val, by omega⟩ : Fin 21)) vList = w (⟨16+r.val, by omega⟩ : Fin 21) := by decide +kernel
#print axioms dot_block_16
end RecoverC16
end Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked
