import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked.TriC16.Setup
-- GENERATED CANDIDATE: NOT LEAN CERTIFIED UNTIL A SUCCESSFUL TRUST-ZERO AUDIT.
namespace Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace TriC16
theorem dot_block_8 : ∀ r : Fin 8,
    FastIntMatrix.dot (basis.row (⟨8+r.val, by omega⟩ : Fin 21)) vList = w (⟨8+r.val, by omega⟩ : Fin 21) := by decide +kernel
#print axioms dot_block_8
end TriC16
end Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked
