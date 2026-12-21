import Feigenbaum.DualCertificates.DeltaPpublishedD50FiniteBlocks.Data
namespace Feigenbaum.DualCertificates.DeltaPpublishedD50FiniteBlocks
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem dual_block_0 : ∀ r : Fin 4, ∀ j : Fin 51, (∑ t, data.rows (⟨0 + r.val, by omega⟩ : Fin 51) t * data.dual t j) = if (⟨0 + r.val, by omega⟩ : Fin 51) = j then data.q else 0 := by decide +kernel
#print axioms dual_block_0
end Feigenbaum.DualCertificates.DeltaPpublishedD50FiniteBlocks
