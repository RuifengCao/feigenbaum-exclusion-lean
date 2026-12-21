import Feigenbaum.DualCertificates.DeltaPpublishedD50FiniteBlocks.Data
import Feigenbaum.FastIntMatrix
namespace Feigenbaum.DualCertificates.DeltaPpublishedD50FiniteBlocks
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem dual_block_0_lists : ∀ r : Fin 4, ∀ j : Fin 51,
    (∑ t, data.rows (⟨0 + r.val, by omega⟩ : Fin 51) t * data.dual t j) = if (⟨0 + r.val, by omega⟩ : Fin 51) = j then data.q else 0 := by
  exact FastIntMatrix.mul_sound (fun (r : Fin 4) t => data.rows (⟨0 + r.val, by omega⟩ : Fin 51) t)
    data.dual (fun (r : Fin 4) (j : Fin 51) => if (⟨0 + r.val, by omega⟩ : Fin 51) = j then data.q else 0) (by decide +kernel)
#print axioms dual_block_0_lists
end Feigenbaum.DualCertificates.DeltaPpublishedD50FiniteBlocks
