import Feigenbaum.DualCertificates.DeltaPpublishedD50FiniteBlocks.Data
import Feigenbaum.FastIntMatrix
namespace Feigenbaum.DualCertificates.DeltaPpublishedD50FiniteBlocks
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

theorem inverse_block_0_lists : ∀ r : Fin 4, ∀ j : Fin 51,
    (∑ k, data.inverse (⟨0 + r.val, by omega⟩ : Fin 51) k * data.rows k j.castSucc) = if (⟨0 + r.val, by omega⟩ : Fin 51) = j then 1 else 0 := by
  exact FastIntMatrix.mul_sound (fun (r : Fin 4) k => data.inverse (⟨0 + r.val, by omega⟩ : Fin 51) k)
    (fun k (j : Fin 51) => data.rows k j.castSucc) (fun (r : Fin 4) (j : Fin 51) => if (⟨0 + r.val, by omega⟩ : Fin 51) = j then 1 else 0) (by decide +kernel)
#print axioms inverse_block_0_lists
end Feigenbaum.DualCertificates.DeltaPpublishedD50FiniteBlocks
