import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.LiteralCache
namespace Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem inverse_rows_cache_28 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) k => data.inverse (⟨28 + r.val, by omega⟩ : Fin 51) k) r)) = [inverseRowList28, inverseRowList29, inverseRowList30, inverseRowList31] := by decide +kernel

theorem inverse_block_28_cached : ∀ r : Fin 4, ∀ j : Fin 51,
    (∑ k, data.inverse (⟨28 + r.val, by omega⟩ : Fin 51) k * data.rows k j.castSucc) = if (⟨28 + r.val, by omega⟩ : Fin 51) = j then 1 else 0 := by
  apply FastIntMatrix.mul_sound (fun (r : Fin 4) k => data.inverse (⟨28 + r.val, by omega⟩ : Fin 51) k) (fun k (j : Fin 51) => data.rows k j.castSucc) (fun (r : Fin 4) (j : Fin 51) => if (⟨28 + r.val, by omega⟩ : Fin 51) = j then 1 else 0)
  rw [inverse_rows_cache_28, basis_columns_cache]
  decide +kernel
#print axioms inverse_rows_cache_28
#print axioms inverse_block_28_cached
end Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks
