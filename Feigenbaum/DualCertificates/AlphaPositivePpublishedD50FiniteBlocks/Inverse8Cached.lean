import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.LiteralCache
namespace Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem inverse_rows_cache_8 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) k => data.inverse (⟨8 + r.val, by omega⟩ : Fin 51) k) r)) = [inverseRowList8, inverseRowList9, inverseRowList10, inverseRowList11] := by decide +kernel

theorem inverse_block_8_cached : ∀ r : Fin 4, ∀ j : Fin 51,
    (∑ k, data.inverse (⟨8 + r.val, by omega⟩ : Fin 51) k * data.rows k j.castSucc) = if (⟨8 + r.val, by omega⟩ : Fin 51) = j then 1 else 0 := by
  apply FastIntMatrix.mul_sound (fun (r : Fin 4) k => data.inverse (⟨8 + r.val, by omega⟩ : Fin 51) k) (fun k (j : Fin 51) => data.rows k j.castSucc) (fun (r : Fin 4) (j : Fin 51) => if (⟨8 + r.val, by omega⟩ : Fin 51) = j then 1 else 0)
  rw [inverse_rows_cache_8, basis_columns_cache]
  decide +kernel
#print axioms inverse_rows_cache_8
#print axioms inverse_block_8_cached
end Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks
