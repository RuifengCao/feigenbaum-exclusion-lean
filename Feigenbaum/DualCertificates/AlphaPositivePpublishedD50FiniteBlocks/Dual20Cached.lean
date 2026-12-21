import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.LiteralCache
namespace Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem dual_rows_cache_20 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) t => data.rows (⟨20 + r.val, by omega⟩ : Fin 51) t) r)) = [basisRowList20, basisRowList21, basisRowList22, basisRowList23] := by decide +kernel

theorem dual_block_20_cached : ∀ r : Fin 4, ∀ j : Fin 51,
    (∑ t, data.rows (⟨20 + r.val, by omega⟩ : Fin 51) t * data.dual t j) = if (⟨20 + r.val, by omega⟩ : Fin 51) = j then data.q else 0 := by
  apply FastIntMatrix.mul_sound (fun (r : Fin 4) t => data.rows (⟨20 + r.val, by omega⟩ : Fin 51) t) data.dual (fun (r : Fin 4) (j : Fin 51) => if (⟨20 + r.val, by omega⟩ : Fin 51) = j then data.q else 0)
  rw [dual_rows_cache_20, dual_columns_cache]
  decide +kernel
#print axioms dual_rows_cache_20
#print axioms dual_block_20_cached
end Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks
