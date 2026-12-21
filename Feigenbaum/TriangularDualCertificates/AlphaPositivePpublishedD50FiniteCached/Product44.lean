import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.LiteralCache
namespace Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem product_rows_cache_44 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) t => data.rows (⟨44+r.val, by omega⟩ : Fin 51) t) r)) = [basisRowList44, basisRowList45, basisRowList46, basisRowList47] := by decide +kernel
theorem product_target_cache_44 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) (j : Fin 51) => product (⟨44+r.val, by omega⟩ : Fin 51) j) r)) = [productRowList44, productRowList45, productRowList46, productRowList47] := by decide +kernel
theorem product_block_44 : ∀ r : Fin 4, ∀ j : Fin 51,
    (∑ t, data.rows (⟨44+r.val, by omega⟩ : Fin 51) t*data.dual t j) = product (⟨44+r.val, by omega⟩ : Fin 51) j := by
  apply FastIntMatrix.mul_sound (fun (r : Fin 4) t => data.rows (⟨44+r.val, by omega⟩ : Fin 51) t) data.dual (fun (r : Fin 4) (j : Fin 51) => product (⟨44+r.val, by omega⟩ : Fin 51) j)
  rw [product_rows_cache_44, dual_columns_cache, product_target_cache_44]
  decide +kernel
#print axioms product_block_44
end Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
