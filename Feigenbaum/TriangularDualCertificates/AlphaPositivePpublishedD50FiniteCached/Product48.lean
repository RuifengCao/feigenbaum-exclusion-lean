import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.LiteralCache
namespace Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem product_rows_cache_48 :
    (List.ofFn fun (r : Fin 3) => List.ofFn ((fun (r : Fin 3) t => data.rows (⟨48+r.val, by omega⟩ : Fin 51) t) r)) = [basisRowList48, basisRowList49, basisRowList50] := by decide +kernel
theorem product_target_cache_48 :
    (List.ofFn fun (r : Fin 3) => List.ofFn ((fun (r : Fin 3) (j : Fin 51) => product (⟨48+r.val, by omega⟩ : Fin 51) j) r)) = [productRowList48, productRowList49, productRowList50] := by decide +kernel
theorem product_block_48 : ∀ r : Fin 3, ∀ j : Fin 51,
    (∑ t, data.rows (⟨48+r.val, by omega⟩ : Fin 51) t*data.dual t j) = product (⟨48+r.val, by omega⟩ : Fin 51) j := by
  apply FastIntMatrix.mul_sound (fun (r : Fin 3) t => data.rows (⟨48+r.val, by omega⟩ : Fin 51) t) data.dual (fun (r : Fin 3) (j : Fin 51) => product (⟨48+r.val, by omega⟩ : Fin 51) j)
  rw [product_rows_cache_48, dual_columns_cache, product_target_cache_48]
  decide +kernel
#print axioms product_block_48
end Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
