import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.LiteralCache
namespace Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem product_rows_cache_24 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) t => data.rows (⟨24+r.val, by omega⟩ : Fin 51) t) r)) = [basisRowList24, basisRowList25, basisRowList26, basisRowList27] := by decide +kernel
theorem product_target_cache_24 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) (j : Fin 51) => product (⟨24+r.val, by omega⟩ : Fin 51) j) r)) = [productRowList24, productRowList25, productRowList26, productRowList27] := by decide +kernel
theorem product_block_24 : ∀ r : Fin 4, ∀ j : Fin 51,
    (∑ t, data.rows (⟨24+r.val, by omega⟩ : Fin 51) t*data.dual t j) = product (⟨24+r.val, by omega⟩ : Fin 51) j := by
  apply FastIntMatrix.mul_sound (fun (r : Fin 4) t => data.rows (⟨24+r.val, by omega⟩ : Fin 51) t) data.dual (fun (r : Fin 4) (j : Fin 51) => product (⟨24+r.val, by omega⟩ : Fin 51) j)
  rw [product_rows_cache_24, dual_columns_cache, product_target_cache_24]
  decide +kernel
#print axioms product_block_24
end Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
