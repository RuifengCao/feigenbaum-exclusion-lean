import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.LiteralCache
namespace Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem product_rows_cache_28 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) t => data.rows (⟨28+r.val, by omega⟩ : Fin 51) t) r)) = [basisRowList28, basisRowList29, basisRowList30, basisRowList31] := by decide +kernel
theorem product_target_cache_28 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) (j : Fin 51) => product (⟨28+r.val, by omega⟩ : Fin 51) j) r)) = [productRowList28, productRowList29, productRowList30, productRowList31] := by decide +kernel
theorem product_block_28 : ∀ r : Fin 4, ∀ j : Fin 51,
    (∑ t, data.rows (⟨28+r.val, by omega⟩ : Fin 51) t*data.dual t j) = product (⟨28+r.val, by omega⟩ : Fin 51) j := by
  apply FastIntMatrix.mul_sound (fun (r : Fin 4) t => data.rows (⟨28+r.val, by omega⟩ : Fin 51) t) data.dual (fun (r : Fin 4) (j : Fin 51) => product (⟨28+r.val, by omega⟩ : Fin 51) j)
  rw [product_rows_cache_28, dual_columns_cache, product_target_cache_28]
  decide +kernel
#print axioms product_block_28
end Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
