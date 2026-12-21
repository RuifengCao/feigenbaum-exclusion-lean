import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.LiteralCache
namespace Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem product_rows_cache_20 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) t => data.rows (⟨20+r.val, by omega⟩ : Fin 51) t) r)) = [basisRowList20, basisRowList21, basisRowList22, basisRowList23] := by decide +kernel
theorem product_target_cache_20 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) (j : Fin 51) => product (⟨20+r.val, by omega⟩ : Fin 51) j) r)) = [productRowList20, productRowList21, productRowList22, productRowList23] := by decide +kernel
theorem product_block_20 : ∀ r : Fin 4, ∀ j : Fin 51,
    (∑ t, data.rows (⟨20+r.val, by omega⟩ : Fin 51) t*data.dual t j) = product (⟨20+r.val, by omega⟩ : Fin 51) j := by
  apply FastIntMatrix.mul_sound (fun (r : Fin 4) t => data.rows (⟨20+r.val, by omega⟩ : Fin 51) t) data.dual (fun (r : Fin 4) (j : Fin 51) => product (⟨20+r.val, by omega⟩ : Fin 51) j)
  rw [product_rows_cache_20, dual_columns_cache, product_target_cache_20]
  decide +kernel
#print axioms product_block_20
end Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
