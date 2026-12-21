import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.LiteralCache
namespace Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem product_rows_cache_20 :
    (List.ofFn fun (r : Fin 1) => List.ofFn ((fun (r : Fin 1) t => data.rows (⟨20+r.val, by omega⟩ : Fin 21) t) r)) = [basisRowList20] := by decide +kernel
theorem product_target_cache_20 :
    (List.ofFn fun (r : Fin 1) => List.ofFn ((fun (r : Fin 1) (j : Fin 21) => product (⟨20+r.val, by omega⟩ : Fin 21) j) r)) = [productRowList20] := by decide +kernel
theorem product_block_20 : ∀ r : Fin 1, ∀ j : Fin 21,
    (∑ t, data.rows (⟨20+r.val, by omega⟩ : Fin 21) t*data.dual t j) = product (⟨20+r.val, by omega⟩ : Fin 21) j := by
  apply FastIntMatrix.mul_sound (fun (r : Fin 1) t => data.rows (⟨20+r.val, by omega⟩ : Fin 21) t) data.dual (fun (r : Fin 1) (j : Fin 21) => product (⟨20+r.val, by omega⟩ : Fin 21) j)
  rw [product_rows_cache_20, dual_columns_cache, product_target_cache_20]
  decide +kernel
#print axioms product_block_20
end Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached
