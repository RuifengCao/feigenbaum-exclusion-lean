import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.LiteralCache
namespace Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem inverse_rows_cache_20 :
    (List.ofFn fun (r : Fin 1) => List.ofFn ((fun (r : Fin 1) k => data.inverse (⟨20+r.val, by omega⟩ : Fin 21) k) r)) = [inverseRowList20] := by decide +kernel
theorem inverse_target_cache_20 :
    (List.ofFn fun (r : Fin 1) => List.ofFn ((fun (r : Fin 1) (j : Fin 21) => if (⟨20+r.val, by omega⟩ : Fin 21)=j then 1 else 0) r)) = [identityRowList20] := by decide +kernel
theorem inverse_block_20 : ∀ r : Fin 1, ∀ j : Fin 21,
    (∑ k, data.inverse (⟨20+r.val, by omega⟩ : Fin 21) k*data.rows k j.castSucc) = if (⟨20+r.val, by omega⟩ : Fin 21)=j then 1 else 0 := by
  apply FastIntMatrix.mul_sound (fun (r : Fin 1) k => data.inverse (⟨20+r.val, by omega⟩ : Fin 21) k) (fun k (j : Fin 21) => data.rows k j.castSucc) (fun (r : Fin 1) (j : Fin 21) => if (⟨20+r.val, by omega⟩ : Fin 21)=j then 1 else 0)
  rw [inverse_rows_cache_20, basis_columns_cache, inverse_target_cache_20]
  decide +kernel
#print axioms inverse_block_20
end Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached
