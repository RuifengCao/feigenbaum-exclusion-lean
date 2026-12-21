import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.LiteralCache
namespace Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem inverse_rows_cache_48 :
    (List.ofFn fun (r : Fin 3) => List.ofFn ((fun (r : Fin 3) k => data.inverse (⟨48+r.val, by omega⟩ : Fin 51) k) r)) = [inverseRowList48, inverseRowList49, inverseRowList50] := by decide +kernel
theorem inverse_target_cache_48 :
    (List.ofFn fun (r : Fin 3) => List.ofFn ((fun (r : Fin 3) (j : Fin 51) => if (⟨48+r.val, by omega⟩ : Fin 51)=j then 1 else 0) r)) = [identityRowList48, identityRowList49, identityRowList50] := by decide +kernel
theorem inverse_block_48 : ∀ r : Fin 3, ∀ j : Fin 51,
    (∑ k, data.inverse (⟨48+r.val, by omega⟩ : Fin 51) k*data.rows k j.castSucc) = if (⟨48+r.val, by omega⟩ : Fin 51)=j then 1 else 0 := by
  apply FastIntMatrix.mul_sound (fun (r : Fin 3) k => data.inverse (⟨48+r.val, by omega⟩ : Fin 51) k) (fun k (j : Fin 51) => data.rows k j.castSucc) (fun (r : Fin 3) (j : Fin 51) => if (⟨48+r.val, by omega⟩ : Fin 51)=j then 1 else 0)
  rw [inverse_rows_cache_48, basis_columns_cache, inverse_target_cache_48]
  decide +kernel
#print axioms inverse_block_48
end Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
