import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.LiteralCache
namespace Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem inverse_rows_cache_4 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) k => data.inverse (⟨4+r.val, by omega⟩ : Fin 51) k) r)) = [inverseRowList4, inverseRowList5, inverseRowList6, inverseRowList7] := by decide +kernel
theorem inverse_target_cache_4 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) (j : Fin 51) => if (⟨4+r.val, by omega⟩ : Fin 51)=j then 1 else 0) r)) = [identityRowList4, identityRowList5, identityRowList6, identityRowList7] := by decide +kernel
theorem inverse_block_4 : ∀ r : Fin 4, ∀ j : Fin 51,
    (∑ k, data.inverse (⟨4+r.val, by omega⟩ : Fin 51) k*data.rows k j.castSucc) = if (⟨4+r.val, by omega⟩ : Fin 51)=j then 1 else 0 := by
  apply FastIntMatrix.mul_sound (fun (r : Fin 4) k => data.inverse (⟨4+r.val, by omega⟩ : Fin 51) k) (fun k (j : Fin 51) => data.rows k j.castSucc) (fun (r : Fin 4) (j : Fin 51) => if (⟨4+r.val, by omega⟩ : Fin 51)=j then 1 else 0)
  rw [inverse_rows_cache_4, basis_columns_cache, inverse_target_cache_4]
  decide +kernel
#print axioms inverse_block_4
end Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
