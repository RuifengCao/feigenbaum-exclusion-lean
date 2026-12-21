import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.LiteralCache
namespace Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem inverse_rows_cache_20 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) k => data.inverse (⟨20+r.val, by omega⟩ : Fin 51) k) r)) = [inverseRowList20, inverseRowList21, inverseRowList22, inverseRowList23] := by decide +kernel
theorem inverse_target_cache_20 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) (j : Fin 51) => if (⟨20+r.val, by omega⟩ : Fin 51)=j then 1 else 0) r)) = [identityRowList20, identityRowList21, identityRowList22, identityRowList23] := by decide +kernel
theorem inverse_block_20 : ∀ r : Fin 4, ∀ j : Fin 51,
    (∑ k, data.inverse (⟨20+r.val, by omega⟩ : Fin 51) k*data.rows k j.castSucc) = if (⟨20+r.val, by omega⟩ : Fin 51)=j then 1 else 0 := by
  apply FastIntMatrix.mul_sound (fun (r : Fin 4) k => data.inverse (⟨20+r.val, by omega⟩ : Fin 51) k) (fun k (j : Fin 51) => data.rows k j.castSucc) (fun (r : Fin 4) (j : Fin 51) => if (⟨20+r.val, by omega⟩ : Fin 51)=j then 1 else 0)
  rw [inverse_rows_cache_20, basis_columns_cache, inverse_target_cache_20]
  decide +kernel
#print axioms inverse_block_20
end Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
