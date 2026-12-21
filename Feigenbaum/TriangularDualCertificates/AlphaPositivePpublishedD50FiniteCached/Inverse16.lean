import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.LiteralCache
namespace Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem inverse_rows_cache_16 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) k => data.inverse (⟨16+r.val, by omega⟩ : Fin 51) k) r)) = [inverseRowList16, inverseRowList17, inverseRowList18, inverseRowList19] := by decide +kernel
theorem inverse_target_cache_16 :
    (List.ofFn fun (r : Fin 4) => List.ofFn ((fun (r : Fin 4) (j : Fin 51) => if (⟨16+r.val, by omega⟩ : Fin 51)=j then 1 else 0) r)) = [identityRowList16, identityRowList17, identityRowList18, identityRowList19] := by decide +kernel
theorem inverse_block_16 : ∀ r : Fin 4, ∀ j : Fin 51,
    (∑ k, data.inverse (⟨16+r.val, by omega⟩ : Fin 51) k*data.rows k j.castSucc) = if (⟨16+r.val, by omega⟩ : Fin 51)=j then 1 else 0 := by
  apply FastIntMatrix.mul_sound (fun (r : Fin 4) k => data.inverse (⟨16+r.val, by omega⟩ : Fin 51) k) (fun k (j : Fin 51) => data.rows k j.castSucc) (fun (r : Fin 4) (j : Fin 51) => if (⟨16+r.val, by omega⟩ : Fin 51)=j then 1 else 0)
  rw [inverse_rows_cache_16, basis_columns_cache, inverse_target_cache_16]
  decide +kernel
#print axioms inverse_block_16
end Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
