import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked.Data
-- GENERATED CANDIDATE: NOT LEAN CERTIFIED UNTIL A SUCCESSFUL TRUST-ZERO AUDIT.
namespace Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
theorem margin_block_16 : ∀ r : Fin 5,
    ((((21+1)*data.H^2 : ℕ) : ℤ)*(∑ t, data.dual t (⟨16+r.val, by omega⟩ : Fin 21)^2)) < (data.q (⟨16+r.val, by omega⟩ : Fin 21))^2 := by decide +kernel
theorem error_block_16 : ∀ r : Fin 5,
    (data.coeffs (⟨16+r.val, by omega⟩ : Fin 21)-1)*data.lo_den^(⟨16+r.val, by omega⟩ : Fin 21).val ≤ (data.N : ℤ)*data.lo_num^(⟨16+r.val, by omega⟩ : Fin 21).val ∧
    (data.N : ℤ)*data.hi_num^(⟨16+r.val, by omega⟩ : Fin 21).val ≤ (data.coeffs (⟨16+r.val, by omega⟩ : Fin 21)+1)*data.hi_den^(⟨16+r.val, by omega⟩ : Fin 21).val := by decide +kernel
#print axioms margin_block_16
#print axioms error_block_16
end Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked
