import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Data
namespace Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem margin_block_20 : ∀ r : Fin 1,
    ((((21+1)*data.H^2 : ℕ) : ℤ)*(∑ t, data.dual t (⟨20+r.val, by omega⟩ : Fin 21)^2)) < (data.q (⟨20+r.val, by omega⟩ : Fin 21))^2 := by decide +kernel
#print axioms margin_block_20
end Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached
