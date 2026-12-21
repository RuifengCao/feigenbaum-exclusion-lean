import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Data
namespace Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem margin_block_16 : ∀ r : Fin 4,
    ((((51+1)*data.H^2 : ℕ) : ℤ)*(∑ t, data.dual t (⟨16+r.val, by omega⟩ : Fin 51)^2)) < (data.q (⟨16+r.val, by omega⟩ : Fin 51))^2 := by decide +kernel
#print axioms margin_block_16
end Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
