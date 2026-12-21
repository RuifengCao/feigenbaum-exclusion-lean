import Feigenbaum.Certificates.DeltaPpublishedD10
import Feigenbaum.Certificates.AlphaPositivePpublishedD10

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Feigenbaum
open scoped BigOperators

/-- Both multiplication orders, for the actual 11-dimensional delta certificate. -/
theorem delta_degree10_inverse :
    (∀ i j : Fin 11,
      (∑ k : Fin 11, Certificates.DeltaPpublishedD10.data.rows i k.castSucc *
        Certificates.DeltaPpublishedD10.data.inverse k j) = if i = j then 1 else 0) ∧
    (∀ i j : Fin 11,
      (∑ k : Fin 11, Certificates.DeltaPpublishedD10.data.inverse i k *
        Certificates.DeltaPpublishedD10.data.rows k j.castSucc) = if i = j then 1 else 0) := by
  decide +kernel

/-- Both multiplication orders, for the actual 11-dimensional alpha certificate. -/
theorem alpha_degree10_inverse :
    (∀ i j : Fin 11,
      (∑ k : Fin 11, Certificates.AlphaPositivePpublishedD10.data.rows i k.castSucc *
        Certificates.AlphaPositivePpublishedD10.data.inverse k j) = if i = j then 1 else 0) ∧
    (∀ i j : Fin 11,
      (∑ k : Fin 11, Certificates.AlphaPositivePpublishedD10.data.inverse i k *
        Certificates.AlphaPositivePpublishedD10.data.rows k j.castSucc) = if i = j then 1 else 0) := by
  decide +kernel

#print axioms delta_degree10_inverse
#print axioms alpha_degree10_inverse
end Feigenbaum
