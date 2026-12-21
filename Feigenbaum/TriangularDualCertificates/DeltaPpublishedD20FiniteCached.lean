import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Inverse0
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Inverse4
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Inverse8
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Inverse12
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Inverse16
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Inverse20
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Product0
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Product4
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Product8
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Product12
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Product16
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Product20
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Auxiliary
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Margin0
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Margin4
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Margin8
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Margin12
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Margin16
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached.Margin20
namespace Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem inverse_check : ∀ i : Fin 21, ∀ j : Fin 21, (∑ k, data.inverse i k*data.rows k j.castSucc) = if i=j then 1 else 0 := by
  intro i
  fin_cases i
  · exact inverse_block_0 (0 : Fin 4)
  · exact inverse_block_0 (1 : Fin 4)
  · exact inverse_block_0 (2 : Fin 4)
  · exact inverse_block_0 (3 : Fin 4)
  · exact inverse_block_4 (0 : Fin 4)
  · exact inverse_block_4 (1 : Fin 4)
  · exact inverse_block_4 (2 : Fin 4)
  · exact inverse_block_4 (3 : Fin 4)
  · exact inverse_block_8 (0 : Fin 4)
  · exact inverse_block_8 (1 : Fin 4)
  · exact inverse_block_8 (2 : Fin 4)
  · exact inverse_block_8 (3 : Fin 4)
  · exact inverse_block_12 (0 : Fin 4)
  · exact inverse_block_12 (1 : Fin 4)
  · exact inverse_block_12 (2 : Fin 4)
  · exact inverse_block_12 (3 : Fin 4)
  · exact inverse_block_16 (0 : Fin 4)
  · exact inverse_block_16 (1 : Fin 4)
  · exact inverse_block_16 (2 : Fin 4)
  · exact inverse_block_16 (3 : Fin 4)
  · exact inverse_block_20 (0 : Fin 1)

theorem product_check : ∀ i : Fin 21, ∀ j : Fin 21, (∑ t, data.rows i t*data.dual t j) = product i j := by
  intro i
  fin_cases i
  · exact product_block_0 (0 : Fin 4)
  · exact product_block_0 (1 : Fin 4)
  · exact product_block_0 (2 : Fin 4)
  · exact product_block_0 (3 : Fin 4)
  · exact product_block_4 (0 : Fin 4)
  · exact product_block_4 (1 : Fin 4)
  · exact product_block_4 (2 : Fin 4)
  · exact product_block_4 (3 : Fin 4)
  · exact product_block_8 (0 : Fin 4)
  · exact product_block_8 (1 : Fin 4)
  · exact product_block_8 (2 : Fin 4)
  · exact product_block_8 (3 : Fin 4)
  · exact product_block_12 (0 : Fin 4)
  · exact product_block_12 (1 : Fin 4)
  · exact product_block_12 (2 : Fin 4)
  · exact product_block_12 (3 : Fin 4)
  · exact product_block_16 (0 : Fin 4)
  · exact product_block_16 (1 : Fin 4)
  · exact product_block_16 (2 : Fin 4)
  · exact product_block_16 (3 : Fin 4)
  · exact product_block_20 (0 : Fin 1)

theorem margin_check : ∀ i : Fin 21, (((((21+1)*data.H^2 : ℕ) : ℤ)*(∑ t, data.dual t i^2)) < (data.q i)^2) := by
  intro i
  fin_cases i
  · exact margin_block_0 (0 : Fin 4)
  · exact margin_block_0 (1 : Fin 4)
  · exact margin_block_0 (2 : Fin 4)
  · exact margin_block_0 (3 : Fin 4)
  · exact margin_block_4 (0 : Fin 4)
  · exact margin_block_4 (1 : Fin 4)
  · exact margin_block_4 (2 : Fin 4)
  · exact margin_block_4 (3 : Fin 4)
  · exact margin_block_8 (0 : Fin 4)
  · exact margin_block_8 (1 : Fin 4)
  · exact margin_block_8 (2 : Fin 4)
  · exact margin_block_8 (3 : Fin 4)
  · exact margin_block_12 (0 : Fin 4)
  · exact margin_block_12 (1 : Fin 4)
  · exact margin_block_12 (2 : Fin 4)
  · exact margin_block_12 (3 : Fin 4)
  · exact margin_block_16 (0 : Fin 4)
  · exact margin_block_16 (1 : Fin 4)
  · exact margin_block_16 (2 : Fin 4)
  · exact margin_block_16 (3 : Fin 4)
  · exact margin_block_20 (0 : Fin 1)
theorem valid : data.Valid := by
  rcases scalar_checks with ⟨h1,h2,h3,h4,h5⟩
  refine ⟨h1,h2,h3,h4,h5,inverse_check,last_check,?_,?_,margin_check,error_check⟩
  · intro j
    exact (product_check j j).trans (product_diagonal j)
  · intro i j hij
    exact (product_check i j).trans (product_upper i j hij)
theorem excludes (x : ℝ) (hx : data.lower ≤ x ∧ x ≤ data.upper)
    (P : Polynomial ℤ) (hP : P ≠ 0) (hd : P.natDegree ≤ 20)
    (hh : (∑ i : Fin 21, (P.coeff i.val : ℝ)^2) ≤ (89558406247766094623993 : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) x ≠ 0 :=
  data.polynomial_excludes valid x hx P hP (Nat.lt_succ_of_le hd) hh
#print axioms valid
#print axioms excludes
end Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20FiniteCached
