import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Inverse0
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Inverse4
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Inverse8
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Inverse12
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Inverse16
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Inverse20
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Inverse24
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Inverse28
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Inverse32
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Inverse36
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Inverse40
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Inverse44
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Inverse48
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Product0
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Product4
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Product8
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Product12
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Product16
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Product20
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Product24
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Product28
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Product32
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Product36
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Product40
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Product44
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Product48
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Auxiliary
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Margin0
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Margin4
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Margin8
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Margin12
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Margin16
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Margin20
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Margin24
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Margin28
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Margin32
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Margin36
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Margin40
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Margin44
import Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.Margin48
namespace Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false

theorem inverse_check : ∀ i : Fin 51, ∀ j : Fin 51, (∑ k, data.inverse i k*data.rows k j.castSucc) = if i=j then 1 else 0 := by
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
  · exact inverse_block_20 (0 : Fin 4)
  · exact inverse_block_20 (1 : Fin 4)
  · exact inverse_block_20 (2 : Fin 4)
  · exact inverse_block_20 (3 : Fin 4)
  · exact inverse_block_24 (0 : Fin 4)
  · exact inverse_block_24 (1 : Fin 4)
  · exact inverse_block_24 (2 : Fin 4)
  · exact inverse_block_24 (3 : Fin 4)
  · exact inverse_block_28 (0 : Fin 4)
  · exact inverse_block_28 (1 : Fin 4)
  · exact inverse_block_28 (2 : Fin 4)
  · exact inverse_block_28 (3 : Fin 4)
  · exact inverse_block_32 (0 : Fin 4)
  · exact inverse_block_32 (1 : Fin 4)
  · exact inverse_block_32 (2 : Fin 4)
  · exact inverse_block_32 (3 : Fin 4)
  · exact inverse_block_36 (0 : Fin 4)
  · exact inverse_block_36 (1 : Fin 4)
  · exact inverse_block_36 (2 : Fin 4)
  · exact inverse_block_36 (3 : Fin 4)
  · exact inverse_block_40 (0 : Fin 4)
  · exact inverse_block_40 (1 : Fin 4)
  · exact inverse_block_40 (2 : Fin 4)
  · exact inverse_block_40 (3 : Fin 4)
  · exact inverse_block_44 (0 : Fin 4)
  · exact inverse_block_44 (1 : Fin 4)
  · exact inverse_block_44 (2 : Fin 4)
  · exact inverse_block_44 (3 : Fin 4)
  · exact inverse_block_48 (0 : Fin 3)
  · exact inverse_block_48 (1 : Fin 3)
  · exact inverse_block_48 (2 : Fin 3)

theorem product_check : ∀ i : Fin 51, ∀ j : Fin 51, (∑ t, data.rows i t*data.dual t j) = product i j := by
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
  · exact product_block_20 (0 : Fin 4)
  · exact product_block_20 (1 : Fin 4)
  · exact product_block_20 (2 : Fin 4)
  · exact product_block_20 (3 : Fin 4)
  · exact product_block_24 (0 : Fin 4)
  · exact product_block_24 (1 : Fin 4)
  · exact product_block_24 (2 : Fin 4)
  · exact product_block_24 (3 : Fin 4)
  · exact product_block_28 (0 : Fin 4)
  · exact product_block_28 (1 : Fin 4)
  · exact product_block_28 (2 : Fin 4)
  · exact product_block_28 (3 : Fin 4)
  · exact product_block_32 (0 : Fin 4)
  · exact product_block_32 (1 : Fin 4)
  · exact product_block_32 (2 : Fin 4)
  · exact product_block_32 (3 : Fin 4)
  · exact product_block_36 (0 : Fin 4)
  · exact product_block_36 (1 : Fin 4)
  · exact product_block_36 (2 : Fin 4)
  · exact product_block_36 (3 : Fin 4)
  · exact product_block_40 (0 : Fin 4)
  · exact product_block_40 (1 : Fin 4)
  · exact product_block_40 (2 : Fin 4)
  · exact product_block_40 (3 : Fin 4)
  · exact product_block_44 (0 : Fin 4)
  · exact product_block_44 (1 : Fin 4)
  · exact product_block_44 (2 : Fin 4)
  · exact product_block_44 (3 : Fin 4)
  · exact product_block_48 (0 : Fin 3)
  · exact product_block_48 (1 : Fin 3)
  · exact product_block_48 (2 : Fin 3)

theorem margin_check : ∀ i : Fin 51, (((((51+1)*data.H^2 : ℕ) : ℤ)*(∑ t, data.dual t i^2)) < (data.q i)^2) := by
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
  · exact margin_block_20 (0 : Fin 4)
  · exact margin_block_20 (1 : Fin 4)
  · exact margin_block_20 (2 : Fin 4)
  · exact margin_block_20 (3 : Fin 4)
  · exact margin_block_24 (0 : Fin 4)
  · exact margin_block_24 (1 : Fin 4)
  · exact margin_block_24 (2 : Fin 4)
  · exact margin_block_24 (3 : Fin 4)
  · exact margin_block_28 (0 : Fin 4)
  · exact margin_block_28 (1 : Fin 4)
  · exact margin_block_28 (2 : Fin 4)
  · exact margin_block_28 (3 : Fin 4)
  · exact margin_block_32 (0 : Fin 4)
  · exact margin_block_32 (1 : Fin 4)
  · exact margin_block_32 (2 : Fin 4)
  · exact margin_block_32 (3 : Fin 4)
  · exact margin_block_36 (0 : Fin 4)
  · exact margin_block_36 (1 : Fin 4)
  · exact margin_block_36 (2 : Fin 4)
  · exact margin_block_36 (3 : Fin 4)
  · exact margin_block_40 (0 : Fin 4)
  · exact margin_block_40 (1 : Fin 4)
  · exact margin_block_40 (2 : Fin 4)
  · exact margin_block_40 (3 : Fin 4)
  · exact margin_block_44 (0 : Fin 4)
  · exact margin_block_44 (1 : Fin 4)
  · exact margin_block_44 (2 : Fin 4)
  · exact margin_block_44 (3 : Fin 4)
  · exact margin_block_48 (0 : Fin 3)
  · exact margin_block_48 (1 : Fin 3)
  · exact margin_block_48 (2 : Fin 3)
theorem valid : data.Valid := by
  rcases scalar_checks with ⟨h1,h2,h3,h4,h5⟩
  refine ⟨h1,h2,h3,h4,h5,inverse_check,last_check,?_,?_,margin_check,error_check⟩
  · intro j
    exact (product_check j j).trans (product_diagonal j)
  · intro i j hij
    exact (product_check i j).trans (product_upper i j hij)
theorem excludes (x : ℝ) (hx : data.lower ≤ x ∧ x ≤ data.upper)
    (P : Polynomial ℤ) (hP : P ≠ 0) (hd : P.natDegree ≤ 50)
    (hh : (∑ i : Fin 51, (P.coeff i.val : ℝ)^2) ≤ (343087727 : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) x ≠ 0 :=
  data.polynomial_excludes valid x hx P hP (Nat.lt_succ_of_le hd) hh
#print axioms valid
#print axioms excludes
end Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached
