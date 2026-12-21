import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked.RecoverC0.Complete
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked.RecoverC16.Complete
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked.TriC0.Complete
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked.TriC16.Complete
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked.Auxiliary0
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked.Auxiliary8
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked.Auxiliary16
-- GENERATED CANDIDATE: NOT LEAN CERTIFIED UNTIL A SUCCESSFUL TRUST-ZERO AUDIT.
namespace Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
theorem recovery_check : ∀ i : Fin 21, ∀ j : Fin 22,
    (∑ k, data.inverse i k * data.rows k j) = recovery i j := by
  intro i j
  fin_cases j
  · exact RecoverC0.checked i (0 : Fin 16)
  · exact RecoverC0.checked i (1 : Fin 16)
  · exact RecoverC0.checked i (2 : Fin 16)
  · exact RecoverC0.checked i (3 : Fin 16)
  · exact RecoverC0.checked i (4 : Fin 16)
  · exact RecoverC0.checked i (5 : Fin 16)
  · exact RecoverC0.checked i (6 : Fin 16)
  · exact RecoverC0.checked i (7 : Fin 16)
  · exact RecoverC0.checked i (8 : Fin 16)
  · exact RecoverC0.checked i (9 : Fin 16)
  · exact RecoverC0.checked i (10 : Fin 16)
  · exact RecoverC0.checked i (11 : Fin 16)
  · exact RecoverC0.checked i (12 : Fin 16)
  · exact RecoverC0.checked i (13 : Fin 16)
  · exact RecoverC0.checked i (14 : Fin 16)
  · exact RecoverC0.checked i (15 : Fin 16)
  · exact RecoverC16.checked i (0 : Fin 6)
  · exact RecoverC16.checked i (1 : Fin 6)
  · exact RecoverC16.checked i (2 : Fin 6)
  · exact RecoverC16.checked i (3 : Fin 6)
  · exact RecoverC16.checked i (4 : Fin 6)
  · exact RecoverC16.checked i (5 : Fin 6)
theorem diagonal_check : ∀ j : Fin 21, (∑ t, data.rows j t * data.dual t j) = data.q j := by
  intro j
  fin_cases j
  · exact (TriC0.checked (0 : Fin 21) (0 : Fin 16)).trans (TriC0.target_diagonal (0 : Fin 16))
  · exact (TriC0.checked (1 : Fin 21) (1 : Fin 16)).trans (TriC0.target_diagonal (1 : Fin 16))
  · exact (TriC0.checked (2 : Fin 21) (2 : Fin 16)).trans (TriC0.target_diagonal (2 : Fin 16))
  · exact (TriC0.checked (3 : Fin 21) (3 : Fin 16)).trans (TriC0.target_diagonal (3 : Fin 16))
  · exact (TriC0.checked (4 : Fin 21) (4 : Fin 16)).trans (TriC0.target_diagonal (4 : Fin 16))
  · exact (TriC0.checked (5 : Fin 21) (5 : Fin 16)).trans (TriC0.target_diagonal (5 : Fin 16))
  · exact (TriC0.checked (6 : Fin 21) (6 : Fin 16)).trans (TriC0.target_diagonal (6 : Fin 16))
  · exact (TriC0.checked (7 : Fin 21) (7 : Fin 16)).trans (TriC0.target_diagonal (7 : Fin 16))
  · exact (TriC0.checked (8 : Fin 21) (8 : Fin 16)).trans (TriC0.target_diagonal (8 : Fin 16))
  · exact (TriC0.checked (9 : Fin 21) (9 : Fin 16)).trans (TriC0.target_diagonal (9 : Fin 16))
  · exact (TriC0.checked (10 : Fin 21) (10 : Fin 16)).trans (TriC0.target_diagonal (10 : Fin 16))
  · exact (TriC0.checked (11 : Fin 21) (11 : Fin 16)).trans (TriC0.target_diagonal (11 : Fin 16))
  · exact (TriC0.checked (12 : Fin 21) (12 : Fin 16)).trans (TriC0.target_diagonal (12 : Fin 16))
  · exact (TriC0.checked (13 : Fin 21) (13 : Fin 16)).trans (TriC0.target_diagonal (13 : Fin 16))
  · exact (TriC0.checked (14 : Fin 21) (14 : Fin 16)).trans (TriC0.target_diagonal (14 : Fin 16))
  · exact (TriC0.checked (15 : Fin 21) (15 : Fin 16)).trans (TriC0.target_diagonal (15 : Fin 16))
  · exact (TriC16.checked (16 : Fin 21) (0 : Fin 5)).trans (TriC16.target_diagonal (0 : Fin 5))
  · exact (TriC16.checked (17 : Fin 21) (1 : Fin 5)).trans (TriC16.target_diagonal (1 : Fin 5))
  · exact (TriC16.checked (18 : Fin 21) (2 : Fin 5)).trans (TriC16.target_diagonal (2 : Fin 5))
  · exact (TriC16.checked (19 : Fin 21) (3 : Fin 5)).trans (TriC16.target_diagonal (3 : Fin 5))
  · exact (TriC16.checked (20 : Fin 21) (4 : Fin 5)).trans (TriC16.target_diagonal (4 : Fin 5))
theorem upper_check : ∀ i j : Fin 21, i < j → (∑ t, data.rows i t * data.dual t j) = 0 := by
  intro i j hij
  fin_cases j
  · exact (TriC0.checked i (0 : Fin 16)).trans (TriC0.target_upper i (0 : Fin 16) hij)
  · exact (TriC0.checked i (1 : Fin 16)).trans (TriC0.target_upper i (1 : Fin 16) hij)
  · exact (TriC0.checked i (2 : Fin 16)).trans (TriC0.target_upper i (2 : Fin 16) hij)
  · exact (TriC0.checked i (3 : Fin 16)).trans (TriC0.target_upper i (3 : Fin 16) hij)
  · exact (TriC0.checked i (4 : Fin 16)).trans (TriC0.target_upper i (4 : Fin 16) hij)
  · exact (TriC0.checked i (5 : Fin 16)).trans (TriC0.target_upper i (5 : Fin 16) hij)
  · exact (TriC0.checked i (6 : Fin 16)).trans (TriC0.target_upper i (6 : Fin 16) hij)
  · exact (TriC0.checked i (7 : Fin 16)).trans (TriC0.target_upper i (7 : Fin 16) hij)
  · exact (TriC0.checked i (8 : Fin 16)).trans (TriC0.target_upper i (8 : Fin 16) hij)
  · exact (TriC0.checked i (9 : Fin 16)).trans (TriC0.target_upper i (9 : Fin 16) hij)
  · exact (TriC0.checked i (10 : Fin 16)).trans (TriC0.target_upper i (10 : Fin 16) hij)
  · exact (TriC0.checked i (11 : Fin 16)).trans (TriC0.target_upper i (11 : Fin 16) hij)
  · exact (TriC0.checked i (12 : Fin 16)).trans (TriC0.target_upper i (12 : Fin 16) hij)
  · exact (TriC0.checked i (13 : Fin 16)).trans (TriC0.target_upper i (13 : Fin 16) hij)
  · exact (TriC0.checked i (14 : Fin 16)).trans (TriC0.target_upper i (14 : Fin 16) hij)
  · exact (TriC0.checked i (15 : Fin 16)).trans (TriC0.target_upper i (15 : Fin 16) hij)
  · exact (TriC16.checked i (0 : Fin 5)).trans (TriC16.target_upper i (0 : Fin 5) hij)
  · exact (TriC16.checked i (1 : Fin 5)).trans (TriC16.target_upper i (1 : Fin 5) hij)
  · exact (TriC16.checked i (2 : Fin 5)).trans (TriC16.target_upper i (2 : Fin 5) hij)
  · exact (TriC16.checked i (3 : Fin 5)).trans (TriC16.target_upper i (3 : Fin 5) hij)
  · exact (TriC16.checked i (4 : Fin 5)).trans (TriC16.target_upper i (4 : Fin 5) hij)
theorem margin_check : ∀ i : Fin 21, ((((21+1)*data.H^2 : ℕ) : ℤ)*(∑ t, data.dual t i^2)) < (data.q i)^2 := by
  intro i
  fin_cases i
  · exact margin_block_0 (0 : Fin 8)
  · exact margin_block_0 (1 : Fin 8)
  · exact margin_block_0 (2 : Fin 8)
  · exact margin_block_0 (3 : Fin 8)
  · exact margin_block_0 (4 : Fin 8)
  · exact margin_block_0 (5 : Fin 8)
  · exact margin_block_0 (6 : Fin 8)
  · exact margin_block_0 (7 : Fin 8)
  · exact margin_block_8 (0 : Fin 8)
  · exact margin_block_8 (1 : Fin 8)
  · exact margin_block_8 (2 : Fin 8)
  · exact margin_block_8 (3 : Fin 8)
  · exact margin_block_8 (4 : Fin 8)
  · exact margin_block_8 (5 : Fin 8)
  · exact margin_block_8 (6 : Fin 8)
  · exact margin_block_8 (7 : Fin 8)
  · exact margin_block_16 (0 : Fin 5)
  · exact margin_block_16 (1 : Fin 5)
  · exact margin_block_16 (2 : Fin 5)
  · exact margin_block_16 (3 : Fin 5)
  · exact margin_block_16 (4 : Fin 5)
theorem error_check : ∀ i : Fin 21, (data.coeffs i-1)*data.lo_den^i.val ≤ (data.N : ℤ)*data.lo_num^i.val ∧
    (data.N : ℤ)*data.hi_num^i.val ≤ (data.coeffs i+1)*data.hi_den^i.val := by
  intro i
  fin_cases i
  · exact error_block_0 (0 : Fin 8)
  · exact error_block_0 (1 : Fin 8)
  · exact error_block_0 (2 : Fin 8)
  · exact error_block_0 (3 : Fin 8)
  · exact error_block_0 (4 : Fin 8)
  · exact error_block_0 (5 : Fin 8)
  · exact error_block_0 (6 : Fin 8)
  · exact error_block_0 (7 : Fin 8)
  · exact error_block_8 (0 : Fin 8)
  · exact error_block_8 (1 : Fin 8)
  · exact error_block_8 (2 : Fin 8)
  · exact error_block_8 (3 : Fin 8)
  · exact error_block_8 (4 : Fin 8)
  · exact error_block_8 (5 : Fin 8)
  · exact error_block_8 (6 : Fin 8)
  · exact error_block_8 (7 : Fin 8)
  · exact error_block_16 (0 : Fin 5)
  · exact error_block_16 (1 : Fin 5)
  · exact error_block_16 (2 : Fin 5)
  · exact error_block_16 (3 : Fin 5)
  · exact error_block_16 (4 : Fin 5)
theorem valid : data.Valid := by
  rcases scalar_checks with ⟨h1,h2,h3,h4,h5⟩
  refine ⟨h1,h2,h3,h4,h5,?_,?_,diagonal_check,upper_check,margin_check,error_check⟩
  · intro i j
    simpa [recovery, Fin.ext_iff, Nat.ne_of_lt j.isLt] using recovery_check i j.castSucc
  · intro i
    simpa [recovery] using recovery_check i (Fin.last 21)

theorem excludes (x : ℝ) (hx : data.lower ≤ x ∧ x ≤ data.upper)
    (P : Polynomial ℤ) (hP : P ≠ 0) (hd : P.natDegree ≤ 20)
    (hh : (∑ i : Fin 21, (P.coeff i.val : ℝ)^2) ≤ (89558406247766094623993 : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) x ≠ 0 :=
  data.polynomial_excludes valid x hx P hP (Nat.lt_succ_of_le hd) hh
#print axioms valid
#print axioms excludes
end Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked
