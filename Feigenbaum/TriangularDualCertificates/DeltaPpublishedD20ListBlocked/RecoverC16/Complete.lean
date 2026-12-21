import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked.RecoverC16.Rows0
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked.RecoverC16.Rows8
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked.RecoverC16.Rows16
-- GENERATED CANDIDATE: NOT LEAN CERTIFIED UNTIL A SUCCESSFUL TRUST-ZERO AUDIT.
namespace Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
namespace RecoverC16
theorem dot_check : ∀ i : Fin 21, FastIntMatrix.dot (inverse.row i) vList = w i := by
  intro i
  fin_cases i
  · exact dot_block_0 (0 : Fin 8)
  · exact dot_block_0 (1 : Fin 8)
  · exact dot_block_0 (2 : Fin 8)
  · exact dot_block_0 (3 : Fin 8)
  · exact dot_block_0 (4 : Fin 8)
  · exact dot_block_0 (5 : Fin 8)
  · exact dot_block_0 (6 : Fin 8)
  · exact dot_block_0 (7 : Fin 8)
  · exact dot_block_8 (0 : Fin 8)
  · exact dot_block_8 (1 : Fin 8)
  · exact dot_block_8 (2 : Fin 8)
  · exact dot_block_8 (3 : Fin 8)
  · exact dot_block_8 (4 : Fin 8)
  · exact dot_block_8 (5 : Fin 8)
  · exact dot_block_8 (6 : Fin 8)
  · exact dot_block_8 (7 : Fin 8)
  · exact dot_block_16 (0 : Fin 5)
  · exact dot_block_16 (1 : Fin 5)
  · exact dot_block_16 (2 : Fin 5)
  · exact dot_block_16 (3 : Fin 5)
  · exact dot_block_16 (4 : Fin 5)
theorem sum_check : ∀ i : Fin 21, (∑ k, inverse.toFin i k * v k) = w i := by
  have hvlist : List.ofFn v = vList := ListBackedMatrix.ofFn_asFin _ _
  intro i
  rw [← FastIntMatrix.dot_ofFn, inverse.ofFn_row, hvlist]
  exact dot_check i

theorem checked : ∀ i : Fin 21, ∀ j : Fin 6,
    (∑ k, inverse.toFin i k * basis.toFin k (columnIndex j)) = recovery i (columnIndex j) := by
  have h := HornerMatrix.mul_sound_cached inverse.toFin right.toFin target.toFin
    radix inverseBound boundB boundR v w
    radix_gt_one inverse_bound_nonneg boundB_nonneg
    inverse_bound right_bound target_bound radix_size v_matches w_matches sum_check
  intro i j
  simpa only [right_matches, target_matches] using h i j
#print axioms checked
end RecoverC16
end Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked
