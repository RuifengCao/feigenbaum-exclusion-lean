import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Inverse0Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Inverse4Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Inverse8Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Inverse12Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Inverse16Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Inverse20Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Inverse24Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Inverse28Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Inverse32Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Inverse36Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Inverse40Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Inverse44Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Inverse48Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Dual0Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Dual4Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Dual8Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Dual12Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Dual16Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Dual20Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Dual24Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Dual28Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Dual32Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Dual36Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Dual40Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Dual44Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Dual48Cached
import Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.Auxiliary

namespace Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem inverse_check_cached : ∀ i j : Fin 51, (∑ k, data.inverse i k * data.rows k j.castSucc) = if i = j then 1 else 0 := by
  intro i
  fin_cases i
  · exact inverse_block_0_cached (0 : Fin 4)
  · exact inverse_block_0_cached (1 : Fin 4)
  · exact inverse_block_0_cached (2 : Fin 4)
  · exact inverse_block_0_cached (3 : Fin 4)
  · exact inverse_block_4_cached (0 : Fin 4)
  · exact inverse_block_4_cached (1 : Fin 4)
  · exact inverse_block_4_cached (2 : Fin 4)
  · exact inverse_block_4_cached (3 : Fin 4)
  · exact inverse_block_8_cached (0 : Fin 4)
  · exact inverse_block_8_cached (1 : Fin 4)
  · exact inverse_block_8_cached (2 : Fin 4)
  · exact inverse_block_8_cached (3 : Fin 4)
  · exact inverse_block_12_cached (0 : Fin 4)
  · exact inverse_block_12_cached (1 : Fin 4)
  · exact inverse_block_12_cached (2 : Fin 4)
  · exact inverse_block_12_cached (3 : Fin 4)
  · exact inverse_block_16_cached (0 : Fin 4)
  · exact inverse_block_16_cached (1 : Fin 4)
  · exact inverse_block_16_cached (2 : Fin 4)
  · exact inverse_block_16_cached (3 : Fin 4)
  · exact inverse_block_20_cached (0 : Fin 4)
  · exact inverse_block_20_cached (1 : Fin 4)
  · exact inverse_block_20_cached (2 : Fin 4)
  · exact inverse_block_20_cached (3 : Fin 4)
  · exact inverse_block_24_cached (0 : Fin 4)
  · exact inverse_block_24_cached (1 : Fin 4)
  · exact inverse_block_24_cached (2 : Fin 4)
  · exact inverse_block_24_cached (3 : Fin 4)
  · exact inverse_block_28_cached (0 : Fin 4)
  · exact inverse_block_28_cached (1 : Fin 4)
  · exact inverse_block_28_cached (2 : Fin 4)
  · exact inverse_block_28_cached (3 : Fin 4)
  · exact inverse_block_32_cached (0 : Fin 4)
  · exact inverse_block_32_cached (1 : Fin 4)
  · exact inverse_block_32_cached (2 : Fin 4)
  · exact inverse_block_32_cached (3 : Fin 4)
  · exact inverse_block_36_cached (0 : Fin 4)
  · exact inverse_block_36_cached (1 : Fin 4)
  · exact inverse_block_36_cached (2 : Fin 4)
  · exact inverse_block_36_cached (3 : Fin 4)
  · exact inverse_block_40_cached (0 : Fin 4)
  · exact inverse_block_40_cached (1 : Fin 4)
  · exact inverse_block_40_cached (2 : Fin 4)
  · exact inverse_block_40_cached (3 : Fin 4)
  · exact inverse_block_44_cached (0 : Fin 4)
  · exact inverse_block_44_cached (1 : Fin 4)
  · exact inverse_block_44_cached (2 : Fin 4)
  · exact inverse_block_44_cached (3 : Fin 4)
  · exact inverse_block_48_cached (0 : Fin 3)
  · exact inverse_block_48_cached (1 : Fin 3)
  · exact inverse_block_48_cached (2 : Fin 3)

theorem dual_check_cached : ∀ i j : Fin 51, (∑ t, data.rows i t * data.dual t j) = if i = j then data.q else 0 := by
  intro i
  fin_cases i
  · exact dual_block_0_cached (0 : Fin 4)
  · exact dual_block_0_cached (1 : Fin 4)
  · exact dual_block_0_cached (2 : Fin 4)
  · exact dual_block_0_cached (3 : Fin 4)
  · exact dual_block_4_cached (0 : Fin 4)
  · exact dual_block_4_cached (1 : Fin 4)
  · exact dual_block_4_cached (2 : Fin 4)
  · exact dual_block_4_cached (3 : Fin 4)
  · exact dual_block_8_cached (0 : Fin 4)
  · exact dual_block_8_cached (1 : Fin 4)
  · exact dual_block_8_cached (2 : Fin 4)
  · exact dual_block_8_cached (3 : Fin 4)
  · exact dual_block_12_cached (0 : Fin 4)
  · exact dual_block_12_cached (1 : Fin 4)
  · exact dual_block_12_cached (2 : Fin 4)
  · exact dual_block_12_cached (3 : Fin 4)
  · exact dual_block_16_cached (0 : Fin 4)
  · exact dual_block_16_cached (1 : Fin 4)
  · exact dual_block_16_cached (2 : Fin 4)
  · exact dual_block_16_cached (3 : Fin 4)
  · exact dual_block_20_cached (0 : Fin 4)
  · exact dual_block_20_cached (1 : Fin 4)
  · exact dual_block_20_cached (2 : Fin 4)
  · exact dual_block_20_cached (3 : Fin 4)
  · exact dual_block_24_cached (0 : Fin 4)
  · exact dual_block_24_cached (1 : Fin 4)
  · exact dual_block_24_cached (2 : Fin 4)
  · exact dual_block_24_cached (3 : Fin 4)
  · exact dual_block_28_cached (0 : Fin 4)
  · exact dual_block_28_cached (1 : Fin 4)
  · exact dual_block_28_cached (2 : Fin 4)
  · exact dual_block_28_cached (3 : Fin 4)
  · exact dual_block_32_cached (0 : Fin 4)
  · exact dual_block_32_cached (1 : Fin 4)
  · exact dual_block_32_cached (2 : Fin 4)
  · exact dual_block_32_cached (3 : Fin 4)
  · exact dual_block_36_cached (0 : Fin 4)
  · exact dual_block_36_cached (1 : Fin 4)
  · exact dual_block_36_cached (2 : Fin 4)
  · exact dual_block_36_cached (3 : Fin 4)
  · exact dual_block_40_cached (0 : Fin 4)
  · exact dual_block_40_cached (1 : Fin 4)
  · exact dual_block_40_cached (2 : Fin 4)
  · exact dual_block_40_cached (3 : Fin 4)
  · exact dual_block_44_cached (0 : Fin 4)
  · exact dual_block_44_cached (1 : Fin 4)
  · exact dual_block_44_cached (2 : Fin 4)
  · exact dual_block_44_cached (3 : Fin 4)
  · exact dual_block_48_cached (0 : Fin 3)
  · exact dual_block_48_cached (1 : Fin 3)
  · exact dual_block_48_cached (2 : Fin 3)

theorem valid_cached : data.Valid := by
  rcases scalar_checks with ⟨h1,h2,h3,h4,h5,h6⟩
  exact ⟨h1,h2,h3,h4,h5,h6,inverse_check_cached,last_check,dual_check_cached,norm_check,margin_check,error_check⟩
open scoped BigOperators
theorem excludes_cached (x : ℝ) (hx : data.lower ≤ x ∧ x ≤ data.upper)
    (P : Polynomial ℤ) (hP : P ≠ 0) (hd : P.natDegree ≤ 50)
    (hh : (∑ i : Fin 51, (P.coeff i.val : ℝ)^2) ≤ (44163605 : ℝ)^2) :
    P.eval₂ (Int.castRingHom ℝ) x ≠ 0 :=
  data.polynomial_excludes valid_cached x hx P hP (Nat.lt_succ_of_le hd) hh
#print axioms valid_cached
#print axioms excludes_cached
end Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks
