import Feigenbaum.MatrixSoundness
import Feigenbaum.Certificates.DeltaPpublishedD5
import Feigenbaum.Certificates.AlphaPositivePpublishedD5
import Feigenbaum.Certificates.EPlusPiP50D5
import Feigenbaum.Certificates.ETimesPiP50D5

namespace Feigenbaum
open scoped BigOperators

theorem delta_degree5_exclusion
    (x : ℝ)
    (hx : (Certificates.DeltaPpublishedD5.data.lo : ℝ) ≤ x ∧
      x ≤ (Certificates.DeltaPpublishedD5.data.hi : ℝ))
    (a : Fin 6 → ℤ) (ha : ∃ i, a i ≠ 0)
    (hheight : (∑ i, (a i : ℝ)^2) ≤
      (25858847761007015984427471173725455557793203844968173310430591166129337771786246520 : ℝ)^2) :
    (∑ i : Fin 6, (a i : ℝ)*x^i.val) ≠ 0 :=
  Certificates.DeltaPpublishedD5.data.excludes Certificates.DeltaPpublishedD5.valid x hx a ha hheight

theorem alpha_degree5_exclusion
    (x : ℝ)
    (hx : (Certificates.AlphaPositivePpublishedD5.data.lo : ℝ) ≤ x ∧
      x ≤ (Certificates.AlphaPositivePpublishedD5.data.hi : ℝ))
    (a : Fin 6 → ℤ) (ha : ∃ i, a i ≠ 0)
    (hheight : (∑ i, (a i : ℝ)^2) ≤
      (74617074059571688946667835194407270422730275315225693429821007367228339744512198359 : ℝ)^2) :
    (∑ i : Fin 6, (a i : ℝ)*x^i.val) ≠ 0 :=
  Certificates.AlphaPositivePpublishedD5.data.excludes Certificates.AlphaPositivePpublishedD5.valid x hx a ha hheight

theorem e_plus_pi_degree5_conditional
    (x : ℝ)
    (hx : (Certificates.EPlusPiP50D5.data.lo : ℝ) ≤ x ∧
      x ≤ (Certificates.EPlusPiP50D5.data.hi : ℝ))
    (a : Fin 6 → ℤ) (ha : ∃ i, a i ≠ 0)
    (hheight : (∑ i, (a i : ℝ)^2) ≤ (113462122 : ℝ)^2) :
    (∑ i : Fin 6, (a i : ℝ)*x^i.val) ≠ 0 :=
  Certificates.EPlusPiP50D5.data.excludes Certificates.EPlusPiP50D5.valid x hx a ha hheight

theorem e_times_pi_degree5_conditional
    (x : ℝ)
    (hx : (Certificates.ETimesPiP50D5.data.lo : ℝ) ≤ x ∧
      x ≤ (Certificates.ETimesPiP50D5.data.hi : ℝ))
    (a : Fin 6 → ℤ) (ha : ∃ i, a i ≠ 0)
    (hheight : (∑ i, (a i : ℝ)^2) ≤ (92907995 : ℝ)^2) :
    (∑ i : Fin 6, (a i : ℝ)*x^i.val) ≠ 0 :=
  Certificates.ETimesPiP50D5.data.excludes Certificates.ETimesPiP50D5.valid x hx a ha hheight

#print axioms delta_degree5_exclusion
#print axioms alpha_degree5_exclusion
#print axioms e_plus_pi_degree5_conditional
#print axioms e_times_pi_degree5_conditional
end Feigenbaum
