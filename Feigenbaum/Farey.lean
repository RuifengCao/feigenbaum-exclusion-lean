import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

/-!
# Kernel-checked Farey denominator exclusion

A rational strictly between two fractions with determinant one has denominator
at least the sum of their denominators. No coprimality assumption on the middle
fraction is necessary. The final theorem takes the real interval enclosure as
an explicit hypothesis; it does not identify or enclose a Feigenbaum constant.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Feigenbaum

/-- The integer arithmetic underlying the Farey-neighbour argument. -/
theorem farey_denominator_lower_bound
    (a b c d p q : Int) (hb : 0 < b) (hd : 0 < d)
    (hdet : c * b - a * d = 1)
    (hl : a * q < b * p) (hu : d * p < c * q) :
    b + d ≤ q := by
  have hl' : 1 ≤ b * p - a * q := by omega
  have hu' : 1 ≤ c * q - d * p := by omega
  have hidentity : d * (b * p - a * q) + b * (c * q - d * p) = q := by
    calc
      d * (b * p - a * q) + b * (c * q - d * p) =
          (c * b - a * d) * q := by ring1
      _ = q := by rw [hdet]; ring1
  have hld := mul_le_mul_of_nonneg_left hl' (le_of_lt hd)
  have hub := mul_le_mul_of_nonneg_left hu' (le_of_lt hb)
  nlinarith

/-- Any real between Farey neighbours excludes all smaller denominators. -/
theorem farey_excludes_rational
    (a b c d : Int) (Q : Nat) (hb : 0 < b) (hd : 0 < d)
    (hdet : c * b - a * d = 1) (hQ : (Q : Int) < b + d)
    (x : ℝ) (hl : (a : ℝ) / (b : ℝ) < x)
    (hu : x < (c : ℝ) / (d : ℝ))
    (p : Int) (q : Nat) (hq : 0 < q) (hqQ : q ≤ Q) :
    x ≠ (p : ℝ) / (q : ℝ) := by
  intro heq
  rw [heq] at hl hu
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hlR := (div_lt_div_iff₀ hbR hqR).mp hl
  have huR := (div_lt_div_iff₀ hqR hdR).mp hu
  have hlI : a * (q : Int) < b * p := by
    have h : (a : ℝ) * (q : ℝ) < (b : ℝ) * (p : ℝ) := by nlinarith
    exact_mod_cast h
  have huI : d * p < c * (q : Int) := by
    have h : (d : ℝ) * (p : ℝ) < (c : ℝ) * (q : ℝ) := by nlinarith
    exact_mod_cast h
  have hbound := farey_denominator_lower_bound a b c d p (q : Int) hb hd hdet hlI huI
  have hqQI : (q : Int) ≤ (Q : Int) := by exact_mod_cast hqQ
  omega

/-- All inputs to a finite certificate are exact integers. -/
structure FareyCertificate where
  a : Int
  b : Int
  c : Int
  d : Int
  lowerNum : Int
  lowerDen : Int
  upperNum : Int
  upperDen : Int
  bound : Nat
  deriving DecidableEq

namespace FareyCertificate

/-- Closed rational interval passed to the semantic exclusion theorem. -/
noncomputable def lower (s : FareyCertificate) : ℝ := (s.lowerNum : ℝ) / (s.lowerDen : ℝ)
noncomputable def upper (s : FareyCertificate) : ℝ := (s.upperNum : ℝ) / (s.upperDen : ℝ)

/-- An entirely decidable integer certificate; no real-number computations. -/
def Valid (s : FareyCertificate) : Prop :=
  0 < s.b ∧ 0 < s.d ∧ 0 < s.lowerDen ∧ 0 < s.upperDen ∧
  s.c * s.b - s.a * s.d = 1 ∧
  s.a * s.lowerDen < s.lowerNum * s.b ∧
  s.upperNum * s.d < s.c * s.upperDen ∧
  s.lowerNum * s.upperDen ≤ s.upperNum * s.lowerDen ∧
  (s.bound : Int) < s.b + s.d

instance (s : FareyCertificate) : Decidable s.Valid := by
  unfold Valid
  infer_instance

/-- Exact validation implies exclusion for every real in the closed interval. -/
theorem excludes (s : FareyCertificate) (hs : s.Valid)
    (x : ℝ) (hlo : s.lower ≤ x) (hhi : x ≤ s.upper)
    (p : Int) (q : Nat) (hq : 0 < q) (hbound : q ≤ s.bound) :
    x ≠ (p : ℝ) / (q : ℝ) := by
  rcases hs with ⟨hb, hd, hld, hud, hdet, hl, hu, _hordered, hQ⟩
  have hbR : 0 < (s.b : ℝ) := by exact_mod_cast hb
  have hdR : 0 < (s.d : ℝ) := by exact_mod_cast hd
  have hldR : 0 < (s.lowerDen : ℝ) := by exact_mod_cast hld
  have hudR : 0 < (s.upperDen : ℝ) := by exact_mod_cast hud
  have hlR : (s.a : ℝ) * (s.lowerDen : ℝ) <
      (s.lowerNum : ℝ) * (s.b : ℝ) := by exact_mod_cast hl
  have huR : (s.upperNum : ℝ) * (s.d : ℝ) <
      (s.c : ℝ) * (s.upperDen : ℝ) := by exact_mod_cast hu
  have hlo' : (s.a : ℝ) / (s.b : ℝ) < s.lower :=
    (div_lt_div_iff₀ hbR hldR).mpr hlR
  have hhi' : s.upper < (s.c : ℝ) / (s.d : ℝ) :=
    (div_lt_div_iff₀ hudR hdR).mpr huR
  exact farey_excludes_rational s.a s.b s.c s.d s.bound hb hd hdet hQ x
    (lt_of_lt_of_le hlo' hlo) (lt_of_le_of_lt hhi hhi') p q hq hbound

end FareyCertificate

#print axioms farey_denominator_lower_bound
#print axioms farey_excludes_rational
#print axioms FareyCertificate.excludes

end Feigenbaum
