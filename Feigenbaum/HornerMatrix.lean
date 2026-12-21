import Feigenbaum.EncodedMatrix

namespace Feigenbaum.HornerMatrix

open scoped BigOperators

/-- Evaluate a least-significant-digit-first integer list by Horner's rule. -/
def horner (base : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a + base * horner base as

theorem horner_ofFn {n : ℕ} (base : ℤ) (a : Fin n → ℤ) :
    horner base (List.ofFn a) = EncodedMatrix.encode base a := by
  induction n with
  | zero => simp [horner, EncodedMatrix.encode]
  | succ n ih =>
    rw [List.ofFn_succ, horner, ih]
    unfold EncodedMatrix.encode
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Deterministic matrix-product checking with cached Horner row encodings.
All cache identities remain explicit proof obligations. -/
theorem mul_sound_cached {m n p : ℕ}
    (a : Fin m → Fin n → ℤ) (b : Fin n → Fin p → ℤ)
    (r : Fin m → Fin p → ℤ) (base A B R : ℤ)
    (v : Fin n → ℤ) (w : Fin m → ℤ)
    (hb : 1 < base) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ i k, |a i k| ≤ A) (hB : ∀ k j, |b k j| ≤ B)
    (hR : ∀ i j, |r i j| ≤ R)
    (hsize : (n : ℤ)*A*B+R < base)
    (hv : ∀ k, v k = horner base (List.ofFn (b k)))
    (hw : ∀ i, w i = horner base (List.ofFn (r i)))
    (hcheck : ∀ i, (∑ k, a i k*v k) = w i) :
    ∀ i j, (∑ k, a i k*b k j) = r i j := by
  exact EncodedMatrix.mul_sound_cached a b r base A B R v w
    hb hA0 hB0 hA hB hR hsize
    (fun k => (hv k).trans (horner_ofFn base (b k)))
    (fun i => (hw i).trans (horner_ofFn base (r i))) hcheck

#print axioms horner_ofFn
#print axioms mul_sound_cached

end Feigenbaum.HornerMatrix
