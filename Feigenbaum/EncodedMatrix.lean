import Feigenbaum.FastIntMatrix
import Feigenbaum.IntegerRadix

namespace Feigenbaum.EncodedMatrix
open scoped BigOperators

def encode {n : ℕ} (base : ℤ) (a : Fin n → ℤ) : ℤ :=
  ∑ i, a i*base^i.val

theorem entry_bound {m n p : ℕ}
    (a : Fin m → Fin n → ℤ) (b : Fin n → Fin p → ℤ)
    (r : Fin m → Fin p → ℤ) (A B R : ℤ)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ i k, |a i k| ≤ A) (hB : ∀ k j, |b k j| ≤ B)
    (hR : ∀ i j, |r i j| ≤ R) (i : Fin m) (j : Fin p) :
    |(∑ k, a i k*b k j)-r i j| ≤ (n : ℤ)*A*B+R := by
  have hp : ∀ k, |a i k*b k j| ≤ A*B := by
    intro k
    rw [abs_mul]
    exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) hA0
  have hs : |∑ k, a i k*b k j| ≤ (n : ℤ)*A*B := by
    calc
      _ ≤ ∑ k, |a i k*b k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, A*B := Finset.sum_le_sum fun k _ => hp k
      _ = _ := by simp [mul_assoc]
  exact (abs_sub _ _).trans (add_le_add hs (hR i j))

theorem mul_sound {m n p : ℕ}
    (a : Fin m → Fin n → ℤ) (b : Fin n → Fin p → ℤ)
    (r : Fin m → Fin p → ℤ) (base A B R : ℤ)
    (hb : 1 < base) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ i k, |a i k| ≤ A) (hB : ∀ k j, |b k j| ≤ B)
    (hR : ∀ i j, |r i j| ≤ R)
    (hsize : (n : ℤ)*A*B+R < base)
    (hcheck : ∀ i, (∑ k, a i k*encode base (b k)) = encode base (r i)) :
    ∀ i j, (∑ k, a i k*b k j) = r i j := by
  intro i
  let e : Fin p → ℤ := fun j => (∑ k, a i k*b k j)-r i j
  have he : ∀ j, |e j| < base := fun j =>
    (entry_bound a b r A B R hA0 hB0 hA hB hR i j).trans_lt hsize
  have hz : (∑ j, e j*base^j.val) = 0 := by
    dsimp [e]
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h := hcheck i
    simp only [encode, Finset.mul_sum, mul_assoc] at h
    simpa only [mul_assoc] using sub_eq_zero.mpr h
  have hz' := IntegerRadix.zero_unique base e hb he hz
  intro j
  exact sub_eq_zero.mp (hz' j)

theorem mul_sound_cached {m n p : ℕ}
    (a : Fin m → Fin n → ℤ) (b : Fin n → Fin p → ℤ)
    (r : Fin m → Fin p → ℤ) (base A B R : ℤ)
    (v : Fin n → ℤ) (w : Fin m → ℤ)
    (hb : 1 < base) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ i k, |a i k| ≤ A) (hB : ∀ k j, |b k j| ≤ B)
    (hR : ∀ i j, |r i j| ≤ R)
    (hsize : (n : ℤ)*A*B+R < base)
    (hv : ∀ k, v k = encode base (b k))
    (hw : ∀ i, w i = encode base (r i))
    (hcheck : ∀ i, (∑ k, a i k*v k) = w i) :
    ∀ i j, (∑ k, a i k*b k j) = r i j := by
  apply mul_sound a b r base A B R hb hA0 hB0 hA hB hR hsize
  intro i
  simpa only [hv, hw] using hcheck i

#print axioms mul_sound_cached
#print axioms mul_sound
end Feigenbaum.EncodedMatrix
