import Feigenbaum.DualData
import Mathlib.Data.List.OfFn

namespace Feigenbaum.FastIntMatrix
open scoped BigOperators

def dot : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a*b + dot as bs
  | _, _ => 0

def mul (rows columns : List (List ℤ)) : List (List ℤ) :=
  rows.map fun row => columns.map (dot row)

theorem dot_ofFn {n : ℕ} (a b : Fin n → ℤ) :
    dot (List.ofFn a) (List.ofFn b) = ∑ i, a i*b i := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dot, Fin.sum_univ_succ]
    rw [ih]

theorem mul_ofFn {m n p : ℕ} (a : Fin m → Fin n → ℤ)
    (b : Fin n → Fin p → ℤ) :
    mul (List.ofFn fun i => List.ofFn (a i))
      (List.ofFn fun j => List.ofFn fun k => b k j) =
      List.ofFn fun i => List.ofFn fun j => ∑ k, a i k*b k j := by
  simp only [mul, List.map_ofFn, Function.comp_def, dot_ofFn]

theorem mul_sound {m n p : ℕ} (a : Fin m → Fin n → ℤ)
    (b : Fin n → Fin p → ℤ) (r : Fin m → Fin p → ℤ)
    (h : mul (List.ofFn fun i => List.ofFn (a i))
      (List.ofFn fun j => List.ofFn fun k => b k j) =
        List.ofFn fun i => List.ofFn (r i)) :
    ∀ i j, (∑ k, a i k*b k j) = r i j := by
  rw [mul_ofFn] at h
  have h' := List.ofFn_injective h
  intro i j
  have hi := congrFun h' i
  exact congrFun (List.ofFn_injective hi) j

#print axioms mul_sound
end Feigenbaum.FastIntMatrix
