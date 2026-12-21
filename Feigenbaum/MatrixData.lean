import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace Feigenbaum

/-- Exact input data for a row-lattice certificate. Search is external. -/
structure MatrixData (n : ℕ) where
  lo : ℚ
  hi : ℚ
  N : ℕ
  H : ℕ
  T : ℕ
  coeffs : Fin n → ℤ
  rows : Fin n → Fin (n + 1) → ℤ
  inverse : Fin n → Fin n → ℤ
  lower : Fin n → Fin n → ℚ
  diag : Fin n → ℚ

/-- All obligations here are finite rational/integer checks. The semantic
    theorem connecting them to real polynomial exclusion is separate. -/
def MatrixData.Valid {n : ℕ} (c : MatrixData n) : Prop :=
  0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ 0 < c.N ∧
  (∀ i j : Fin n,
    (∑ k : Fin n, c.inverse i k * c.rows k j.castSucc) = if i = j then 1 else 0) ∧
  (∀ i : Fin n,
    (∑ k : Fin n, c.inverse i k * c.rows k (Fin.last n)) = c.coeffs i) ∧
  (∀ i : Fin n, c.lower i i = 1) ∧
  (∀ i j : Fin n, i < j → c.lower i j = 0) ∧
  (∀ i j : Fin n,
    (∑ k : Fin (n+1), (c.rows i k : ℚ) * (c.rows j k : ℚ)) =
      ∑ k : Fin n, c.lower i k * c.diag k * c.lower j k) ∧
  (∀ i : Fin n, (c.T : ℚ) ≤ c.diag i) ∧
  (n+1)*c.H^2 < c.T ∧
  (∀ i : Fin n, (c.coeffs i : ℚ)-1 ≤ (c.N : ℚ)*c.lo^i.val ∧
    (c.N : ℚ)*c.hi^i.val ≤ (c.coeffs i : ℚ)+1)

instance {n : ℕ} (c : MatrixData n) : Decidable c.Valid := by
  unfold MatrixData.Valid
  infer_instance

end Feigenbaum
