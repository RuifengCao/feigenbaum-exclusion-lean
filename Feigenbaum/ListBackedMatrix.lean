import Feigenbaum.HornerMatrix

namespace Feigenbaum.ListBackedMatrix

/-- A finite function whose stored representation is a literal list. -/
def asFin {α : Type*} {n : ℕ} (xs : List α) (h : xs.length = n) : Fin n → α :=
  fun i => xs.get ⟨i.val, by omega⟩

/-- Reconstructing a list-backed function never requires numeric checking. -/
theorem ofFn_asFin {α : Type*} {n : ℕ} (xs : List α) (h : xs.length = n) :
    List.ofFn (asFin xs h) = xs := by
  subst n
  simpa only [asFin] using List.ofFn_get xs

structure Matrix (m n : ℕ) where
  rows : List (List ℤ)
  outer_length : rows.length = m
  row_lengths : ∀ i : Fin m, (asFin rows outer_length i).length = n

def Matrix.row {m n} (a : Matrix m n) (i : Fin m) : List ℤ :=
  asFin a.rows a.outer_length i

def Matrix.toFin {m n} (a : Matrix m n) : Fin m → Fin n → ℤ :=
  fun i => asFin (a.row i) (a.row_lengths i)

theorem Matrix.ofFn_row {m n} (a : Matrix m n) (i : Fin m) :
    List.ofFn (a.toFin i) = a.row i :=
  ofFn_asFin (a.row i) (a.row_lengths i)

theorem Matrix.ofFn_rows {m n} (a : Matrix m n) :
    (List.ofFn fun i => List.ofFn (a.toFin i)) = a.rows := by
  simp only [Matrix.ofFn_row]
  exact ofFn_asFin a.rows a.outer_length

theorem Matrix.horner_row {m n} (a : Matrix m n) (base : ℤ) (i : Fin m) :
    HornerMatrix.horner base (List.ofFn (a.toFin i)) =
      HornerMatrix.horner base (a.row i) := by
  rw [a.ofFn_row]

#print axioms ofFn_asFin
#print axioms Matrix.ofFn_rows
#print axioms Matrix.horner_row
end Feigenbaum.ListBackedMatrix
