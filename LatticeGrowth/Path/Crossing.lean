module

public import LatticeGrowth.Path.Finite

/-! # Row and column crossings of up-right paths -/

public section

namespace LatticeGrowth.UpRightPath

/-- Last column visited on a specified row in `eq:row-column-crossing`.
A row above the endpoint has value zero. -/
@[expose] def lastRow : {m n : ℕ} → UpRightPath m n → ℕ → ℕ
  | _, _, .origin, _ => 0
  | _, _, .east (m := i) (n := j) π, l => if l = j then i+1 else π.lastRow l
  | _, _, .north (m := i) (n := j) π, l => if l = j+1 then i else π.lastRow l

/-- Last row visited on a specified column in `eq:row-column-crossing`.
A column to the right of the endpoint has value zero. -/
@[expose] def lastColumn : {m n : ℕ} → UpRightPath m n → ℕ → ℕ
  | _, _, .origin, _ => 0
  | _, _, .east (m := i) (n := j) π, k => if k = i+1 then j else π.lastColumn k
  | _, _, .north (m := i) (n := j) π, k => if k = i then j+1 else π.lastColumn k

@[simp] theorem lastRow_top {m n : ℕ} (π : UpRightPath m n) : π.lastRow n = m := by
  cases π <;> simp [lastRow]

@[simp] theorem lastColumn_right {m n : ℕ} (π : UpRightPath m n) : π.lastColumn m = n := by
  cases π <;> simp [lastColumn]

theorem lastRow_le {m n : ℕ} (π : UpRightPath m n) (l : ℕ) : π.lastRow l ≤ m := by
  induction π with
  | origin => simp [lastRow]
  | east π ih => simp only [lastRow]; split <;> omega
  | north π ih => simp only [lastRow]; split <;> omega

theorem lastColumn_le {m n : ℕ} (π : UpRightPath m n) (k : ℕ) : π.lastColumn k ≤ n := by
  induction π with
  | origin => simp [lastColumn]
  | east π ih => simp only [lastColumn]; split <;> omega
  | north π ih => simp only [lastColumn]; split <;> omega

@[simp] theorem lastRow_zero {m n : ℕ} (π : UpRightPath m n) : π.lastRow 0 = π.exit.1 := by
  induction π with
  | origin => rfl
  | @east m n π ih => cases n <;> simp [lastRow, exit, ih]
  | @north m n π ih => cases m with
    | zero => simpa [lastRow, exit] using Nat.eq_zero_of_le_zero (π.lastRow_le 0)
    | succ m => simpa [lastRow, exit] using ih

@[simp] theorem lastColumn_zero {m n : ℕ} (π : UpRightPath m n) : π.lastColumn 0 = π.exit.2 := by
  induction π with
  | origin => rfl
  | @east m n π ih => cases n with
    | zero => simpa [lastColumn, exit] using Nat.eq_zero_of_le_zero (π.lastColumn_le 0)
    | succ n => simpa [lastColumn, exit] using ih
  | @north m n π ih => cases m <;> simp [lastColumn, exit, ih]

/-- At every vertex of the endpoint rectangle except the endpoint itself, the
last visit to row `l` is at or left of column `k` iff the last visit to column
`k` is strictly above row `l` (`lem:beta_equiv`). -/
theorem lastRow_le_iff_lastColumn_gt {m n : ℕ} (π : UpRightPath m n) {k l : ℕ}
    (hk : k ≤ m) (hl : l ≤ n) (hne : (k,l) ≠ (m,n)) :
    π.lastRow l ≤ k ↔ l < π.lastColumn k := by
  induction π with
  | origin => exact False.elim (hne (Prod.ext (by omega) (by omega)))
  | @east m n π ih =>
    by_cases hrow : l = n
    · subst l
      have hcol : k ≠ m+1 := fun h => hne (Prod.ext h rfl)
      simp [lastRow, lastColumn, hcol, show ¬m+1 ≤ k by omega,
        not_lt_of_ge (π.lastColumn_le k)]
    · by_cases hcol : k = m+1
      · subst k
        simp [lastRow, lastColumn, hrow, show π.lastRow l ≤ m+1 by have := π.lastRow_le l; omega,
          show l < n by omega]
      · simp only [lastRow, lastColumn, ite_eq_right hrow, ite_eq_right hcol]
        exact ih (by omega) hl (fun h => hrow (congrArg Prod.snd h))
  | @north m n π ih =>
    by_cases hcol : k = m
    · subst k
      have hrow : l ≠ n+1 := fun h => hne (Prod.ext rfl h)
      simp [lastRow, lastColumn, hrow, π.lastRow_le l, show l < n+1 by omega]
    · by_cases hrow : l = n+1
      · subst l
        simp [lastRow, lastColumn, hcol, show ¬m ≤ k by omega,
          show ¬n+1 < π.lastColumn k by have := π.lastColumn_le k; omega]
      · simp only [lastRow, lastColumn, ite_eq_right hrow, ite_eq_right hcol]
        exact ih hk (by omega) (fun h => hcol (congrArg Prod.fst h))

end LatticeGrowth.UpRightPath
