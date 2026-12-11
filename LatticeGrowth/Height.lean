module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel

/-!
# The deterministic height field

Definition `def:field` of the pinned manuscript can be applied after fixing the boundary
increments and the uniform weights. `rule m n` is the chosen scalar update at the cell
with upper-right corner `(m+1, n+1)`. It accepts a real gap. The support and congruence
lemmas below allow a rule specified only on attainable gaps to be extended arbitrarily.
-/

public section

namespace LatticeGrowth

/-- The outgoing pair evaluated at one gap, as in `eq:G12_diff`. -/
def localPair (θ : ℝ → ℝ) (v : ℝ) : ℝ × ℝ := (θ v, θ v - v)

@[simp] theorem localPair_gap (θ : ℝ → ℝ) (v : ℝ) :
    (localPair θ v).1 - (localPair θ v).2 = v := by
  simp [localPair]

/-- `bottom m` and `left n` label the boundary edges starting at `(m,0)` and `(0,n)`.
The bulk case is the scalar recursion `eq:bulk_recursion`. -/
noncomputable def height (bottom left : ℕ → ℝ) (rule : ℕ → ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 0
  | m + 1, 0 => height bottom left rule m 0 + bottom m
  | 0, n + 1 => height bottom left rule 0 n + left n
  | m + 1, n + 1 =>
    let west := height bottom left rule m (n + 1)
    let south := height bottom left rule (m + 1) n
    west + rule m n (south - west)
  termination_by m n => m + n

/-- Horizontal increment on the edge from `(m,n)` to `(m+1,n)`. -/
def horizontal (H : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ := H (m + 1) n - H m n

/-- Vertical increment on the edge from `(m,n)` to `(m,n+1)`. -/
def vertical (H : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ := H m (n + 1) - H m n

/-- Local closure required of an extension of a support-valued update, `eq:update-supports`. -/
def PreservesEdges (rule : ℕ → ℕ → ℝ → ℝ) (A B : Set ℝ) : Prop :=
  ∀ i j x y, x ∈ A → y ∈ B →
    (localPair (rule i j) (x - y)).1 ∈ A ∧ (localPair (rule i j) (x - y)).2 ∈ B

/-- The gap between the input heights equals the difference of the incoming increments. -/
theorem incoming_gap (F : ℕ → ℕ → ℝ) (m n : ℕ) :
    horizontal F m n - vertical F m n = F (m + 1) n - F m (n + 1) := by
  unfold horizontal vertical
  abel

section

variable (bottom left : ℕ → ℝ) (rule : ℕ → ℕ → ℝ → ℝ)

local notation "H" => height bottom left rule

@[simp] theorem height_origin : H 0 0 = 0 := by rw [height]

@[simp] theorem horizontal_bottom (m : ℕ) : horizontal H m 0 = bottom m := by
  rw [horizontal, height]
  abel

@[simp] theorem vertical_left (n : ℕ) : vertical H 0 n = left n := by
  rw [vertical, height]
  abel

/-- Paired edge update `eq:paired-height-update`, in terms of the two incoming edges. -/
theorem paired_update (m n : ℕ) :
    (horizontal H m (n + 1), vertical H (m + 1) n) =
      localPair (rule m n) (horizontal H m n - vertical H m n) := by
  rw [incoming_gap]
  unfold horizontal vertical localPair
  rw [height.eq_4]
  congr 1 <;> abel

/-- Induction showing that every outgoing edge remains in its prescribed support.
The boundary sets may be disconnected. The local assumption is tested only at differences
of an admissible horizontal increment and an admissible vertical increment. -/
theorem outgoing_mem {A B : Set ℝ}
    (hb : ∀ i, bottom i ∈ A) (hl : ∀ j, left j ∈ B)
    (hc : PreservesEdges rule A B)
    (m n : ℕ) : horizontal H m (n + 1) ∈ A ∧ vertical H (m + 1) n ∈ B := by
  have hx : horizontal H m n ∈ A := by
    cases n with
    | zero => simpa using hb m
    | succ j => exact (outgoing_mem hb hl hc m j).1
  have hy : vertical H m n ∈ B := by
    cases m with
    | zero => simpa using hl n
    | succ i => exact (outgoing_mem hb hl hc i n).2
  have h := hc m n _ _ hx hy
  rwa [← paired_update] at h
termination_by m + n

/-- Membership of the incoming increments, including the boundary edges. -/
theorem incoming_mem {A B : Set ℝ}
    (hb : ∀ i, bottom i ∈ A) (hl : ∀ j, left j ∈ B) (hc : PreservesEdges rule A B)
    (m n : ℕ) : horizontal H m n ∈ A ∧ vertical H m n ∈ B := by
  constructor
  · cases n with
    | zero => simpa using hb m
    | succ j => exact (outgoing_mem bottom left rule hb hl hc m j).1
  · cases m with
    | zero => simpa using hl n
    | succ i => exact (outgoing_mem bottom left rule hb hl hc i n).2

/-- The boundary values and the scalar bulk recursion uniquely determine the field. -/
theorem height_unique (F : ℕ → ℕ → ℝ) (h0 : F 0 0 = 0)
    (hb : ∀ m, F (m + 1) 0 = F m 0 + bottom m)
    (hl : ∀ n, F 0 (n + 1) = F 0 n + left n)
    (hcell : ∀ m n, F (m + 1) (n + 1) = F m (n + 1) + rule m n (F (m + 1) n - F m (n + 1))) :
    F = H := by
  funext m n
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [hl, height.eq_3, ih]
  | succ m prev =>
    induction n with
    | zero => rw [hb, height.eq_2, prev]
    | succ n ih => rw [hcell, height.eq_4, ih, prev]

/-- All total extensions of the same rule on attainable gaps induce the same field on
admissible boundary inputs. This is pathwise equality and uses no probabilistic hypotheses. -/
theorem height_eq_of_rule_eq_on {A B : Set ℝ} (other : ℕ → ℕ → ℝ → ℝ)
    (hb : ∀ i, bottom i ∈ A) (hl : ∀ j, left j ∈ B)
    (hc : PreservesEdges rule A B)
    (agree : ∀ i j x y, x ∈ A → y ∈ B → rule i j (x - y) = other i j (x - y)) :
    H = height bottom left other := by
  apply height_unique bottom left other H (height_origin ..)
    (height.eq_2 bottom left rule) (height.eq_3 bottom left rule)
  intro m n
  rw [height.eq_4, ← incoming_gap]
  obtain ⟨hx, hy⟩ := incoming_mem bottom left rule hb hl hc m n
  rw [agree m n _ _ hx hy]

end

end LatticeGrowth
