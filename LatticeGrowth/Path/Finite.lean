module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

/-! # Finite backward paths and their quenched law

A path records every east and north edge from the origin to its endpoint. Reading
the constructors backwards implements the transition rule in `def:Q`. The two
axes have deterministic paths. At an interior endpoint the two predecessor path
spaces form a disjoint sum, which gives the first-step formula for any observable.
-/

public section

open MeasureTheory
open scoped unitInterval

namespace LatticeGrowth

/-- `q i j` is the down-step probability at the vertex `(i+1,j+1)` in `def:Q`. -/
abbrev TransitionField := ℕ → ℕ → I

/-- All up-right nearest-neighbor paths from the origin to `(m,n)` in `def:Q`. -/
inductive UpRightPath : ℕ → ℕ → Type where
  | origin : UpRightPath 0 0
  | east {m n} : UpRightPath m n → UpRightPath (m+1) n
  | north {m n} : UpRightPath m n → UpRightPath m (n+1)

namespace UpRightPath

/-- The unique path along the horizontal axis. -/
def bottom : (m : ℕ) → UpRightPath m 0
  | 0 => .origin
  | m+1 => (bottom m).east

/-- The unique path along the vertical axis. -/
def left : (n : ℕ) → UpRightPath 0 n
  | 0 => .origin
  | n+1 => (left n).north

instance (m : ℕ) : Unique (UpRightPath m 0) where
  default := bottom m
  uniq p := by
    induction m with
    | zero => cases p; rfl
    | succ m ih => cases p with | east p => exact congrArg east (ih p)

instance (n : ℕ) : Unique (UpRightPath 0 n) where
  default := left n
  uniq p := by
    induction n with
    | zero => cases p; rfl
    | succ n ih => cases p with | north p => exact congrArg north (ih p)

/-- Decompose every interior path by its last forward edge. -/
def lastStepEquiv (m n : ℕ) : UpRightPath m (n+1) ⊕ UpRightPath (m+1) n ≃
    UpRightPath (m+1) (n+1) where
  toFun := Sum.elim east north
  invFun | .east π => .inl π | .north π => .inr π
  left_inv p := by cases p <;> rfl
  right_inv p := by cases p <;> rfl

instance instFinite : (m n : ℕ) → Finite (UpRightPath m n)
  | 0, _ => inferInstance
  | _+1, 0 => inferInstance
  | m+1, n+1 => by
    let := instFinite m (n+1)
    let := instFinite (m+1) n
    exact Finite.of_equiv _ (lastStepEquiv m n)
termination_by m n => m+n

noncomputable instance (m n : ℕ) : Fintype (UpRightPath m n) := Fintype.ofFinite _
instance (m n : ℕ) : MeasurableSpace (UpRightPath m n) := ⊤
instance (m n : ℕ) : DiscreteMeasurableSpace (UpRightPath m n) := ⟨fun _ => trivial⟩

/-- The probabilities of all traversed edges in `def:Q`, listed backwards.
Axis edges have weight one. -/
@[expose] def edgeWeights (q : TransitionField) : {m n : ℕ} → UpRightPath m n → List ℝ
  | _, _, .origin => []
  | _, _, @east _ 0 π => 1 :: edgeWeights q π
  | _, _, @east i (j+1) π => (1-(q i j).val) :: edgeWeights q π
  | _, _, @north 0 _ π => 1 :: edgeWeights q π
  | _, _, @north (i+1) j π => (q i j).val :: edgeWeights q π

/-- The product formula for the probability of one path in `def:Q`. -/
@[expose] def weight (q : TransitionField) {m n : ℕ} (π : UpRightPath m n) : ℝ :=
  (π.edgeWeights q).prod

theorem weight_nonneg (q : TransitionField) {m n : ℕ} (π : UpRightPath m n) :
    0 ≤ π.weight q := by
  induction π with
  | origin => simp [weight, edgeWeights]
  | @east m n π ih =>
    cases n with
    | zero => simpa [weight, edgeWeights] using ih
    | succ j => exact mul_nonneg (sub_nonneg.mpr (q m j).property.2) ih
  | @north m n π ih =>
    cases m with
    | zero => simpa [weight, edgeWeights] using ih
    | succ i => exact mul_nonneg (q i n).property.1 ih

@[simp] theorem weight_bottom (q : TransitionField) (m : ℕ) : (bottom m).weight q = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [bottom, weight, edgeWeights] using ih

@[simp] theorem weight_left (q : TransitionField) (n : ℕ) : (left n).weight q = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [left, weight, edgeWeights] using ih

private theorem sum_lastStep {m n : ℕ} (f : UpRightPath (m+1) (n+1) → ℝ) :
    ∑ π, f π = (∑ π : UpRightPath m (n+1), f π.east) +
      (∑ π : UpRightPath (m+1) n, f π.north) := by
  rw [← (lastStepEquiv m n).sum_comp f, Fintype.sum_sum_type]
  rfl

/-- Normalization of the edge-product weights, including an empty path at the origin. -/
theorem sum_weight (q : TransitionField) (m n : ℕ) : ∑ π : UpRightPath m n, π.weight q = 1 := by
  induction m generalizing n with
  | zero => rw [Fintype.sum_unique, Subsingleton.elim default (left n), weight_left]
  | succ m west =>
    induction n with
    | zero => rw [Fintype.sum_unique, Subsingleton.elim default (bottom (m+1)), weight_bottom]
    | succ n south =>
      rw [sum_lastStep]
      change (∑ π : UpRightPath m (n+1), (1-(q m n).val)*π.weight q) +
        (∑ π : UpRightPath (m+1) n, (q m n).val*π.weight q) = 1
      rw [← Finset.mul_sum, ← Finset.mul_sum, west, south]
      ring

/-- The first axis vertex encountered while moving backwards, `eq:path-boundary-exits`.
The two coordinates are the horizontal and vertical exits respectively. -/
@[expose] def exit : {m n : ℕ} → UpRightPath m n → ℕ × ℕ
  | _, _, .origin => (0,0)
  | _, _, @east i 0 _ => (i+1,0)
  | _, _, @east _ (_+1) π => π.exit
  | _, _, @north 0 j _ => (0,j+1)
  | _, _, @north (_+1) _ π => π.exit

@[simp] theorem exit_bottom (m : ℕ) : (bottom m).exit = (m,0) := by cases m <;> rfl
@[simp] theorem exit_left (n : ℕ) : (left n).exit = (0,n) := by cases n <;> rfl

/-- Both exit coordinates stay within the endpoint rectangle (`eq:path-boundary-exits`). -/
theorem exit_le {m n : ℕ} (π : UpRightPath m n) : π.exit.1 ≤ m ∧ π.exit.2 ≤ n := by
  induction π with
  | origin => decide
  | @east m n π ih => cases n <;> simp_all [UpRightPath.exit]; omega
  | @north m n π ih => cases m <;> simp_all [UpRightPath.exit]; omega

/-- The interior vertices in backward traversal order, including an interior starting
point and ending before the first axis vertex. -/
@[expose] def interior : {m n : ℕ} → UpRightPath m n → List (ℕ × ℕ)
  | _, _, .origin => []
  | _, _, @east _ 0 _ => []
  | _, _, @north 0 _ _ => []
  | _, _, @east i (j+1) π => (i+1,j+1) :: π.interior
  | _, _, @north (i+1) j π => (i+1,j+1) :: π.interior

@[simp] theorem interior_bottom (m : ℕ) : (bottom m).interior = [] := by cases m <;> rfl
@[simp] theorem interior_left (n : ℕ) : (left n).interior = [] := by cases n <;> rfl

end UpRightPath

/-- The quenched law of the whole path for a fixed transition array (`def:Q`). -/
@[expose] noncomputable def quenchedPathPMF (q : TransitionField) (m n : ℕ) : PMF (UpRightPath m n) :=
  PMF.ofFintype (fun π => ENNReal.ofReal (π.weight q)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => UpRightPath.weight_nonneg ..),
      UpRightPath.sum_weight, ENNReal.ofReal_one])

@[expose] noncomputable def quenchedPathMeasure (q : TransitionField) (m n : ℕ) :
    Measure (UpRightPath m n) := (quenchedPathPMF q m n).toMeasure

instance (q : TransitionField) (m n : ℕ) : IsProbabilityMeasure (quenchedPathMeasure q m n) :=
  inferInstanceAs (IsProbabilityMeasure (quenchedPathPMF q m n).toMeasure)

/-- Each singleton in the quenched law has exactly its product of edge probabilities. -/
theorem quenchedPathMeasure_singleton (q : TransitionField) {m n : ℕ} (π : UpRightPath m n) :
    quenchedPathMeasure q m n {π} = ENNReal.ofReal ((π.edgeWeights q).prod) :=
  (quenchedPathPMF q m n).toMeasure_apply_singleton π (measurableSet_singleton _)

theorem integral_quenchedPathMeasure (q : TransitionField) {m n : ℕ} (F : UpRightPath m n → ℝ) :
    (∫ π, F π ∂quenchedPathMeasure q m n) = ∑ π, π.weight q * F π := by
  rw [quenchedPathMeasure, PMF.integral_eq_sum]
  simp [quenchedPathPMF, ENNReal.toReal_ofReal (UpRightPath.weight_nonneg ..)]

/-- Condition any observable of the complete path on the first backward step. -/
theorem integral_quenchedPathMeasure_succ (q : TransitionField) (i j : ℕ)
    (F : UpRightPath (i+1) (j+1) → ℝ) :
    (∫ π, F π ∂quenchedPathMeasure q (i+1) (j+1)) =
      (1-(q i j).val) * (∫ π, F π.east ∂quenchedPathMeasure q i (j+1)) +
      (q i j).val * ∫ π, F π.north ∂quenchedPathMeasure q (i+1) j := by
  simp only [integral_quenchedPathMeasure]
  rw [UpRightPath.sum_lastStep]
  simp only [UpRightPath.weight, UpRightPath.edgeWeights, List.prod_cons, mul_assoc, Finset.mul_sum]

/-- Evaluate boundary data at the first backward axis hit and accumulate the
interior rewards of `eq:Q-linear-representation` along the path. -/
@[expose] def UpRightPath.payoff (b c : ℕ → ℕ → ℝ) {m n : ℕ} (π : UpRightPath m n) : ℝ :=
  b π.exit.1 π.exit.2 + (π.interior.map (fun v => c v.1 v.2)).sum

/-- Quenched expectation of the boundary payoff and accumulated interior rewards. -/
@[expose] noncomputable def boundaryPayoff (q : TransitionField) (b c : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ :=
  ∫ π, π.payoff b c ∂quenchedPathMeasure q m n

@[simp] theorem boundaryPayoff_bottom (q : TransitionField) (b c : ℕ → ℕ → ℝ) (m : ℕ) :
    boundaryPayoff q b c m 0 = b m 0 := by
  rw [boundaryPayoff, integral_quenchedPathMeasure, Fintype.sum_unique,
    Subsingleton.elim default (UpRightPath.bottom m)]
  simp [UpRightPath.payoff]

@[simp] theorem boundaryPayoff_left (q : TransitionField) (b c : ℕ → ℕ → ℝ) (n : ℕ) :
    boundaryPayoff q b c 0 n = b 0 n := by
  rw [boundaryPayoff, integral_quenchedPathMeasure, Fintype.sum_unique,
    Subsingleton.elim default (UpRightPath.left n)]
  simp [UpRightPath.payoff]

/-- First-step recursion with a running interior reward (`eq:Q-linear-recursion`). -/
theorem boundaryPayoff_succ (q : TransitionField) (b c : ℕ → ℕ → ℝ) (i j : ℕ) :
    boundaryPayoff q b c (i+1) (j+1) =
      (1-(q i j).val)*boundaryPayoff q b c i (j+1) +
        (q i j).val*boundaryPayoff q b c (i+1) j + c (i+1) (j+1) := by
  have east (π : UpRightPath i (j+1)) :
      π.east.payoff b c = π.payoff b c + c (i+1) (j+1) := by
    simp [UpRightPath.payoff, UpRightPath.exit, UpRightPath.interior, add_comm, add_left_comm]
  have north (π : UpRightPath (i+1) j) :
      π.north.payoff b c = π.payoff b c + c (i+1) (j+1) := by
    simp [UpRightPath.payoff, UpRightPath.exit, UpRightPath.interior, add_comm, add_left_comm]
  unfold boundaryPayoff
  rw [integral_quenchedPathMeasure_succ]
  simp only [east, north, integral_add (.of_finite) (integrable_const _), integral_const, probReal_univ, one_smul]
  ring

/-- The expected boundary and interior payoff is the unique solution with the
prescribed axis values and cell recursion (`lem:Q-recursion`). -/
theorem eq_boundaryPayoff_of_recursion (q : TransitionField) (b c f : ℕ → ℕ → ℝ)
    (hb : ∀ i, f i 0 = b i 0) (hl : ∀ j, f 0 j = b 0 j)
    (hstep : ∀ i j, f (i+1) (j+1) =
      (1-(q i j).val)*f i (j+1) + (q i j).val*f (i+1) j + c (i+1) (j+1)) :
    f = boundaryPayoff q b c := by
  funext m n
  induction m generalizing n with
  | zero => simpa using hl n
  | succ m west =>
    induction n with
    | zero => simpa using hb (m+1)
    | succ n south => rw [hstep, boundaryPayoff_succ, west, south]

/-- Comparison from above in `lem:Q-recursion` needs the inequalities only on
the given rectangle. -/
theorem boundaryPayoff_le_of_super (q : TransitionField) (b c g : ℕ → ℕ → ℝ) (M N : ℕ)
    (hb : ∀ i ≤ M, b i 0 ≤ g i 0) (hl : ∀ j ≤ N, b 0 j ≤ g 0 j)
    (hstep : ∀ i < M, ∀ j < N, (1-(q i j).val)*g i (j+1) +
      (q i j).val*g (i+1) j + c (i+1) (j+1) ≤ g (i+1) (j+1)) :
    ∀ m ≤ M, ∀ n ≤ N, boundaryPayoff q b c m n ≤ g m n := by
  intro m hm
  induction m with
  | zero => intro n hn; simpa using hl n hn
  | succ m west =>
    intro n hn
    induction n with
    | zero => simpa using hb (m+1) hm
    | succ n south =>
      rw [boundaryPayoff_succ]
      apply le_trans _ (hstep m hm n hn)
      exact add_le_add_left (add_le_add
        (mul_le_mul_of_nonneg_left (west (Nat.le_of_succ_le hm) _ hn) (sub_nonneg.mpr (q m n).property.2))
        (mul_le_mul_of_nonneg_left (south (Nat.le_of_succ_le hn)) (q m n).property.1)) _

end LatticeGrowth
