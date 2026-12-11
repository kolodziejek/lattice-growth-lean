module

public import LatticeGrowth.Path.Crossing
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.Linarith

/-! # Translation and duality of quenched exit probabilities -/

public section

open MeasureTheory ProbabilityTheory

namespace LatticeGrowth

/-- Translate all interior coefficients by the lattice vector `(k,l)` in `eq:ti`. -/
@[expose] def shiftTransitionField (q : TransitionField) (k l : ℕ) : TransitionField :=
  fun i j => q (k+i) (l+j)

theorem measurable_shiftTransitionField (k l : ℕ) :
    Measurable (fun q => shiftTransitionField q k l) :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply (l+j)).comp (measurable_pi_apply (k+i))

/-- The quenched mass of each individual path is measurable in the whole coefficient field. -/
theorem UpRightPath.measurable_weight {m n : ℕ} (π : UpRightPath m n) :
    Measurable (fun q : TransitionField => π.weight q) := by
  induction π with
  | origin => exact measurable_const
  | @east m n π ih =>
    cases n with
    | zero => simpa [weight, edgeWeights] using ih
    | succ j =>
      exact (measurable_const.sub (measurable_subtype_coe.comp
        ((measurable_pi_apply j).comp (measurable_pi_apply m)))).mul ih
  | @north m n π ih =>
    cases m with
    | zero => simpa [weight, edgeWeights] using ih
    | succ i =>
      exact (measurable_subtype_coe.comp
        ((measurable_pi_apply n).comp (measurable_pi_apply i))).mul ih

/-- Integrating any fixed path observable gives a measurable function of the coefficient field. -/
theorem measurable_integral_quenchedPathMeasure {m n : ℕ} (F : UpRightPath m n → ℝ) :
    Measurable (fun q => ∫ π, F π ∂quenchedPathMeasure q m n) := by
  simp only [integral_quenchedPathMeasure]
  exact Finset.measurable_sum _ fun π _ => π.measurable_weight.mul_const _

/-- The quenched probability of every path event is measurable in the environment. -/
theorem measurable_real_quenchedPathMeasure {m n : ℕ} (S : Set (UpRightPath m n)) :
    Measurable (fun q => (quenchedPathMeasure q m n).real S) := by
  simpa only [integral_indicator_one (MeasurableSet.of_discrete (s := S))] using
    measurable_integral_quenchedPathMeasure (S.indicator (1 : UpRightPath m n → ℝ))

/-- Joint exit translation. Subtracting the shift with natural subtraction clips the
crossing on the extended axis at the origin of the translated rectangle. -/
theorem integral_translated_exits (q : TransitionField) (k l : ℕ) (f : ℕ → ℕ → ℝ) (m n : ℕ) :
    (∫ π, f (π.lastRow l - k) (π.lastColumn k - l) ∂quenchedPathMeasure q (k+m) (l+n)) =
      ∫ π, f π.exit.1 π.exit.2 ∂quenchedPathMeasure (shiftTransitionField q k l) m n := by
  induction m generalizing n with
  | zero =>
    simp only [Nat.add_zero]
    trans f 0 n
    · convert integral_const (μ := quenchedPathMeasure q k (l+n)) (f 0 n) using 1
      · apply integral_congr_ae
        exact ae_of_all _ fun π => by simp [Nat.sub_eq_zero_of_le (π.lastRow_le l)]
      · simp
    · rw [integral_quenchedPathMeasure, Fintype.sum_unique,
        Subsingleton.elim default (UpRightPath.left n)]
      simp
  | succ m west =>
    induction n with
    | zero =>
      simp only [Nat.add_zero]
      trans f (m+1) 0
      · convert integral_const (μ := quenchedPathMeasure q (k+(m+1)) l) (f (m+1) 0) using 1
        · apply integral_congr_ae
          exact ae_of_all _ fun π => by simp [Nat.sub_eq_zero_of_le (π.lastColumn_le k)]
        · simp
      · rw [integral_quenchedPathMeasure, Fintype.sum_unique,
          Subsingleton.elim default (UpRightPath.bottom (m+1))]
        simp
    | succ n south =>
      simp only [Nat.add_succ] at south ⊢
      rw [integral_quenchedPathMeasure_succ q (k+m) (l+n)
          (fun π => f (π.lastRow l - k) (π.lastColumn k - l)),
        integral_quenchedPathMeasure_succ (shiftTransitionField q k l) m n
          (fun π => f π.exit.1 π.exit.2)]
      simp only [UpRightPath.lastRow, UpRightPath.lastColumn, UpRightPath.exit,
        ite_eq_right (show l ≠ l+n+1 by omega), ite_eq_right (show k ≠ k+m+1 by omega)]
      rw [← south, ← west (n+1)]
      rfl

/-- Joint probability form of exit translation, for every set of exit pairs. -/
theorem real_quenchedPathMeasure_translated_exits (q : TransitionField) (k l m n : ℕ)
    (S : Set (ℕ × ℕ)) :
    (quenchedPathMeasure q (k+m) (l+n)).real
      {π | (π.lastRow l - k, π.lastColumn k - l) ∈ S} =
    (quenchedPathMeasure (shiftTransitionField q k l) m n).real {π | π.exit ∈ S} := by
  classical
  rw [← integral_indicator_one MeasurableSet.of_discrete,
    ← integral_indicator_one MeasurableSet.of_discrete]
  simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, Prod.mk.eta] using
    integral_translated_exits q k l (fun x y => if (x,y) ∈ S then 1 else 0) m n

private theorem cast_sub_le_iff (r k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ((r-k : ℕ) : ℝ) ≤ u ↔ (r : ℝ) ≤ k+u := by
  by_cases h : k ≤ r
  · rw [Nat.cast_sub h]
    constructor <;> intro H <;> linarith
  · have hrk : r ≤ k := by omega
    rw [Nat.sub_eq_zero_of_le hrk, Nat.cast_zero]
    exact iff_of_true hu (le_add_of_le_of_nonneg (by exact_mod_cast hrk) hu)

/-- Horizontal exit translation, the first identity in `lem:basicId`. -/
theorem quenched_row_exit_translation (q : TransitionField) (k l m n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (quenchedPathMeasure q (k+m) (l+n)).real {π | (π.lastRow l : ℝ) ≤ k+u} =
    (quenchedPathMeasure (shiftTransitionField q k l) m n).real {π | (π.exit.1 : ℝ) ≤ u} := by
  simpa only [Set.mem_ofPred_eq, cast_sub_le_iff _ _ hu] using
    real_quenchedPathMeasure_translated_exits q k l m n {xy | (xy.1 : ℝ) ≤ u}

/-- Vertical exit translation, the second identity in `lem:basicId`. -/
theorem quenched_column_exit_translation (q : TransitionField) (k l m n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (quenchedPathMeasure q (k+m) (l+n)).real {π | (π.lastColumn k : ℝ) ≤ l+u} =
    (quenchedPathMeasure (shiftTransitionField q k l) m n).real {π | (π.exit.2 : ℝ) ≤ u} := by
  simpa only [Set.mem_ofPred_eq, cast_sub_le_iff _ _ hu] using
    real_quenchedPathMeasure_translated_exits q k l m n {xy | (xy.2 : ℝ) ≤ u}

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Equality in law of the entire shifted coefficient array for each shift (`eq:ti`). -/
@[expose] def TransitionFieldStationary (q : Ω → TransitionField) (P : Measure Ω) : Prop :=
  ∀ k l, IdentDistrib (fun ω => shiftTransitionField (q ω) k l) q P P

/-- Under whole-field stationarity the translated quenched event has the same
distribution as the original exit event, for every set of exit pairs. -/
theorem TransitionFieldStationary.identDistrib_translated_exits
    {q : Ω → TransitionField} {P : Measure Ω} (hq : TransitionFieldStationary q P)
    (k l m n : ℕ) (S : Set (ℕ × ℕ)) :
    IdentDistrib
      (fun ω => (quenchedPathMeasure (q ω) (k+m) (l+n)).real
        {π | (π.lastRow l - k, π.lastColumn k - l) ∈ S})
      (fun ω => (quenchedPathMeasure (q ω) m n).real {π | π.exit ∈ S}) P P := by
  simp_rw [real_quenchedPathMeasure_translated_exits]
  exact (hq k l).comp (measurable_real_quenchedPathMeasure {π : UpRightPath m n | π.exit ∈ S})

/-- The horizontal and vertical translations in `lem:basicId` preserve the laws
of the respective quenched probabilities under a stationary coefficient field. -/
theorem TransitionFieldStationary.identDistrib_exit_translation
    {q : Ω → TransitionField} {P : Measure Ω} (hq : TransitionFieldStationary q P)
    (k l m n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    IdentDistrib
        (fun ω => (quenchedPathMeasure (q ω) (k+m) (l+n)).real {π | (π.lastRow l : ℝ) ≤ k+u})
        (fun ω => (quenchedPathMeasure (q ω) m n).real {π | (π.exit.1 : ℝ) ≤ u}) P P ∧
    IdentDistrib
        (fun ω => (quenchedPathMeasure (q ω) (k+m) (l+n)).real {π | (π.lastColumn k : ℝ) ≤ l+u})
        (fun ω => (quenchedPathMeasure (q ω) m n).real {π | (π.exit.2 : ℝ) ≤ u}) P P := by
  constructor
  · simpa only [Set.mem_ofPred_eq, cast_sub_le_iff _ _ hu] using
      hq.identDistrib_translated_exits k l m n {xy | (xy.1 : ℝ) ≤ u}
  · simpa only [Set.mem_ofPred_eq, cast_sub_le_iff _ _ hu] using
      hq.identDistrib_translated_exits k l m n {xy | (xy.2 : ℝ) ≤ u}

/-- Exit point duality (`lem:exit_duality`). All path laws are evaluated in the
same random field. The positive horizontal displacement from the crossing point
to the upper-right endpoint suffices to exclude that endpoint. -/
theorem TransitionFieldStationary.exit_duality
    {q : Ω → TransitionField} {P : Measure Ω} (hq : TransitionFieldStationary q P)
    (m n u v : ℕ) (hm : 0 < m) :
    IdentDistrib
      (fun ω => (quenchedPathMeasure (q ω) (m+u) n).real {π | π.exit.1 ≤ u})
      (fun ω => (quenchedPathMeasure (q ω) m (n+v)).real {π | v < π.exit.2}) P P := by
  have hrow := hq.identDistrib_translated_exits 0 v (m+u) n {xy | xy.1 ≤ u}
  have hcol := hq.identDistrib_translated_exits u 0 m (n+v) {xy | v < xy.2}
  simp only [Set.mem_ofPred_eq, Nat.sub_zero] at hrow hcol
  let row (r : TransitionField) (i j : ℕ) :=
    (quenchedPathMeasure r i j).real {π | π.lastRow v ≤ u}
  let col (r : TransitionField) (i j : ℕ) :=
    (quenchedPathMeasure r i j).real {π | v < π.lastColumn u}
  change IdentDistrib (fun ω => row (q ω) (0+(m+u)) (v+n)) _ P P at hrow
  change IdentDistrib (fun ω => col (q ω) (u+m) (0+(n+v))) _ P P at hcol
  rw [Nat.zero_add, Nat.add_comm v n] at hrow
  rw [Nat.zero_add, Nat.add_comm u m] at hcol
  have heq : {π : UpRightPath (m+u) (n+v) | π.lastRow v ≤ u} =
      {π | v < π.lastColumn u} := by
    ext π
    exact π.lastRow_le_iff_lastColumn_gt (by omega) (by omega)
      (fun h => by have := congrArg Prod.fst h; simp at this; omega)
  have hmid : (fun ω => row (q ω) (m+u) (n+v)) = (fun ω => col (q ω) (m+u) (n+v)) := by
    funext ω
    exact congrArg (quenchedPathMeasure (q ω) (m+u) (n+v)).real heq
  rw [hmid] at hrow
  exact hrow.symm.trans hcol

/-- Ordered-endpoint form of `lem:exit_duality`. -/
theorem TransitionFieldStationary.exit_duality_of_order
    {q : Ω → TransitionField} {P : Measure Ω} (hq : TransitionFieldStationary q P)
    {m n m' n' : ℕ} (hm' : 0 < m') (hm : m' < m) (hn : n < n') :
    IdentDistrib
      (fun ω => (quenchedPathMeasure (q ω) m n).real {π | π.exit.1 ≤ m-m'})
      (fun ω => (quenchedPathMeasure (q ω) m' n').real {π | n'-n < π.exit.2}) P P := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hm.le
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hn.le
  simpa only [Nat.add_sub_cancel_left] using hq.exit_duality m' n u v hm'

end LatticeGrowth
