module

public import LatticeGrowth.Model.Frontier
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.Abel

/-! # Translation invariance of the full height and edge fields -/

public section

open MeasureTheory ProbabilityTheory

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)

/-- Boundary increments and fresh bulk uniforms for the entire quadrant based
at `(k,l)` in `prop:stationarity`. -/
@[expose] noncomputable def translatedEnvironment (k l : ℕ) (ω : InputSite → ℝ) :
    InputSite → ℝ
  | .bottom i => horizontal (D.inputHeight ω) (k+i) l
  | .left j => vertical (D.inputHeight ω) k (l+j)
  | .bulk i j => ω (.bulk (k+i) (l+j))

private def translatedSite (k l : ℕ) : InputSite → InputSite
  | .bottom i => .bottom (k+i)
  | .left j => .left (l+j)
  | .bulk i j => .bulk (k+i) j

private theorem translatedSite_injective (k l : ℕ) : Function.Injective (translatedSite k l) := by
  intro s t h
  cases s <;> cases t <;> simp_all [translatedSite]

/-- Two rectangles cut out horizontal and vertical frontier segments from `(k,l)`.
Both segments can be made arbitrarily long by increasing `n`. -/
private def shiftIdeal (k l n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (k+n)).product (Finset.range l)) ∪
    ((Finset.range k).product (Finset.range (l+n)))

private theorem mem_shiftIdeal {i j k l n : ℕ} : (i,j) ∈ shiftIdeal k l n ↔
    i < k+n ∧ j < l ∨ i < k ∧ j < l+n := by simp [shiftIdeal]

private theorem isCellIdeal_shiftIdeal (k l n : ℕ) : IsCellIdeal (shiftIdeal k l n) := by
  rintro ⟨i,j⟩ h ⟨a,b⟩ ha hb
  rw [mem_shiftIdeal] at h ⊢
  simp only at ha hb
  omega

private theorem colHeight_shiftIdeal (k l : ℕ) {i n : ℕ} (hi : i < n) :
    colHeight (shiftIdeal k l n) (k+i) = l := by
  have h (b : ℕ) := (isCellIdeal_shiftIdeal k l n).mem_iff_lt_colHeight (k+i) b
  simp only [mem_shiftIdeal] at h
  have h₁ := h l
  have h₂ := h (colHeight (shiftIdeal k l n) (k+i))
  omega

private theorem rowWidth_shiftIdeal (k l : ℕ) {j n : ℕ} (hj : j < n) :
    rowWidth (shiftIdeal k l n) (l+j) = k := by
  have h (a : ℕ) := (isCellIdeal_shiftIdeal k l n).mem_iff_lt_rowWidth a (l+j)
  simp only [mem_shiftIdeal] at h
  have h₁ := h k
  have h₂ := h (rowWidth (shiftIdeal k l n) (l+j))
  omega

private def extent : InputSite → ℕ
  | .bottom i | .bulk i _ => i
  | .left j => j

theorem measurable_translatedEnvironment (k l : ℕ) : Measurable (D.translatedEnvironment k l) := by
  apply Measurable.of_eval
  intro s
  cases s with
  | bottom i =>
    simp only [translatedEnvironment, horizontal]
    exact (D.measurable_inputHeight _ _).sub (D.measurable_inputHeight _ _)
  | left j =>
    simp only [translatedEnvironment, vertical]
    exact (D.measurable_inputHeight _ _).sub (D.measurable_inputHeight _ _)
  | bulk i j => exact measurable_pi_apply _

/-- Subtracting the height at the new origin yields the deterministic height recursion
in the translated environment, for every realization (`eq:height-stationarity`). -/
theorem recentered_height_eq (k l : ℕ) (ω : InputSite → ℝ) :
    (fun i j => D.inputHeight ω (k+i) (l+j) - D.inputHeight ω k l) =
      D.inputHeight (D.translatedEnvironment k l ω) := by
  let H := D.inputHeight ω
  apply height_unique
  · simp
  · intro i
    simp only [translatedEnvironment, horizontal]
    change H (k+(i+1)) (l+0) - H k l =
      H (k+i) (l+0) - H k l + (H ((k+i)+1) l - H (k+i) l)
    simp only [Nat.add_zero, Nat.add_assoc]
    abel
  · intro j
    simp only [translatedEnvironment, vertical]
    change H (k+0) (l+(j+1)) - H k l =
      H (k+0) (l+j) - H k l + (H k ((l+j)+1) - H k (l+j))
    simp only [Nat.add_zero, Nat.add_assoc]
    abel
  · intro i j
    have hc := height_cell_succ (fun a => ω (.bottom a)) (fun b => ω (.left b))
      (fun a b => D.theta (ω (.bulk a b))) (k+i) (l+j)
    change H ((k+i)+1) ((l+j)+1) = H (k+i) ((l+j)+1) +
      D.theta (ω (.bulk (k+i) (l+j))) (H ((k+i)+1) (l+j) - H (k+i) ((l+j)+1)) at hc
    change H (k+(i+1)) (l+(j+1)) - H k l = H (k+i) (l+(j+1)) - H k l +
      D.theta (ω (.bulk (k+i) (l+j)))
        ((H (k+(i+1)) (l+j) - H k l) - (H (k+i) (l+(j+1)) - H k l))
    simp only [Nat.add_assoc] at hc ⊢
    rw [hc, sub_sub_sub_cancel_right]
    abel

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- All translated boundary increments and all translated bulk uniforms jointly have
the original product law (`prop:stationarity`). -/
theorem measurePreserving_translatedEnvironment (k l : ℕ) :
    MeasurePreserving (D.translatedEnvironment k l) (inputMeasure μ ν) (inputMeasure μ ν) := by
  obtain ⟨hI, hm⟩ := D.independent_of_finite_frontiers
    (fun s ω => D.translatedEnvironment k l ω s) (translatedSite k l)
    (translatedSite_injective k l) (by
      intro t
      let n := t.sup extent + 1
      refine ⟨shiftIdeal k l n, isCellIdeal_shiftIdeal k l n, ?_⟩
      intro s hs ω
      have h : extent s < n := Nat.lt_succ_of_le (Finset.le_sup (f := extent) hs)
      cases s with
      | bottom i => simp [translatedEnvironment, translatedSite, frontierEnvironment,
          colHeight_shiftIdeal k l (show i < n from h)]
      | left j => simp [translatedEnvironment, translatedSite, frontierEnvironment,
          rowWidth_shiftIdeal k l (show j < n from h)]
      | bulk i j => simp [translatedEnvironment, translatedSite, frontierEnvironment,
          colHeight_shiftIdeal k l (show i < n from h)])
  have hcoord (s : InputSite) : HasLaw (fun ω => D.translatedEnvironment k l ω s)
      (inputMarginal μ ν s) (inputMeasure μ ν) := by cases s <;> exact hm _
  have hM := D.measurable_translatedEnvironment k l
  exact ⟨hM, (hI.hasLaw_infinitePi hcoord hM.aemeasurable).map_eq⟩

/-- At every cell the driving uniform is independent of the two incoming edges,
with their full product law (`eq:local-stationarity`, `eq:paired-height-update`). -/
theorem incomingCell_hasLaw (i j : ℕ) :
    HasLaw (fun ω => (ω (.bulk i j),
      (horizontal (D.inputHeight ω) i j, vertical (D.inputHeight ω) i j)))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (μ.prod ν)) (inputMeasure μ ν) := by
  simpa only [Function.comp_def, translatedEnvironment, Nat.add_zero] using
    (canonical_cell_hasLaw μ ν 0 0).comp (D.measurePreserving_translatedEnvironment i j).hasLaw

/-- Equality in law of the *whole* translated, recentered height field and the
original field, Proposition `prop:stationarity`, equation `eq:height-stationarity`. -/
theorem height_stationarity (k l : ℕ) :
    IdentDistrib (fun ω i j => D.inputHeight ω (k+i) (l+j) - D.inputHeight ω k l)
      D.inputHeight (inputMeasure μ ν) (inputMeasure μ ν) := by
  have hM := D.measurePreserving_translatedEnvironment k l
  have hH : Measurable D.inputHeight :=
    Measurable.of_eval fun i => Measurable.of_eval (D.measurable_inputHeight i)
  have he : IdentDistrib (D.translatedEnvironment k l) id (inputMeasure μ ν) (inputMeasure μ ν) :=
    ⟨hM.measurable.aemeasurable, measurable_id.aemeasurable, hM.map_eq.trans Measure.map_id.symm⟩
  have h := he.comp hH
  rw [show (fun ω i j => D.inputHeight ω (k+i) (l+j) - D.inputHeight ω k l) =
    D.inputHeight ∘ D.translatedEnvironment k l from funext (D.recentered_height_eq k l)]
  exact h

/-- Joint translation invariance of all horizontal and vertical edges,
Proposition `prop:stationarity`, equation `eq:edge-stationarity`. -/
theorem edge_stationarity (k l : ℕ) :
    IdentDistrib (fun ω i j => (horizontal (D.inputHeight ω) (k+i) (l+j),
      vertical (D.inputHeight ω) (k+i) (l+j)))
      (fun ω i j => (horizontal (D.inputHeight ω) i j, vertical (D.inputHeight ω) i j))
      (inputMeasure μ ν) (inputMeasure μ ν) := by
  let edges (H : ℕ → ℕ → ℝ) (i j : ℕ) := (horizontal H i j, vertical H i j)
  have he : Measurable edges := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    have ev (a b : ℕ) : Measurable (fun H : ℕ → ℕ → ℝ => H a b) :=
      (measurable_pi_apply b).comp (measurable_pi_apply a)
    simp only [edges, horizontal, vertical]
    exact ((ev (i+1) j).sub (ev i j)).prodMk ((ev i (j+1)).sub (ev i j))
  have h := (D.height_stationarity k l).comp he
  simpa only [edges, Function.comp_def, horizontal, vertical, Nat.add_assoc,
    sub_sub_sub_cancel_right] using h

end LatticeGrowth.ConditionalUpdate
