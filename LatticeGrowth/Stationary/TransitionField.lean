module

public import LatticeGrowth.Path.ExitTranslation
public import LatticeGrowth.Model.BoundaryCoupling
public import LatticeGrowth.Model.StationaryTilts

/-! # Stationary transition probabilities from the marked gap field

The common uniform at a cell is coupled to its incoming gap. Translating the
entire environment preserves their joint field and hence every measurable
routing rule applied to those pairs, as used in `prop:path-transition-stationarity`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)

/-- Evaluate a local routing rule on the bulk uniform and the incoming gap.
The index `(i,j)` denotes the cell with northeast corner `(i+1,j+1)` in `def:Q`. -/
@[expose] noncomputable def transitionField (route : ℝ × ℝ → I) (ω : InputSite → ℝ) :
    TransitionField := fun i j =>
  route (ω (.bulk i j), D.inputHeight ω (i+1) j - D.inputHeight ω i (j+1))

theorem measurable_transitionField {route : ℝ × ℝ → I} (hr : Measurable route) :
    Measurable (D.transitionField route) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  exact hr.comp ((measurable_pi_apply (.bulk i j)).prodMk
    ((D.measurable_inputHeight (i+1) j).sub (D.measurable_inputHeight i (j+1))))

private theorem transitionField_translated (route : ℝ × ℝ → I) (k l : ℕ) (ω : InputSite → ℝ) :
    (fun i j => D.transitionField route ω (k+i) (l+j)) =
      D.transitionField route (D.translatedEnvironment k l ω) := by
  funext i j
  simp only [transitionField, ← D.recentered_height_eq k l ω, translatedEnvironment,
    sub_sub_sub_cancel_right, Nat.add_assoc]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Joint shift-invariance for the whole field of local transition probabilities
in the stationary product environment (`prop:path-transition-stationarity`). -/
theorem transitionField_stationarity {route : ℝ × ℝ → I} (hr : Measurable route) (k l : ℕ) :
    IdentDistrib (fun ω i j => D.transitionField route ω (k+i) (l+j))
      (D.transitionField route) (inputMeasure μ ν) (inputMeasure μ ν) := by
  have h := D.measurePreserving_translatedEnvironment k l
  have he := h.hasLaw.identDistrib (MeasurePreserving.id (inputMeasure μ ν)).hasLaw
  rw [show (fun ω i j => D.transitionField route ω (k+i) (l+j)) =
      D.transitionField route ∘ D.translatedEnvironment k l from
      funext (D.transitionField_translated route k l)]
  exact he.comp (D.measurable_transitionField hr)

/-- The random transition field for the manuscript's shared boundary and bulk
uniforms at tilts `(a,b)` (`def:Q`), parametrized by the local routing rule. -/
@[expose] noncomputable def coupledTransitionField (route : ℝ × ℝ → I) (a b : ℝ) :
    (InputSite → ℝ) → TransitionField :=
  D.transitionField route ∘ boundaryQuantileEnvironment
    (μ.tilted (fun x => a*x)) (ν.tilted (fun y => b*y))

/-- Whole-field stationarity in the actual common-uniform coupling at every
admissible opposite tilt, for a measurable routing rule applied to the uniform
and gap (`prop:path-transition-stationarity`). -/
theorem coupledTransitionField_stationarity {route : ℝ × ℝ → I} (hr : Measurable route)
    (s : ℝ) (hμ : Integrable (fun x => Real.exp (s*x)) μ)
    (hν : Integrable (fun y => Real.exp (-s*y)) ν) :
    TransitionFieldStationary (D.coupledTransitionField route s (-s)) uniformInputMeasure := by
  intro k l
  let α := μ.tilted (fun x => s*x)
  let β := ν.tilted (fun y => -s*y)
  let : IsProbabilityMeasure α := isProbabilityMeasure_tilted hμ
  let : IsProbabilityMeasure β := isProbabilityMeasure_tilted hν
  let E := D.oppositeTilt s hμ hν
  have h := E.transitionField_stationarity hr k l
  have hQ := measurePreserving_boundaryQuantileEnvironment α β
  have law := hQ.hasLaw.identDistrib (MeasurePreserving.id (inputMeasure α β)).hasLaw
  have transfer {X : (InputSite → ℝ) → TransitionField} (hx : AEMeasurable X (inputMeasure α β)) :
      IdentDistrib (X ∘ boundaryQuantileEnvironment α β) X uniformInputMeasure (inputMeasure α β) :=
    law.comp_of_aemeasurable (hQ.map_eq.symm ▸ hx)
  exact ((transfer h.aemeasurable_fst).trans h).trans (transfer h.aemeasurable_snd).symm

/-- The two ordinary-axis exit translations in `eq:Qtranslation` for the
common-uniform opposite-tilt field of a measurable routing rule. -/
theorem coupled_exit_translation {route : ℝ × ℝ → I} (hr : Measurable route)
    (s : ℝ) (hμ : Integrable (fun x => Real.exp (s*x)) μ)
    (hν : Integrable (fun y => Real.exp (-s*y)) ν) (k l m n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let q := D.coupledTransitionField route s (-s)
    IdentDistrib
        (fun ω => (quenchedPathMeasure (q ω) (k+m) n).real {π | (π.exit.1 : ℝ) ≤ k+t})
        (fun ω => (quenchedPathMeasure (q ω) m n).real {π | (π.exit.1 : ℝ) ≤ t})
        uniformInputMeasure uniformInputMeasure ∧
    IdentDistrib
        (fun ω => (quenchedPathMeasure (q ω) m (l+n)).real {π | (π.exit.2 : ℝ) ≤ l+t})
        (fun ω => (quenchedPathMeasure (q ω) m n).real {π | (π.exit.2 : ℝ) ≤ t})
        uniformInputMeasure uniformInputMeasure := by
  have h := D.coupledTransitionField_stationarity hr s hμ hν
  let q := D.coupledTransitionField route s (-s)
  let x (i j : ℕ) (v : ℝ) (ω : InputSite → ℝ) :=
    (quenchedPathMeasure (q ω) i j).real {π | (π.exit.1 : ℝ) ≤ v}
  let y (i j : ℕ) (v : ℝ) (ω : InputSite → ℝ) :=
    (quenchedPathMeasure (q ω) i j).real {π | (π.exit.2 : ℝ) ≤ v}
  have hx := (h.identDistrib_exit_translation k 0 m n ht).1
  have hy := (h.identDistrib_exit_translation 0 l m n ht).2
  simp only [UpRightPath.lastRow_zero] at hx
  simp only [UpRightPath.lastColumn_zero] at hy
  change IdentDistrib (x (k+m) (0+n) (k+t)) (x m n t) _ _ at hx
  change IdentDistrib (y (0+m) (l+n) (l+t)) (y m n t) _ _ at hy
  rw [Nat.zero_add] at hx hy
  exact ⟨hx, hy⟩

end LatticeGrowth.ConditionalUpdate
