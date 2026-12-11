module

public import LatticeGrowth.Analysis.UpdateSlope
public import LatticeGrowth.Stationary.TransitionField

/-! # The quenched path law of the stationary lattice growth model -/

public section

open MeasureTheory ProbabilityTheory

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : ConditionalUpdate μ ν)

/-- The random array of down-step probabilities in `def:Q`(ii), on the one
common-uniform coupling of every pair of boundary tilts. -/
noncomputable abbrev diniTransitionField (hD : D.MonotoneOnGaps) (a b : ℝ) :=
  D.coupledTransitionField (D.diniRoute hD) a b

/-- The quenched law on complete paths from `eq:quenched-path-measure`.
Fixing the environment leaves only the path randomness. -/
noncomputable abbrev diniPathMeasure (hD : D.MonotoneOnGaps) (a b : ℝ)
    (ω : InputSite → ℝ) (m n : ℕ) :=
  quenchedPathMeasure (D.diniTransitionField hD a b ω) m n

variable {D} (hD : D.MonotoneOnGaps) (s : ℝ)
    (hμ : Integrable (fun x => Real.exp (s*x)) μ)
    (hν : Integrable (fun y => Real.exp (-s*y)) ν)

include hμ hν

/-- The entire upper-Dini transition field is stationary in law at every
admissible opposite tilt (`prop:path-transition-stationarity`). -/
theorem diniTransitionField_stationarity :
    TransitionFieldStationary (D.diniTransitionField hD s (-s)) uniformInputMeasure :=
  D.coupledTransitionField_stationarity (measurable_diniRoute hD) s hμ hν

/-- Horizontal and vertical exit translations for the model's quenched law,
including zero displacements and endpoints on the axes (`eq:Qtranslation`). -/
theorem dini_exit_translation (k l m n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let Q := D.diniPathMeasure hD s (-s)
    IdentDistrib
        (fun ω => (Q ω (k+m) n).real {π | (π.exit.1 : ℝ) ≤ k+t})
        (fun ω => (Q ω m n).real {π | (π.exit.1 : ℝ) ≤ t})
        uniformInputMeasure uniformInputMeasure ∧
    IdentDistrib
        (fun ω => (Q ω m (l+n)).real {π | (π.exit.2 : ℝ) ≤ l+t})
        (fun ω => (Q ω m n).real {π | (π.exit.2 : ℝ) ≤ t})
        uniformInputMeasure uniformInputMeasure :=
  D.coupled_exit_translation (measurable_diniRoute hD) s hμ hν k l m n ht

/-- The two quenched exit probabilities of the upper-Dini model are equal in
distribution (`eq:exit-duality_`). The second event uses a strict threshold. -/
theorem dini_exit_duality (m n k l : ℕ) (hm : 0 < m) :
    let Q := D.diniPathMeasure hD s (-s)
    IdentDistrib
      (fun ω => (Q ω (m+k) n).real {π | π.exit.1 ≤ k})
      (fun ω => (Q ω m (n+l)).real {π | l < π.exit.2})
      uniformInputMeasure uniformInputMeasure :=
  (diniTransitionField_stationarity hD s hμ hν).exit_duality m n k l hm

end LatticeGrowth.ConditionalUpdate
