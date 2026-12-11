module

public import LatticeGrowth.Model.Update
public import LatticeGrowth.Probability.GapTilt

/-! # Reusing the chosen update for admissible opposite tilts -/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : ConditionalUpdate μ ν)

/-- Opposite exponential tilts preserve the chosen conditional kernel, including its
pointwise support specification (`cor:opposite-tilts`). -/
@[expose] noncomputable def oppositeTilt (s : ℝ)
    (hμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hν : Integrable (fun y => Real.exp (-s * y)) ν) :
    ConditionalUpdate (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)) where
  kernel := D.kernel
  markov := D.markov
  disintegrates := D.disintegrates.opposite_tilts s
  fiber := by
    have hX : (μ.tilted (fun x => s * x)).support = μ.support :=
      Set.Subset.antisymm (tilted_absolutelyContinuous _ _).support_mono
        (absolutelyContinuous_tilted hμ).support_mono
    have hY : (ν.tilted (fun y => -s * y)).support = ν.support :=
      Set.Subset.antisymm (tilted_absolutelyContinuous _ _).support_mono
        (absolutelyContinuous_tilted hν).support_mono
    simpa only [hX, hY] using D.fiber

/-- The transported update uses literally the same quantile at every input. Two
separately chosen versions enjoy the a.e. statement of `eq:theta-tilt-invariance`. -/
@[simp] theorem theta_oppositeTilt (s : ℝ)
    (hμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hν : Integrable (fun y => Real.exp (-s * y)) ν) :
    (D.oppositeTilt s hμ hν).theta = D.theta := rfl

/-- The original one-cell update preserves the product of the opposite-tilted edge laws. -/
theorem map_pair_opposite_tilts (s : ℝ)
    (hμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hν : Integrable (fun y => Real.exp (-s * y)) ν) :
    let μs := μ.tilted (fun x => s * x)
    let νs := ν.tilted (fun y => -s * y)
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod (gapLaw μs νs)).map D.pair = μs.prod νs := by
  have : IsProbabilityMeasure (μ.tilted (fun x => s * x)) := isProbabilityMeasure_tilted hμ
  have : IsProbabilityMeasure (ν.tilted (fun y => -s * y)) := isProbabilityMeasure_tilted hν
  exact (D.oppositeTilt s hμ hν).map_pair

end LatticeGrowth.ConditionalUpdate
