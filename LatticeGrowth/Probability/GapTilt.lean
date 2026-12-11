module

public import LatticeGrowth.Probability.GapKernel
public import LatticeGrowth.Probability.Quantile
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Tactic.Ring

/-!
# Opposite exponential tilts

The joint density of opposite boundary tilts depends on the gap alone. It changes
the law of the gap while preserving the original conditional kernel.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace LatticeGrowth

private theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {w : β → ℝ≥0∞} (hw : Measurable w) :
    (μ.withDensity (w ∘ f)).map f = (μ.map f).withDensity w := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hf]
  change ∫⁻ a, (g ∘ f) a ∂μ.withDensity (w ∘ f) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hw.comp hf) (hg.comp hf),
    lintegral_withDensity_eq_lintegral_mul _ hw hg, lintegral_map (hw.mul hg) hf]
  rfl

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {K : Kernel ℝ ℝ} [IsMarkovKernel K]

/-- A boundary change of density through the gap preserves any chosen disintegration,
as in the proof of `cor:opposite-tilts`. -/
theorem IsGapKernel.of_gapDensity (hK : IsGapKernel μ ν K) {μ' ν' : Measure ℝ}
    {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    (hprod : μ'.prod ν' = (μ.prod ν).withDensity (fun p ↦ w (p.1 - p.2))) :
    IsGapKernel μ' ν' K := by
  let gap := fun p : ℝ × ℝ ↦ p.1 - p.2
  let T := fun p : ℝ × ℝ ↦ (gap p, p.1)
  let weight := fun p : ℝ × ℝ ↦ w p.1
  have hg : Measurable gap := measurable_fst.sub measurable_snd
  have hT : Measurable T := hg.prodMk measurable_fst
  have hρ : gapLaw μ' ν' = (gapLaw μ ν).withDensity w :=
    (congrArg (Measure.map gap) hprod).trans (map_withDensity_comp _ hg hw)
  change (μ'.prod ν').map T = gapLaw μ' ν' ⊗ₘ K
  calc
    (μ'.prod ν').map T = ((μ.prod ν).withDensity (weight ∘ T)).map T :=
      congrArg (Measure.map T) hprod
    _ = ((μ.prod ν).map T).withDensity weight :=
      map_withDensity_comp _ hT (hw.comp measurable_fst)
    _ = (gapLaw μ ν ⊗ₘ K).withDensity weight :=
      congrArg (fun m : Measure (ℝ × ℝ) ↦ m.withDensity weight) hK
    _ = ((gapLaw μ ν).withDensity w) ⊗ₘ K := (Measure.withDensity_compProd hw).symm
    _ = gapLaw μ' ν' ⊗ₘ K := congrArg (fun m : Measure ℝ ↦ m ⊗ₘ K) hρ.symm

private theorem exists_opposite_tilt_density (μ ν : Measure ℝ) [SFinite ν] (s : ℝ) :
    ∃ w : ℝ → ℝ≥0∞, Measurable w ∧
      (μ.tilted (fun x ↦ s * x)).prod (ν.tilted (fun y ↦ -s * y)) =
        (μ.prod ν).withDensity (fun p ↦ w (p.1 - p.2)) := by
  let a := ∫ x, Real.exp (s * x) ∂μ
  let b := ∫ y, Real.exp (-s * y) ∂ν
  let w := fun v : ℝ ↦ ENNReal.ofReal (Real.exp (s * v) / (a * b))
  have ha : 0 ≤ a := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨w, (Real.measurable_exp.comp (measurable_const.mul measurable_id) |>.div_const _).ennreal_ofReal, ?_⟩
  unfold Measure.tilted
  rw [prod_withDensity (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  change ENNReal.ofReal (Real.exp (s * p.1) / a) *
      ENNReal.ofReal (Real.exp (-s * p.2) / b) =
      ENNReal.ofReal (Real.exp (s * (p.1-p.2)) / (a*b))
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le ha), div_mul_div_comm, ← Real.exp_add]
  ring_nf

/-- The untilted conditional kernel can itself be used after opposite boundary tilts
(`cor:opposite-tilts`). The disintegration identity also holds for mathlib's
zero-measure convention at inadmissible parameters. -/
theorem IsGapKernel.opposite_tilts (hK : IsGapKernel μ ν K) (s : ℝ) :
    IsGapKernel (μ.tilted (fun x ↦ s * x)) (ν.tilted (fun y ↦ -s * y)) K := by
  obtain ⟨w, hw, hp⟩ := exists_opposite_tilt_density μ ν s
  exact hK.of_gapDensity hw hp

/-- Under admissible opposite tilts the two lower-quantile versions agree simultaneously
at every level for almost every gap of the original law, as in `eq:theta-tilt-invariance`. -/
theorem IsGapKernel.ae_lowerQuantile_opposite_tilts (hK : IsGapKernel μ ν K) (s : ℝ)
    (hμ : Integrable (fun x ↦ Real.exp (s * x)) μ)
    (hν : Integrable (fun y ↦ Real.exp (-s * y)) ν) {L : Kernel ℝ ℝ} [IsMarkovKernel L]
    (hL : IsGapKernel (μ.tilted (fun x ↦ s * x)) (ν.tilted (fun y ↦ -s * y)) L) :
    ∀ᵐ v ∂gapLaw μ ν, ∀ u : ℝ, lowerQuantile (K v) u = lowerQuantile (L v) u := by
  have : IsProbabilityMeasure (μ.tilted (fun x ↦ s*x)) := isProbabilityMeasure_tilted hμ
  have : IsProbabilityMeasure (ν.tilted (fun y ↦ -s*y)) := isProbabilityMeasure_tilted hν
  have hac := ((absolutelyContinuous_tilted hμ).prod (absolutelyContinuous_tilted hν)).map
    (measurable_fst.sub measurable_snd)
  have heq := (hK.opposite_tilts s).ae_eq hL
  filter_upwards [hac.ae_le heq] with v hv
  intro u
  rw [show K v = L v from hv]

end LatticeGrowth
