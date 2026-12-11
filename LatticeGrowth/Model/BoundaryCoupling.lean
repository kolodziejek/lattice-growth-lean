module

public import LatticeGrowth.Model.BoundaryInputs
public import LatticeGrowth.Probability.Quantile

/-! # Coupling the boundary laws by common uniforms

The two boundary sequences and the interior sequence use a single indexed family of
independent uniforms. Changing either boundary law changes only the corresponding
lower quantile in `eq:boundary-quantile-coupling`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth

local notation "𝒰" => (volume.restrict (Ioo (0 : ℝ) 1))

local instance : IsProbabilityMeasure 𝒰 := ⟨by simp [Real.volume_Ioo]⟩

/-- Law of the common uniforms used for every boundary tilt in the manuscript. -/
@[expose] noncomputable def uniformInputMeasure : Measure (InputSite → ℝ) :=
  Measure.infinitePi (fun _ : InputSite => 𝒰)

instance : IsProbabilityMeasure uniformInputMeasure := by unfold uniformInputMeasure; infer_instance

/-- All boundary levels and all bulk levels belong to the sampling interval on one event. -/
theorem ae_inputLevels : ∀ᵐ ω ∂uniformInputMeasure, ∀ s, ω s ∈ Ioo (0 : ℝ) 1 := by
  apply ae_all_iff.mpr
  intro s
  exact (measurePreserving_eval_infinitePi (fun _ : InputSite => 𝒰) s).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Ioo)

/-- The map applied separately to each input coordinate in `eq:boundary-quantile-coupling`. -/
@[expose] noncomputable def boundaryQuantile (α β : Measure ℝ) : InputSite → ℝ → ℝ
  | .bottom _ => lowerQuantile α
  | .left _ => lowerQuantile β
  | .bulk _ _ => id

/-- The sampled boundary increments and the shared bulk uniforms for laws `α`, `β`. -/
@[expose] noncomputable def boundaryQuantileEnvironment (α β : Measure ℝ)
    (ω : InputSite → ℝ) (s : InputSite) : ℝ := boundaryQuantile α β s (ω s)

/-- In the common-uniform coupling, the two sampled boundary sequences and the shared
bulk uniforms have exactly their prescribed joint product law. -/
theorem measurePreserving_boundaryQuantileEnvironment (α β : Measure ℝ)
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    MeasurePreserving (boundaryQuantileEnvironment α β) uniformInputMeasure (inputMeasure α β) := by
  have hm (s : InputSite) : Measurable (boundaryQuantile α β s) := by
    cases s with
    | bottom _ => exact measurable_lowerQuantile α
    | left _ => exact measurable_lowerQuantile β
    | bulk _ _ => exact measurable_id
  refine ⟨Measurable.of_eval (fun s => (hm s).comp (measurable_pi_apply s)), ?_⟩
  unfold uniformInputMeasure boundaryQuantileEnvironment inputMeasure
  rw [Measure.infinitePi_map_pi _ hm]
  congr 1
  funext s
  cases s with
  | bottom _ => exact map_lowerQuantile α
  | left _ => exact map_lowerQuantile β
  | bulk _ _ => exact Measure.map_id

end LatticeGrowth
