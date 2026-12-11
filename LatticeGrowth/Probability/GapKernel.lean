module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Measure.Support
public import LatticeGrowth.Probability.GapSupport

/-! # The conditional law of a horizontal increment given the gap -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped MeasureTheory ProbabilityTheory

namespace LatticeGrowth

/-- Law of the gap of two independent boundary increments, as in `eq:sigma-v`. -/
@[expose] noncomputable def gapLaw (μ ν : Measure ℝ) : Measure ℝ :=
  (μ.prod ν).map (fun p : ℝ × ℝ => p.1 - p.2)

theorem gapLaw_eq_map (μ ν : Measure ℝ) :
    gapLaw μ ν = (μ.prod ν).map (fun p : ℝ × ℝ => p.1 - p.2) := rfl

instance (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (gapLaw μ ν) := by
  unfold gapLaw
  infer_instance

/-- A scalar disintegration in `eq:sigma-v`. Its pair of output coordinates is
`(x, x-v)` on the fiber above `v`. The joint law determines this kernel a.e. -/
@[expose] def IsGapKernel (μ ν : Measure ℝ) (K : Kernel ℝ ℝ) : Prop :=
  (μ.prod ν).map (fun p : ℝ × ℝ => (p.1 - p.2, p.1)) = gapLaw μ ν ⊗ₘ K

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {K L : Kernel ℝ ℝ}

/-- The regular conditional distribution supplies a scalar gap disintegration. -/
theorem isGapKernel_condDistrib :
    IsGapKernel μ ν (condDistrib Prod.fst (fun p : ℝ × ℝ => p.1 - p.2) (μ.prod ν)) :=
  (compProd_map_condDistrib (measurable_fst.sub measurable_snd).aemeasurable
    measurable_fst.aemeasurable).symm

/-- Two versions agree as measures on a single full set of gaps. -/
theorem IsGapKernel.ae_eq [IsFiniteKernel K] [IsFiniteKernel L]
    (hK : IsGapKernel μ ν K) (hL : IsGapKernel μ ν L) :
    K =ᵐ[gapLaw μ ν] L := by
  have hgap : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
  exact (condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hgap measurable_fst hK).symm.trans
    (condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hgap measurable_fst hL)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Recover the product law of both increments from the scalar disintegration by
reconstructing the second coordinate as in `eq:G12_diff`. -/
theorem IsGapKernel.map_reconstruct (hK : IsGapKernel μ ν K) :
    (gapLaw μ ν ⊗ₘ K).map (fun p : ℝ × ℝ => (p.2, p.2 - p.1)) = μ.prod ν := by
  rw [← hK, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

/-- Above almost every gap, a conditional horizontal increment and the reconstructed
vertical increment lie in their prescribed supports (`eq:sigma-v`). -/
theorem IsGapKernel.ae_fiber [IsMarkovKernel K] (hK : IsGapKernel μ ν K) :
    ∀ᵐ v ∂gapLaw μ ν, ∀ᵐ x ∂K v, x ∈ μ.support ∧ x - v ∈ ν.support := by
  let G : Set (ℝ × ℝ) := {p | p.2 ∈ μ.support ∧ p.2 - p.1 ∈ ν.support}
  have hG : MeasurableSet G :=
    (μ.isClosed_support.measurableSet.preimage measurable_snd).inter
      (ν.isClosed_support.measurableSet.preimage (measurable_snd.sub measurable_fst))
  apply Measure.ae_ae_of_ae_compProd (p := fun p => p ∈ G)
  rw [← hK]
  apply (ae_map_iff (measurable_fst.sub measurable_snd |>.prodMk measurable_fst |>.aemeasurable)
    hG).2
  have hfst : ∀ᵐ p ∂μ.prod ν, p.1 ∈ μ.support :=
    Measure.quasiMeasurePreserving_fst.ae μ.support_mem_ae
  have hsnd : ∀ᵐ p ∂μ.prod ν, p.2 ∈ ν.support :=
    Measure.quasiMeasurePreserving_snd.ae ν.support_mem_ae
  filter_upwards [hfst, hsnd] with p hx hy
  exact ⟨hx, by simpa using hy⟩

/-- A version of the gap disintegration supported on *every* attainable fiber
(`eq:sigma-v`). On a Borel null set we use a Dirac mass at a measurable selector. -/
theorem exists_supported_gapKernel (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    ∃ K : Kernel ℝ ℝ, IsMarkovKernel K ∧ IsGapKernel μ ν K ∧
      ∀ v ∈ gapSet μ.support ν.support, ∀ᵐ x ∂K v, x ∈ μ.support ∧ x - v ∈ ν.support := by
  classical
  let K := condDistrib Prod.fst (fun p : ℝ × ℝ => p.1 - p.2) (μ.prod ν)
  have hK : IsGapKernel μ ν K := isGapKernel_condDistrib
  obtain ⟨f, hf, hsel⟩ := exists_measurable_gapSelector μ.isClosed_support ν.isClosed_support
  obtain ⟨bad, hsub, hbad, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hK.ae_fiber)
  let K' := Kernel.piecewise hbad (Kernel.deterministic f hf) K
  refine ⟨K', inferInstanceAs (IsMarkovKernel (Kernel.piecewise hbad _ K)), ?_, ?_⟩
  · have heq : K =ᵐ[gapLaw μ ν] K' := by
      filter_upwards [show badᶜ ∈ ae (gapLaw μ ν) from compl_mem_ae_iff.mpr hnull] with v hv
      simp [K', Kernel.piecewise_apply, show v ∉ bad from hv]
    exact hK.trans (Measure.compProd_congr heq)
  · intro v hv
    by_cases h : v ∈ bad
    · simpa [K', Kernel.piecewise_apply, h, Kernel.deterministic_apply] using hsel v hv
    · have hgood : ∀ᵐ x ∂K v, x ∈ μ.support ∧ x-v ∈ ν.support :=
        by_contra fun hn => h (hsub hn)
      simpa [K', Kernel.piecewise_apply, h] using hgood

end LatticeGrowth
