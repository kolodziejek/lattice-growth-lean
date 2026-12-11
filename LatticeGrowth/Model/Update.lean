module

public import LatticeGrowth.Height
public import LatticeGrowth.Probability.GapLawSupport
public import LatticeGrowth.Probability.Quantile
public import Mathlib.Probability.HasLaw

/-!
# The conditional-quantile update

An update keeps its chosen conditional kernel, with a witness of support on every
attainable gap. The lower quantile supplies a single rule for both the random resampling
identity and the deterministic lattice recursion.
-/

public section

open Set Filter MeasureTheory ProbabilityTheory

namespace LatticeGrowth

/-- A version of the scalar conditional law in `eq:sigma-v`, including its values
at exceptional attainable gaps. -/
structure ConditionalUpdate (μ ν : Measure ℝ) where
  kernel : Kernel ℝ ℝ
  markov : IsMarkovKernel kernel
  disintegrates : IsGapKernel μ ν kernel
  fiber : ∀ v ∈ gapSet μ.support ν.support, ∀ᵐ x ∂kernel v, x ∈ μ.support ∧ x - v ∈ ν.support

attribute [instance] ConditionalUpdate.markov

namespace ConditionalUpdate

/-- Every pair of real boundary probability laws admits a supported update. -/
theorem nonempty (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Nonempty (ConditionalUpdate μ ν) := by
  obtain ⟨K, hM, hK, hf⟩ := exists_supported_gapKernel μ ν
  exact ⟨⟨K, hM, hK, hf⟩⟩

variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)

/-- First conditional quantile in `eq:theta-def`. -/
@[expose] noncomputable def theta (u v : ℝ) : ℝ := lowerQuantile (D.kernel v) u

/-- Both coordinates of the update `eq:G12_diff`. The inputs are (uniform, gap). -/
@[expose] noncomputable def pair (p : ℝ × ℝ) : ℝ × ℝ := localPair (D.theta p.1) p.2

/-- The field in `def:field` evaluated on boundary increments and uniform levels
on a common sample space. Coordinate `U i j` drives cell `(i+1, j+1)`. -/
@[expose] noncomputable def heightField {Ω : Type*} (X Y : ℕ → Ω → ℝ)
    (U : ℕ → ℕ → Ω → ℝ) (ω : Ω) : ℕ → ℕ → ℝ :=
  height (fun i => X i ω) (fun j => Y j ω) (fun i j => D.theta (U i j ω))

theorem measurable_theta : Measurable (fun p : ℝ × ℝ => D.theta p.1 p.2) :=
  measurable_kernelLowerQuantile D.kernel

theorem measurable_pair : Measurable D.pair :=
  D.measurable_theta.prodMk (D.measurable_theta.sub measurable_snd)

/-- The two outputs are the lower quantiles of the respective conditional marginals,
also at CDF jumps (`def:theta`, `eq:G12_diff`). -/
theorem pair_eq_quantiles {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (v : ℝ) :
    D.pair (u,v) = (lowerQuantile (D.kernel v) u,
      lowerQuantile ((D.kernel v).map (fun x => x-v)) u) := by
  rw [lowerQuantile_map_sub_const _ _ hu]
  rfl

/-- Pointwise support of both output increments, including at a null gap
(`eq:update-supports`). -/
theorem pair_mem_supports {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ gapSet μ.support ν.support) :
    (D.pair (u,v)).1 ∈ μ.support ∧ (D.pair (u,v)).2 ∈ ν.support := by
  let F : Set ℝ := {x | x ∈ μ.support ∧ x-v ∈ ν.support}
  have hclosed : IsClosed F := μ.isClosed_support.inter
    (ν.isClosed_support.preimage (continuous_id.sub continuous_const))
  exact lowerQuantile_mem_of_isClosed (D.kernel v) hclosed (D.fiber v hv) hu

/-- The selected update supplies the support invariant required by the deterministic
field of `def:field` for every admissible array of uniform levels. -/
theorem preservesEdges (U : ℕ → ℕ → ℝ) (hU : ∀ i j, U i j ∈ Ioo (0 : ℝ) 1) :
    PreservesEdges (fun i j => D.theta (U i j)) μ.support ν.support := by
  intro i j x y hx hy
  apply D.pair_mem_supports (hU i j)
  rw [gapSet_eq_image_sub]
  exact ⟨(x,y), ⟨hx,hy⟩, rfl⟩

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Joint law of the gap and the resampled first coordinate. Conditioning on the gap
reduces this to inverse-transform sampling for the chosen conditional measure. -/
theorem map_gap_theta :
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod (gapLaw μ ν)).map
      (fun p => (p.2, D.theta p.1 p.2)) = gapLaw μ ν ⊗ₘ D.kernel := by
  let σ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  change (σ.prod _).map _ = _
  have hm := measurable_snd.prodMk D.measurable_theta
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), Measure.compProd_apply hs]
  apply lintegral_congr
  intro v
  have slice : Measurable (fun u => D.theta u v) := measurable_lowerQuantile (D.kernel v)
  have h := congrArg (fun m : Measure ℝ => m (Prod.mk v ⁻¹' s)) (map_lowerQuantile (D.kernel v))
  change σ.map (fun u => D.theta u v) (Prod.mk v ⁻¹' s) = _ at h
  rw [Measure.map_apply slice (measurable_prodMk_left hs)] at h
  exact h

/-- Independence preservation, Proposition `prop:resampling`(i). -/
theorem map_pair :
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod (gapLaw μ ν)).map D.pair = μ.prod ν := by
  let recover : ℝ × ℝ → ℝ × ℝ := fun q => (q.2, q.2 - q.1)
  have hr : Measurable recover := measurable_snd.prodMk (measurable_snd.sub measurable_fst)
  calc
    _ = (((volume.restrict (Ioo (0 : ℝ) 1)).prod (gapLaw μ ν)).map
        (fun p => (p.2, D.theta p.1 p.2))).map recover :=
      (Measure.map_map hr (measurable_snd.prodMk D.measurable_theta)).symm
    _ = _ := by rw [D.map_gap_theta]; exact D.disintegrates.map_reconstruct

/-- Proposition `prop:resampling`(i) on any probability space carrying independent
inputs with the prescribed uniform and gap laws. -/
theorem hasLaw_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℝ} (hU : HasLaw U (volume.restrict (Ioo (0 : ℝ) 1)) P)
    (hV : HasLaw V (gapLaw μ ν) P) (hUV : IndepFun U V P) :
    HasLaw (fun ω => D.pair (U ω, V ω)) (μ.prod ν) P := by
  have h : HasLaw D.pair (μ.prod ν) ((volume.restrict (Ioo (0 : ℝ) 1)).prod (gapLaw μ ν)) :=
    ⟨D.measurable_pair.aemeasurable, D.map_pair⟩
  exact h.comp (hUV.hasLaw_prod hU hV)

/-- The corner-replacement step of `prop:down-right`. A fresh uniform resamples an
independent pair of input increments and preserves the product law of the two edges. -/
theorem measurePreserving_cell :
    MeasurePreserving (fun p : ℝ × (ℝ × ℝ) => D.pair (p.1, p.2.1 - p.2.2))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (μ.prod ν)) (μ.prod ν) := by
  have gap : MeasurePreserving (fun p : ℝ × ℝ => p.1 - p.2) (μ.prod ν) (gapLaw μ ν) :=
    ⟨measurable_fst.sub measurable_snd, (gapLaw_eq_map μ ν).symm⟩
  have update : MeasurePreserving D.pair
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (gapLaw μ ν)) (μ.prod ν) :=
    ⟨D.measurable_pair, D.map_pair⟩
  exact update.comp ((MeasurePreserving.id _).prod gap)

/-- Keeping an arbitrary independent remainder (other edges and unused uniforms)
through one corner replacement preserves its joint law with the updated edges. -/
theorem measurePreserving_cell_with_remainder {R : Type*} [MeasurableSpace R]
    (η : Measure R) [SFinite η] :
    MeasurePreserving (fun p : (ℝ × (ℝ × ℝ)) × R =>
      (D.pair (p.1.1, p.1.2.1 - p.1.2.2), p.2))
      (((volume.restrict (Ioo (0 : ℝ) 1)).prod (μ.prod ν)).prod η) ((μ.prod ν).prod η) :=
  D.measurePreserving_cell.prod (MeasurePreserving.id η)

/-- Conditional measures agree on one full set of gaps, simultaneously at all levels. -/
theorem ae_theta_eq (E : ConditionalUpdate μ ν) :
    ∀ᵐ v ∂gapLaw μ ν, ∀ u, D.theta u v = E.theta u v := by
  filter_upwards [D.disintegrates.ae_eq E.disintegrates] with v hv u
  exact congrArg (fun η => lowerQuantile η u) hv

/-- Two continuous conditional-quantile versions agree at every attainable gap,
including the exceptional fibers in `eq:sigma-v`. -/
theorem theta_eqOn_of_continuousOn (E : ConditionalUpdate μ ν) (u : ℝ)
    (hD : ContinuousOn (D.theta u) (gapSet μ.support ν.support))
    (hE : ContinuousOn (E.theta u) (gapSet μ.support ν.support)) :
    EqOn (D.theta u) (E.theta u) (gapSet μ.support ν.support) := by
  let S := gapSet μ.support ν.support
  let good := {v ∈ S | D.theta u v = E.theta u v}
  have hgood : good ∈ ae (gapLaw μ ν) :=
    Filter.inter_mem (gapSet_mem_ae_gapLaw μ ν) ((D.ae_theta_eq E).mono (fun _ hv => hv u))
  have hdense : S ⊆ closure good := (gapSet_subset_support_gapLaw μ ν).trans
    (Measure.support_subset_of_isClosed isClosed_closure (Filter.mem_of_superset hgood subset_closure))
  exact Set.EqOn.of_subset_closure (s := good) (fun _ hx => hx.2) hD hE (fun _ hx => hx.1) hdense

end ConditionalUpdate
end LatticeGrowth
