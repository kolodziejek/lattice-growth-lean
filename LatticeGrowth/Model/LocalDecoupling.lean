module

public import LatticeGrowth.Model.Update

/-!
# When the one-cell update fixes its inputs

The local criterion for `prop:decoupling-characterization` is an equality on the common
input space. A measurable factor of the gap produces a deterministic conditional kernel.
Conversely, an almost surely Dirac conditional law forces every interior conditional
quantile to return the sampled horizontal increment.
-/

public section

open Set Filter MeasureTheory ProbabilityTheory

namespace LatticeGrowth.ConditionalUpdate

local notation "𝒰" => (volume.restrict (Ioo (0 : ℝ) 1))
local instance : IsProbabilityMeasure 𝒰 := ⟨by simp [Real.volume_Ioo]⟩

variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)

/-- Under the shared incoming edges and an independent uniform, one cell fixes its
incoming horizontal edge. The vertical edge follows by gap conservation. -/
@[expose] def FixesIndependentCell : Prop :=
  ∀ᵐ p ∂(𝒰).prod (μ.prod ν), D.theta p.1 (p.2.1 - p.2.2) = p.2.1

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Selecting a single level on a full set of good levels gives a measurable function of
the gap, as required in `prop:decoupling-characterization`(ii). -/
theorem exists_factor_of_fixesIndependentCell (h : D.FixesIndependentCell) :
    ∃ g : ℝ → ℝ, Measurable g ∧ ∀ᵐ p ∂μ.prod ν, p.1 = g (p.1 - p.2) := by
  obtain ⟨u, hu⟩ := (Measure.ae_ae_of_ae_prod h).exists
  exact ⟨D.theta u, D.measurable_theta.comp (measurable_const.prodMk measurable_id),
    hu.mono fun _ hp => hp.symm⟩

/-- If the horizontal input is a measurable function of the gap, the selected conditional
law equals the corresponding Dirac kernel on a common full set of gaps. -/
theorem ae_kernel_eq_dirac_of_factor {g : ℝ → ℝ} (hg : Measurable g)
    (h : ∀ᵐ p ∂μ.prod ν, p.1 = g (p.1 - p.2)) :
    ∀ᵐ v ∂gapLaw μ ν, D.kernel v = Measure.dirac (g v) := by
  have hK : IsGapKernel μ ν (Kernel.deterministic g hg) := by
    rw [IsGapKernel, Measure.compProd_deterministic, gapLaw,
      Measure.map_map (g := fun a => (a, g a)) (f := fun p : ℝ × ℝ => p.1 - p.2)
        (measurable_id.prodMk hg) (measurable_fst.sub measurable_snd)]
    apply Measure.map_congr
    filter_upwards [h] with p hp
    exact Prod.ext rfl hp
  filter_upwards [D.disintegrates.ae_eq hK] with v hv
  simpa [Kernel.deterministic_apply] using hv

/-- An almost surely Dirac gap kernel fixes the common input sample, including when
the boundary laws have atoms. -/
theorem fixesIndependentCell_of_ae_dirac
    (hd : ∀ᵐ v ∂gapLaw μ ν, ∃ a : ℝ, D.kernel v = Measure.dirac a) :
    D.FixesIndependentCell := by
  let V : ℝ × ℝ → ℝ := fun p => p.1 - p.2
  have hV : Measurable V := measurable_fst.sub measurable_snd
  have htheta : Measurable (fun p : ℝ × (ℝ × ℝ) => D.theta p.1 (V p.2)) :=
    D.measurable_theta.comp (measurable_fst.prodMk (hV.comp measurable_snd))
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun htheta
    (measurable_fst.comp measurable_snd))).mpr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
  let E : Set (ℝ × ℝ) := {q | D.theta u q.1 = q.2}
  have hE : MeasurableSet E := measurableSet_eq_fun
    (D.measurable_theta.comp (measurable_const.prodMk measurable_fst)) measurable_snd
  have hfull : ∀ᵐ q ∂(gapLaw μ ν ⊗ₘ D.kernel), q ∈ E := by
    apply Measure.ae_compProd_of_ae_ae hE
    filter_upwards [hd] with v hv
    obtain ⟨a, ha⟩ := hv
    change ∀ᵐ x ∂D.kernel v, lowerQuantile (D.kernel v) u = x
    simp [ha, lowerQuantile_dirac a hu]
  rw [← D.disintegrates] at hfull
  exact (ae_map_iff (hV.prodMk measurable_fst).aemeasurable hE).mp hfull

/-- The factor-through-the-gap criterion of `prop:decoupling-characterization` at one cell. -/
theorem fixesIndependentCell_iff_exists_factor :
    D.FixesIndependentCell ↔
      ∃ g : ℝ → ℝ, Measurable g ∧ ∀ᵐ p ∂μ.prod ν, p.1 = g (p.1 - p.2) := by
  refine ⟨D.exists_factor_of_fixesIndependentCell, ?_⟩
  rintro ⟨g, hg, h⟩
  exact D.fixesIndependentCell_of_ae_dirac ((D.ae_kernel_eq_dirac_of_factor hg h).mono
    fun v hv => ⟨g v, hv⟩)

/-- The almost-sure conditional point-mass criterion of
`prop:decoupling-characterization` at one cell. -/
theorem fixesIndependentCell_iff_ae_dirac :
    D.FixesIndependentCell ↔ ∀ᵐ v ∂gapLaw μ ν, ∃ a : ℝ, D.kernel v = Measure.dirac a := by
  refine ⟨?_, D.fixesIndependentCell_of_ae_dirac⟩
  intro h
  obtain ⟨g, hg, h⟩ := D.exists_factor_of_fixesIndependentCell h
  exact (D.ae_kernel_eq_dirac_of_factor hg h).mono fun v hv => ⟨g v, hv⟩

end LatticeGrowth.ConditionalUpdate
