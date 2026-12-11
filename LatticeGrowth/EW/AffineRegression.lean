module

public import LatticeGrowth.Model.Update
public import Mathlib.Probability.Moments.Variance

/-! # Affine regression of a boundary increment on the gap

Assumption `AR` is an equality of conditional expectations under the product
boundary law. Disintegration and the lower-quantile law identify its conditional
mean with the uniform average of any supported update.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter

namespace LatticeGrowth

/-- The coefficient of the horizontal increment in `eq:EW-p`. -/
@[expose] noncomputable def ewSlope (μ ν : Measure ℝ) : ℝ :=
  Var[id; μ] / (Var[id; μ] + Var[id; ν])

/-- The conditional expectation in `eq:EW-affine-regression`, on the joint law of
the two independent boundary increments. -/
@[expose] def AffineRegression (μ ν : Measure ℝ) : Prop :=
  let V := fun p : ℝ × ℝ => p.1 - p.2
  (μ.prod ν)[Prod.fst | MeasurableSpace.comap V inferInstance] =ᵐ[μ.prod ν]
    fun p => (∫ x, x ∂μ) + ewSlope μ ν * (V p - ∫ z, z ∂gapLaw μ ν)

variable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The mean gap is the difference of the mean boundary increments (`sec:EW`). -/
theorem integral_gapLaw (hμ : Integrable id μ) (hν : Integrable id ν) :
    (∫ z, z ∂gapLaw μ ν) = (∫ x, x ∂μ) - ∫ y, y ∂ν := by
  have hx : HasLaw Prod.fst μ (μ.prod ν) := measurePreserving_fst.hasLaw
  have hy : HasLaw Prod.snd ν (μ.prod ν) := measurePreserving_snd.hasLaw
  have hg : HasLaw (fun p : ℝ × ℝ => p.1-p.2) (gapLaw μ ν) (μ.prod ν) :=
    ⟨(measurable_fst.sub measurable_snd).aemeasurable, rfl⟩
  rw [← hg.integral_eq, integral_sub (hx.integrable hμ) (hy.integrable hν), hx.integral_eq,
    hy.integral_eq]

/-- The variance of the difference of the independent boundary increments
is the sum of their variances (`eq:EW-p`). -/
theorem variance_gapLaw (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    Var[id; gapLaw μ ν] = Var[id; μ] + Var[id; ν] := by
  have hx : HasLaw Prod.fst μ (μ.prod ν) := measurePreserving_fst.hasLaw
  have hy : HasLaw Prod.snd ν (μ.prod ν) := measurePreserving_snd.hasLaw
  have hg : HasLaw (fun p : ℝ × ℝ => p.1-p.2) (gapLaw μ ν) (μ.prod ν) :=
    ⟨(measurable_fst.sub measurable_snd).aemeasurable, rfl⟩
  have hi : IndepFun Prod.fst Prod.snd (μ.prod ν) := indepFun_prod measurable_id measurable_id
  rw [← hg.variance_eq, variance_fun_sub (hx.memLp hμ) (hy.memLp hν),
    hi.covariance_eq_zero (hx.memLp hμ) (hy.memLp hν), hx.variance_eq, hy.variance_eq]
  ring

namespace ConditionalUpdate

variable {μ ν} (D : ConditionalUpdate μ ν)

local notation "𝒰" => (volume.restrict (Ioo (0 : ℝ) 1))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Uniform averaging at a fixed gap integrates the horizontal increment against
the selected conditional law (`eq:EW-averaged-update`). -/
theorem integral_theta_eq_kernel (v : ℝ) :
    (∫ u, D.theta u v ∂𝒰) = ∫ x, x ∂D.kernel v := by
  have h : HasLaw (fun u => D.theta u v) (D.kernel v) 𝒰 :=
    ⟨(measurable_lowerQuantile (D.kernel v)).aemeasurable, map_lowerQuantile (D.kernel v)⟩
  exact h.integral_eq

/-- Assumption `AR` is equivalent to the affine formula for the averaged update
on almost every gap. This form is independent of the chosen version of the kernel. -/
theorem affineRegression_iff_ae_integral_theta (hμ : Integrable id μ) :
    AffineRegression μ ν ↔ ∀ᵐ v ∂gapLaw μ ν,
      (∫ u, D.theta u v ∂𝒰) = (∫ x, x ∂μ) + ewSlope μ ν * (v - ∫ z, z ∂gapLaw μ ν) := by
  let V (p : ℝ × ℝ) := p.1-p.2
  let P := μ.prod ν
  let c (v : ℝ) := (∫ x, x ∂μ) + ewSlope μ ν * (v - ∫ z, z ∂gapLaw μ ν)
  let K := condDistrib Prod.fst V P
  have hV : Measurable V := measurable_fst.sub measurable_snd
  have hx : HasLaw Prod.fst μ P := measurePreserving_fst.hasLaw
  have hcond := condExp_ae_eq_integral_condDistrib' hV (hx.integrable hμ)
  change P[Prod.fst | MeasurableSpace.comap V inferInstance] =ᵐ[P]
    fun p => ∫ x, x ∂K (V p) at hcond
  have heq : D.kernel =ᵐ[gapLaw μ ν] K := D.disintegrates.ae_eq isGapKernel_condDistrib
  have hK : Measurable (fun v => ∫ x, x ∂K v) :=
    (stronglyMeasurable_id.integral_kernel (κ := K)).measurable
  have hc : Measurable c := measurable_const.add (measurable_const.mul (measurable_id.sub_const _))
  have hmap := ae_map_iff (μ := P) (p := fun v => (∫ x, x ∂K v) = c v) hV.aemeasurable
    (measurableSet_eq_fun hK hc)
  change (∀ᵐ v ∂gapLaw μ ν, (∫ x, x ∂K v) = c v) ↔
    (fun p => ∫ x, x ∂K (V p)) =ᵐ[P] (fun p => c (V p)) at hmap
  change (P[Prod.fst | MeasurableSpace.comap V inferInstance] =ᵐ[P] (fun p => c (V p))) ↔ _
  constructor
  · intro h
    filter_upwards [hmap.mpr (hcond.symm.trans h), heq] with v hv hKv
    rwa [D.integral_theta_eq_kernel, hKv]
  · intro h
    apply hcond.trans (hmap.mp ?_)
    filter_upwards [h, heq] with v hv hKv
    rwa [D.integral_theta_eq_kernel, hKv] at hv

/-- Formula `eq:EW-averaged-update` for the variance recursion. -/
theorem ae_integral_theta_of_affineRegression (hμ : MemLp id 2 μ) (hAR : AffineRegression μ ν) :
    ∀ᵐ v ∂gapLaw μ ν, (∫ u, D.theta u v ∂𝒰) =
      (∫ x, x ∂μ) + ewSlope μ ν * (v - ∫ z, z ∂gapLaw μ ν) :=
  (D.affineRegression_iff_ae_integral_theta (hμ.integrable (by norm_num))).mp hAR

end ConditionalUpdate
end LatticeGrowth
