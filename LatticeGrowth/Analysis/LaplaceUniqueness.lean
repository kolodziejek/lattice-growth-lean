module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local bilateral and one-sided Laplace transform uniqueness

This module proves local uniqueness of moment-generating / bilateral Laplace transforms for
measures on `ℝ` without requiring global MGF equality:
1. `eq_of_mgf_eventuallyEq_zero`: if `μ₁, μ₂` are finite measures on `ℝ` with
   `0 ∈ interior (integrableExpSet id μ₁ ∩ integrableExpSet id μ₂)` and
   `mgf id μ₁ =ᶠ[𝓝 0] mgf id μ₂`, then `μ₁ = μ₂`.
2. `eq_of_mgf_eventuallyEq_of_mem_interior`: shifted/damped version at any interior point `t₀`
   (without assuming finiteness of `μ₁, μ₂` at `0`).
3. `eq_of_laplace_eventuallyEq_pos`: one-sided Laplace transform uniqueness on `[0, ∞)` at any
   `t₀ > 0` for finite measures supported on `[0, ∞)`.

Used in both `EW/Regression.lean` (`prop:EW-affine-regression`) and
`Probability/GammaCharacterization.lean` (`prop:cumulant-dichotomy`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped Topology ENNReal

namespace LatticeGrowth

private theorem complexMGF_id_mul_I_eq_charFun (μ : Measure ℝ) (t : ℝ) :
    complexMGF id μ ((t : ℂ) * I) = charFun μ t := by
  rw [complexMGF, charFun_apply_real]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [id_eq]
  congr 1
  ring

/-- Local bilateral Laplace uniqueness at zero: if two finite measures `μ₁, μ₂` on `ℝ` have `0`
in the interior of their common exponential-moment domain and their MGFs agree on a neighborhood
of `0`, then `μ₁ = μ₂`. -/
theorem eq_of_mgf_eventuallyEq_zero {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet id μ₁ ∩ integrableExpSet id μ₂))
    (heq : mgf id μ₁ =ᶠ[𝓝 (0 : ℝ)] mgf id μ₂) :
    μ₁ = μ₂ := by
  let U : Set ℝ := interior (integrableExpSet id μ₁ ∩ integrableExpSet id μ₂)
  let S : Set ℂ := {z : ℂ | z.re ∈ U}
  have hU_sub1 : U ⊆ interior (integrableExpSet id μ₁) :=
    interior_mono Set.inter_subset_left
  have hU_sub2 : U ⊆ interior (integrableExpSet id μ₂) :=
    interior_mono Set.inter_subset_right
  have hU_conv : Convex ℝ U :=
    (convex_integrableExpSet.inter convex_integrableExpSet).interior
  have hS_pre : IsPreconnected S :=
    (hU_conv.linear_preimage Complex.reLm).isPreconnected
  have hA1 : AnalyticOnNhd ℂ (complexMGF id μ₁) S :=
    analyticOnNhd_complexMGF.mono fun z hz => hU_sub1 hz
  have hA2 : AnalyticOnNhd ℂ (complexMGF id μ₂) S :=
    analyticOnNhd_complexMGF.mono fun z hz => hU_sub2 hz
  -- Real agreement near `0` yields a sequence in `𝓝[≠] (0 : ℂ)` where the complex MGFs agree.
  obtain ⟨δ, hδ_pos, hδ_eq⟩ := Metric.eventually_nhds_iff.mp heq
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), complexMGF id μ₁ z = complexMGF id μ₂ z := by
    rw [frequently_iff_seq_forall]
    refine ⟨fun n : ℕ => ((δ / ((n : ℝ) + 2) : ℝ) : ℂ), ?_, fun n => ?_⟩
    · rw [tendsto_nhdsWithin_iff]
      constructor
      · have hr : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [Function.comp_def, ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr
      · refine Filter.Eventually.of_forall fun n => ?_
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ofReal_eq_zero]
        exact (div_pos hδ_pos (by positivity)).ne'
    · have hdist : dist (δ / ((n : ℝ) + 2)) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hδ_pos (by positivity))]
        exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hδ_pos, Nat.cast_nonneg (α := ℝ) n])
      rw [complexMGF_ofReal, complexMGF_ofReal, hδ_eq hdist]
  have hEqOn : Set.EqOn (complexMGF id μ₁) (complexMGF id μ₂) S :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hA1 hA2 hS_pre (z₀ := (0 : ℂ))
      (by show (0 : ℂ).re ∈ U; simpa only [zero_re] using h0) hfreq
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have ht_mem : ((t : ℂ) * I) ∈ S := by
    simp only [S, Set.mem_ofPred_eq, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
      zero_mul, sub_self]
    exact h0
  rw [← complexMGF_id_mul_I_eq_charFun μ₁ t, ← complexMGF_id_mul_I_eq_charFun μ₂ t]
  exact hEqOn ht_mem

/-- Local bilateral Laplace uniqueness at any interior point `t₀`: if `t₀` lies in the interior
of `integrableExpSet id μ₁ ∩ integrableExpSet id μ₂` and `mgf id μ₁ =ᶠ[𝓝 t₀] mgf id μ₂`,
then `μ₁ = μ₂`. -/
theorem eq_of_mgf_eventuallyEq_of_mem_interior {μ₁ μ₂ : Measure ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ interior (integrableExpSet id μ₁ ∩ integrableExpSet id μ₂))
    (heq : mgf id μ₁ =ᶠ[𝓝 t₀] mgf id μ₂) :
    μ₁ = μ₂ := by
  let w : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (t₀ * x))
  let winv : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(t₀ * x)))
  let η₁ : Measure ℝ := μ₁.withDensity w
  let η₂ : Measure ℝ := μ₂.withDensity w
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hwinv_meas : Measurable winv :=
    ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp ((measurable_const.mul measurable_id).neg))
  have hmem_t₀ : t₀ ∈ integrableExpSet id μ₁ ∩ integrableExpSet id μ₂ := interior_subset ht₀
  have hfin1 : IsFiniteMeasure η₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)).mp
      hmem_t₀.1.hasFiniteIntegral
  have hfin2 : IsFiniteMeasure η₂ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)).mp
      hmem_t₀.2.hasFiniteIntegral
  have hshift_int : ∀ (μ : Measure ℝ) (t : ℝ),
      t ∈ integrableExpSet id (μ.withDensity w) ↔ (t + t₀) ∈ integrableExpSet id μ := by
    intro μ t
    simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
    rw [integrable_withDensity_iff hw_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hfun : (fun x => Real.exp (t * x) * (w x).toReal) = fun x => Real.exp ((t + t₀) * x) := by
      funext x
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add]
      congr 1; ring
    rw [hfun]
  have hshift_mgf : ∀ (μ : Measure ℝ) (t : ℝ),
      mgf id (μ.withDensity w) t = mgf id μ (t + t₀) := by
    intro μ t
    simp only [mgf, id_eq]
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add]
    congr 1; ring
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet id η₁ ∩ integrableExpSet id η₂) := by
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior t₀ ht₀
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨δ, hδ_pos, fun t ht => ?_⟩
    have ht_add : t + t₀ ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
      simpa using ht
    have hmem := interior_subset (hball ht_add)
    exact ⟨(hshift_int μ₁ t).mpr hmem.1, (hshift_int μ₂ t).mpr hmem.2⟩
  have heq_η : mgf id η₁ =ᶠ[𝓝 (0 : ℝ)] mgf id η₂ := by
    have hcont : Tendsto (fun t : ℝ => t + t₀) (𝓝 0) (𝓝 t₀) := by
      simpa only [zero_add] using (show Continuous (fun t : ℝ => t + t₀) by fun_prop).tendsto 0
    filter_upwards [hcont.eventually heq] with t ht
    rw [hshift_mgf μ₁ t, hshift_mgf μ₂ t]
    exact ht
  have hη_eq : η₁ = η₂ := eq_of_mgf_eventuallyEq_zero h0_mem heq_η
  -- Cancel the strictly positive density `w` by multiplying by `winv`.
  have hcancel (μ : Measure ℝ) : (μ.withDensity w).withDensity winv = μ := by
    rw [← withDensity_mul _ hw_meas hwinv_meas]
    have h1 : w * winv = (1 : ℝ → ℝ≥0∞) := by
      funext x
      simp only [Pi.mul_apply, Pi.one_apply, w, winv]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        ENNReal.ofReal_one]
    rw [h1, withDensity_one]
  calc
    μ₁ = η₁.withDensity winv := (hcancel μ₁).symm
    _ = η₂.withDensity winv := congrArg (fun m => m.withDensity winv) hη_eq
    _ = μ₂ := hcancel μ₂

/-- Local one-sided Laplace transform uniqueness for finite measures supported on `[0, ∞)`:
if `μ₁ (Iio 0) = 0`, `μ₂ (Iio 0) = 0`, and their Laplace transforms `t ↦ ∫ exp (-t x) dμᵢ` agree
on a neighborhood of some `t₀ > 0`, then `μ₁ = μ₂`. -/
theorem eq_of_laplace_eventuallyEq_pos {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hsupp₁ : μ₁ (Iio 0) = 0) (hsupp₂ : μ₂ (Iio 0) = 0)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (heq : (fun t : ℝ => ∫ x, Real.exp (-t * x) ∂μ₁) =ᶠ[𝓝 t₀]
      (fun t : ℝ => ∫ x, Real.exp (-t * x) ∂μ₂)) :
    μ₁ = μ₂ := by
  have hIio_sub : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ (Iio 0) = 0 →
      Iio (0 : ℝ) ⊆ integrableExpSet id μ := by
    intro μ _ hsupp s hs
    simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
    have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
      rw [ae_iff]
      convert hsupp using 2
      ext x; simp
    refine (integrable_const (1 : ℝ)).mono'
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hs) hx)
  have hneg_mem : (-t₀) ∈ interior (integrableExpSet id μ₁ ∩ integrableExpSet id μ₂) := by
    refine mem_interior.mpr ⟨Iio 0, fun s hs => ⟨hIio_sub μ₁ hsupp₁ hs, hIio_sub μ₂ hsupp₂ hs⟩,
      isOpen_Iio, Set.mem_Iio.mpr (by linarith only [ht₀])⟩
  have heq_mgf : mgf id μ₁ =ᶠ[𝓝 (-t₀)] mgf id μ₂ := by
    have hcont : Tendsto (fun s : ℝ => -s) (𝓝 (-t₀)) (𝓝 t₀) := by
      simpa only [neg_neg] using continuous_neg.tendsto (-t₀)
    filter_upwards [hcont.eventually heq] with s hs
    simpa only [mgf, id_eq, neg_neg] using hs
  exact eq_of_mgf_eventuallyEq_of_mem_interior hneg_mem heq_mgf

end LatticeGrowth
