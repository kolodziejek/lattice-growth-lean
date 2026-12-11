module

public import LatticeGrowth.Probability.Quantile
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic.Ring

/-! # Stochastic order of real exponential tilts -/

public section

open MeasureTheory ProbabilityTheory Set Real

namespace LatticeGrowth

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

private theorem cdf_tilted_eq_ratio {s : ℝ} (hs : Integrable (fun x => exp (s*x)) μ)
    (t : ℝ) : cdf (μ.tilted (fun x => s*x)) t =
      (∫ x in Iic t, exp (s*x) ∂μ) / ∫ x, exp (s*x) ∂μ := by
  have := isProbabilityMeasure_tilted hs
  rw [cdf_eq_real, measureReal_def, tilted_apply_eq_ofReal_integral' _ measurableSet_Iic,
    integral_div, ENNReal.toReal_ofReal]
  exact div_nonneg (integral_nonneg fun _ => (exp_pos _).le) (integral_exp_pos hs).le

/-- Larger admissible exponential tilts give smaller CDFs at every threshold.
This stochastic ordering supplies the boundary comparison in `cor:tilt-monotonicity`. -/
theorem cdf_tilted_antitone {a b : ℝ} (hab : a ≤ b)
    (ha : Integrable (fun x => exp (a*x)) μ) (hb : Integrable (fun x => exp (b*x)) μ)
    (t : ℝ) : cdf (μ.tilted (fun x => b*x)) t ≤ cdf (μ.tilted (fun x => a*x)) t := by
  let low (s : ℝ) := ∫ x in Iic t, exp (s*x) ∂μ
  let high (s : ℝ) := ∫ x in Ioi t, exp (s*x) ∂μ
  let c := exp ((b-a)*t)
  have factor (x : ℝ) : exp (b*x) = exp ((b-a)*x) * exp (a*x) := by
    rw [← exp_add]
    congr 1
    ring
  have below : low b ≤ c * low a := by
    unfold low
    rw [← integral_const_mul]
    apply setIntegral_mono_on hb.integrableOn (ha.const_mul c).integrableOn measurableSet_Iic
    intro x hx
    rw [factor x]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hab))) (exp_pos _).le
  have above : c * high a ≤ high b := by
    unfold high
    rw [← integral_const_mul]
    apply setIntegral_mono_on (ha.const_mul c).integrableOn hb.integrableOn measurableSet_Ioi
    intro x hx
    rw [factor x]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_of_lt hx) (sub_nonneg.mpr hab))) (exp_pos _).le
  have cross : low b * high a ≤ low a * high b := calc
    low b * high a ≤ (c * low a) * high a :=
      mul_le_mul_of_nonneg_right below (integral_nonneg fun _ => (exp_pos _).le)
    _ = low a * (c * high a) := by ring
    _ ≤ low a * high b := mul_le_mul_of_nonneg_left above (integral_nonneg fun _ => (exp_pos _).le)
  have total {s : ℝ} (h : Integrable (fun x => exp (s*x)) μ) :
      low s + high s = ∫ x, exp (s*x) ∂μ := by
    simpa only [low, high, compl_Iic] using integral_add_compl (measurableSet_Iic (a := t)) h
  rw [cdf_tilted_eq_ratio μ hb, cdf_tilted_eq_ratio μ ha,
    div_le_div_iff₀ (integral_exp_pos hb) (integral_exp_pos ha), ← total ha, ← total hb]
  change low b * (low a + high a) ≤ low a * (low b + high b)
  simpa only [mul_add, mul_comm (low b) (low a), add_le_add_iff_left] using cross

/-- Coupling tilted boundary variables through the same interior uniform level gives
pointwise order for arbitrary boundary laws, including atoms (`cor:tilt-monotonicity`). -/
theorem lowerQuantile_tilted_mono {a b : ℝ} (hab : a ≤ b)
    (ha : Integrable (fun x => exp (a*x)) μ) (hb : Integrable (fun x => exp (b*x)) μ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    lowerQuantile (μ.tilted (fun x => a*x)) u ≤ lowerQuantile (μ.tilted (fun x => b*x)) u := by
  apply (lowerQuantile_le_iff _ hu _).mpr
  exact ((lowerQuantile_le_iff _ hu _).mp le_rfl).trans (cdf_tilted_antitone μ hab ha hb _)

end LatticeGrowth
