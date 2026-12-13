module

public import LatticeGrowth.Analysis.LaplaceUniqueness
public import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gamma moments, Laplace transform, and Lukacs-type characterization

This module provides:
1. Support, Laplace transform, `L^k` integrability, mean, variance, and third centered moment of
   Mathlib's `ProbabilityTheory.gammaMeasure a r` (parametrized by shape `a > 0` and **rate**
   `r > 0`, i.e., reciprocal of scale `θ = 1 / r`).
2. A self-contained Lukacs-type characterization (`gamma_of_beta_product_representation`):
   if `G₁ ~ μ₁` and `G₂ ~ μ₂` are independent nondegenerate nonnegative square-integrable real
   random variables such that `(G₁, G₂) =^d (B W, (1 - B) W)` for `W = G₁ + G₂` and an independent
   `[0, 1]`-valued random variable `B ~ β`, then `μ₁ = gammaMeasure a₁ r` and
   `μ₂ = gammaMeasure a₂ r` for positive shapes `a₁, a₂` and a common positive rate `r`.

The proof solves the second-order Laplace transform ODE `q F'' F = p (1 - p) (F')^2` on `(0, ∞)`
to obtain `(-F / F')' = Var(W) / (𝔼 W)^2`, evaluates the limit as `t ↓ 0` using `MemLp id 2`,
integrates `F_i' / F_i` to identify both Laplace transforms on `(0, ∞)`, and concludes via
`eq_of_laplace_eventuallyEq_pos`. No exponential moment assumptions are required.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

namespace LatticeGrowth

/-! ### 1. Support, Laplace transform, and moments of `gammaMeasure` -/

/-- `gammaMeasure a r` is supported on `[0, ∞)`, i.e., assigns zero mass to `(-∞, 0)`. -/
theorem gammaMeasure_Iio_zero (a r : ℝ) : gammaMeasure a r (Iio 0) = 0 := by
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iio, lintegral_gammaPDF_of_nonpos le_rfl]

/-- `gammaPDFReal a r` is integrable with respect to Lebesgue measure and integrates to `1`. -/
theorem integrable_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) volume := by
  refine ⟨(measurable_gammaPDFReal a r).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun x : ℝ => (‖gammaPDFReal a r x‖ₑ)) = gammaPDF a r := by
    funext x
    rw [Real.enorm_eq_ofReal (gammaPDFReal_nonneg ha hr x)]
    rfl
  rw [heq, lintegral_gammaPDF_eq_one ha hr]
  exact ENNReal.one_lt_top

/-- The Lebesgue integral of `gammaPDFReal a r` equals `1`. -/
theorem integral_gammaPDFReal_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, gammaPDFReal a r x = 1 := by
  have h : ∫⁻ x, ENNReal.ofReal (gammaPDFReal a r x) = 1 := lintegral_gammaPDF_eq_one ha hr
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gammaPDFReal ha hr)
    (ae_of_all _ (gammaPDFReal_nonneg ha hr)), ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (gammaPDFReal_nonneg ha hr))
    zero_le_one).mp h

/-- Integration against `gammaMeasure a r` reduces to integration against `gammaPDFReal a r`. -/
theorem integral_gammaMeasure_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ x, f x ∂gammaMeasure a r = ∫ x, gammaPDFReal a r x * f x := by
  have hmeas : Measurable (gammaPDF a r) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal a r)
  rw [gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [gammaPDF, smul_eq_mul, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x)]

/-- One-sided Laplace transform of `gammaMeasure a r` (shape `a > 0`, rate `r > 0`) for `t ≥ 0`:
`∫ exp (-t x) d(gammaMeasure a r) = (1 + t / r) ^ (-a)`. -/
theorem laplace_gammaMeasure {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 ≤ t) :
    ∫ x, Real.exp (-t * x) ∂gammaMeasure a r = (1 + t / r) ^ (-a) := by
  have hrt : 0 < r + t := by linarith
  rw [integral_gammaMeasure_eq ha hr]
  have hfun : (fun x : ℝ => gammaPDFReal a r x * Real.exp (-t * x)) =
      fun x => (r / (r + t)) ^ a * gammaPDFReal a (r + t) x := by
    funext x
    unfold gammaPDFReal
    split_ifs with hx
    · have hexp : Real.exp (-(r * x)) * Real.exp (-t * x) = Real.exp (-((r + t) * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hrpow : (r / (r + t)) ^ a * (r + t) ^ a = r ^ a := by
        rw [Real.div_rpow hr.le hrt.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hrt a).ne']
      calc
        r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) * Real.exp (-t * x)
          = r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-((r + t) * x)) := by
              rw [mul_assoc _ (Real.exp (-(r * x))), hexp]
        _ = ((r / (r + t)) ^ a * (r + t) ^ a) / Real.Gamma a * x ^ (a - 1) *
              Real.exp (-((r + t) * x)) := by rw [hrpow]
        _ = (r / (r + t)) ^ a * ((r + t) ^ a / Real.Gamma a * x ^ (a - 1) *
              Real.exp (-((r + t) * x))) := by ring
    · ring
  rw [hfun, integral_const_mul, integral_gammaPDFReal_eq_one ha hrt, mul_one]
  have hinv : r / (r + t) = (1 + t / r)⁻¹ := by
    field_simp [hr.ne', hrt.ne']
  rw [hinv, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

/-- `gammaPDFReal a r x * x ^ k` equals a constant multiple of `gammaPDFReal (a + k) r x`
Lebesgue-a.e. -/
private theorem ae_gammaPDFReal_mul_pow {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    (fun x : ℝ => gammaPDFReal a r x * x ^ k) =ᵐ[volume]
      fun x => (Real.Gamma (a + k) / (Real.Gamma a * r ^ k)) * gammaPDFReal (a + k) r x := by
  have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne0] with x hx0
  unfold gammaPDFReal
  split_ifs with hx
  · have hxpos : 0 < x := lt_of_le_of_ne hx hx0.symm
    have hpow : x ^ (a - 1) * x ^ k = x ^ (a + (k : ℝ) - 1) := by
      rw [← Real.rpow_natCast x k, ← Real.rpow_add hxpos]
      congr 1; ring
    have hrpow : r ^ (a + (k : ℝ)) = r ^ a * r ^ k := by
      rw [Real.rpow_add hr, Real.rpow_natCast]
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hGak : Real.Gamma (a + (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hrk : r ^ k ≠ 0 := pow_ne_zero k hr.ne'
    calc
      r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) * x ^ k
        = r ^ a / Real.Gamma a * (x ^ (a - 1) * x ^ k) * Real.exp (-(r * x)) := by ring
      _ = r ^ a / Real.Gamma a * x ^ (a + (k : ℝ) - 1) * Real.exp (-(r * x)) := by rw [hpow]
      _ = (Real.Gamma (a + (k : ℝ)) / (Real.Gamma a * r ^ k)) *
            ((r ^ a * r ^ k) / Real.Gamma (a + (k : ℝ)) * x ^ (a + (k : ℝ) - 1) *
              Real.exp (-(r * x))) := by
            field_simp [hGa, hGak, hrk]
      _ = (Real.Gamma (a + (k : ℝ)) / (Real.Gamma a * r ^ k)) *
            (r ^ (a + (k : ℝ)) / Real.Gamma (a + (k : ℝ)) * x ^ (a + (k : ℝ) - 1) *
              Real.exp (-(r * x))) := by rw [hrpow]
  · ring

/-- Polynomial integrability under `gammaMeasure a r` for every natural power `k`. -/
theorem integrable_pow_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gammaMeasure a r) := by
  have hmeas : Measurable (gammaPDF a r) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal a r)
  rw [gammaMeasure,
    integrable_withDensity_iff hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x : ℝ => x ^ k * (gammaPDF a r x).toReal) =ᵐ[volume]
      fun x => (Real.Gamma (a + k) / (Real.Gamma a * r ^ k)) * gammaPDFReal (a + k) r x := by
    filter_upwards [ae_gammaPDFReal_mul_pow ha hr k] with x hx
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x), mul_comm]
    exact hx
  exact ((integrable_gammaPDFReal (by positivity : 0 < a + (k : ℝ)) hr).const_mul _).congr heq.symm

/-- Every natural `L^k` norm of the identity is finite under `gammaMeasure a r`. -/
theorem memLp_id_nat_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) (hk : 0 < k) :
    MemLp id k (gammaMeasure a r) := by
  have hk0 : ((k : ℝ≥0∞) ≠ 0) := by exact_mod_cast hk.ne'
  rw [← integrable_norm_rpow_iff (f := id) aestronglyMeasurable_id hk0 (ENNReal.natCast_ne_top k)]
  have hnn : ∀ᵐ x ∂gammaMeasure a r, 0 ≤ x := by
    rw [ae_iff]
    convert gammaMeasure_Iio_zero a r using 2
    ext x; simp
  refine (integrable_pow_gammaMeasure ha hr k).congr ?_
  filter_upwards [hnn] with x hx
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hx, ENNReal.toReal_natCast, Real.rpow_natCast]

/-- Raw `k`-th moment of `gammaMeasure a r`: `∫ x^k = Γ(a + k) / (Γ(a) r^k)`. -/
theorem integral_pow_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    ∫ x, x ^ k ∂gammaMeasure a r = Real.Gamma (a + k) / (Real.Gamma a * r ^ k) := by
  rw [integral_gammaMeasure_eq ha hr, integral_congr_ae (ae_gammaPDFReal_mul_pow ha hr k),
    integral_const_mul, integral_gammaPDFReal_eq_one (by positivity : 0 < a + (k : ℝ)) hr, mul_one]

/-- Mean of `gammaMeasure a r` is `a / r`. -/
theorem integral_id_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, x ∂gammaMeasure a r = a / r := by
  have h1 := integral_pow_gammaMeasure ha hr 1
  simp only [pow_one, Nat.cast_one] at h1
  rw [h1, Real.Gamma_add_one ha.ne']
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  field_simp [hGa, hr.ne']

/-- Variance of `gammaMeasure a r` is `a / r^2`. -/
theorem variance_id_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Var[id; gammaMeasure a r] = a / r ^ 2 := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have h1 : Integrable (fun x : ℝ => x) (gammaMeasure a r) := by
    simpa only [pow_one] using integrable_pow_gammaMeasure ha hr 1
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gammaMeasure a r) := integrable_pow_gammaMeasure ha hr 2
  have hm := integral_id_gammaMeasure ha hr
  have hm2 : ∫ x, x ^ 2 ∂gammaMeasure a r = a * (a + 1) / r ^ 2 := by
    have h := integral_pow_gammaMeasure ha hr 2
    rw [h]
    have hG2 : Real.Gamma (a + (2 : ℕ)) = (a + 1) * (a * Real.Gamma a) := by
      have : a + ((2 : ℕ) : ℝ) = (a + 1) + 1 := by norm_num; ring
      rw [this, Real.Gamma_add_one (by linarith), Real.Gamma_add_one ha.ne']
    rw [hG2]
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    field_simp [hGa, hr.ne']
  rw [variance_eq_integral aemeasurable_id]
  simp only [id_eq, hm]
  have h12 : Integrable (fun x : ℝ => x ^ 2 - (2 * (a / r)) * x) (gammaMeasure a r) :=
    h2.sub (h1.const_mul (2 * (a / r)))
  have hexp : (fun x : ℝ => (x - a / r) ^ 2) =
      fun x => (x ^ 2 - (2 * (a / r)) * x) + (a / r) ^ 2 := by funext x; ring
  rw [hexp, integral_add h12 (integrable_const ((a / r) ^ 2)),
    integral_sub h2 (h1.const_mul (2 * (a / r))), integral_const_mul, hm2, hm,
    integral_const, probReal_univ, one_smul]
  field_simp [hr.ne']
  ring

/-- Third centered moment of `gammaMeasure a r` is `2 * a / r^3`. -/
theorem thirdCenteredMoment_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, (x - ∫ z, z ∂gammaMeasure a r) ^ 3 ∂gammaMeasure a r = 2 * a / r ^ 3 := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have h1 : Integrable (fun x : ℝ => x) (gammaMeasure a r) := by
    simpa only [pow_one] using integrable_pow_gammaMeasure ha hr 1
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gammaMeasure a r) := integrable_pow_gammaMeasure ha hr 2
  have h3 : Integrable (fun x : ℝ => x ^ 3) (gammaMeasure a r) := integrable_pow_gammaMeasure ha hr 3
  have hm := integral_id_gammaMeasure ha hr
  have hm2 : ∫ x, x ^ 2 ∂gammaMeasure a r = a * (a + 1) / r ^ 2 := by
    have h := integral_pow_gammaMeasure ha hr 2
    rw [h]
    have hG2 : Real.Gamma (a + (2 : ℕ)) = (a + 1) * (a * Real.Gamma a) := by
      have : a + ((2 : ℕ) : ℝ) = (a + 1) + 1 := by norm_num; ring
      rw [this, Real.Gamma_add_one (by linarith), Real.Gamma_add_one ha.ne']
    rw [hG2]
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    field_simp [hGa, hr.ne']
  have hm3 : ∫ x, x ^ 3 ∂gammaMeasure a r = a * (a + 1) * (a + 2) / r ^ 3 := by
    have h := integral_pow_gammaMeasure ha hr 3
    rw [h]
    have hG3 : Real.Gamma (a + (3 : ℕ)) = (a + 2) * ((a + 1) * (a * Real.Gamma a)) := by
      have : a + ((3 : ℕ) : ℝ) = (a + 2) + 1 := by norm_num; ring
      have h2' : a + 2 = (a + 1) + 1 := by ring
      rw [this, Real.Gamma_add_one (by linarith), h2', Real.Gamma_add_one (by linarith),
        Real.Gamma_add_one ha.ne']
    rw [hG3]
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    field_simp [hGa, hr.ne']
  rw [hm]
  let m : ℝ := a / r
  have hexp : (fun x : ℝ => (x - m) ^ 3) =
      fun x => ((x ^ 3 - (3 * m) * x ^ 2) + (3 * m ^ 2) * x) - m ^ 3 := by funext x; ring
  have h12 : Integrable (fun x : ℝ => x ^ 3 - (3 * m) * x ^ 2) (gammaMeasure a r) :=
    h3.sub (h2.const_mul (3 * m))
  have h123 : Integrable (fun x : ℝ => (x ^ 3 - (3 * m) * x ^ 2) + (3 * m ^ 2) * x)
      (gammaMeasure a r) := h12.add (h1.const_mul (3 * m ^ 2))
  rw [hexp, integral_sub h123 (integrable_const (m ^ 3)),
    integral_add h12 (h1.const_mul (3 * m ^ 2)), integral_sub h3 (h2.const_mul (3 * m)),
    integral_const_mul, integral_const_mul, hm3, hm2, hm,
    integral_const, probReal_univ, one_smul]
  dsimp only [m]
  field_simp [hr.ne']
  ring

/-! ### 2. Differentiability and boundary limits of one-sided Laplace transforms -/

/-- Elementary bound `x ^ k * exp (-t * x) ≤ (k / t) ^ k` for `x ≥ 0`, `t > 0`, `k ≥ 1`. -/
private theorem pow_mul_exp_neg_mul_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) {k : ℕ} (hk : 0 < k) :
    x ^ k * Real.exp (-t * x) ≤ ((k : ℝ) / t) ^ k := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hbase : t * x / k ≤ Real.exp (t * x / k) := by
    linarith [Real.add_one_le_exp (t * x / k)]
  have hpow : (t * x / k) ^ k ≤ Real.exp (t * x) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase k
    rwa [← Real.exp_nat_mul, mul_div_cancel₀ _ hkpos.ne'] at h1
  have heq : x ^ k = ((k : ℝ) / t) ^ k * (t * x / k) ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp [ht.ne', hkpos.ne']
  calc
    x ^ k * Real.exp (-t * x)
      = ((k : ℝ) / t) ^ k * ((t * x / k) ^ k * Real.exp (-t * x)) := by rw [heq]; ring
    _ ≤ ((k : ℝ) / t) ^ k * (Real.exp (t * x) * Real.exp (-t * x)) := by
          gcongr
    _ = ((k : ℝ) / t) ^ k := by
          rw [← Real.exp_add, show t * x + -t * x = 0 by ring, Real.exp_zero, mul_one]

/-- For a probability measure on `[0, ∞)`, `x ↦ x ^ k * exp (-t * x)` is integrable for every
`t > 0` and every `k : ℕ`. -/
private theorem integrable_pow_mul_exp_neg_mul {η : Measure ℝ} [IsProbabilityMeasure η]
    (hnn : ∀ᵐ x ∂η, 0 ≤ x) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-t * x)) η := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hnn] with x hx
    rw [pow_zero, one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith only [ht, hx])
  · refine (integrable_const (((k : ℝ) / t) ^ k)).mono' (by fun_prop) ?_
    filter_upwards [hnn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx k) (Real.exp_pos _).le)]
    exact pow_mul_exp_neg_mul_le hx ht hk

/-- Differentiability under the integral sign of `t ↦ ∫ x^k exp(-t x) dη` at every `t > 0`. -/
private theorem hasDerivAt_integral_pow_mul_exp_neg {η : Measure ℝ} [IsProbabilityMeasure η]
    (hnn : ∀ᵐ x ∂η, 0 ≤ x) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ∫ x : ℝ, x ^ k * Real.exp (-s * x) ∂η)
      (-(∫ x : ℝ, x ^ (k + 1) * Real.exp (-t * x) ∂η)) t := by
  have hhalf : 0 < t / 2 := half_pos ht
  have hF_meas : ∀ᶠ (s : ℝ) in 𝓝 t,
      AEStronglyMeasurable (fun x : ℝ => x ^ k * Real.exp (-s * x)) η :=
    Filter.Eventually.of_forall fun _ => by fun_prop
  have hF_int : Integrable (fun x : ℝ => x ^ k * Real.exp (-t * x)) η :=
    integrable_pow_mul_exp_neg_mul hnn ht k
  have hF'_meas : AEStronglyMeasurable (fun x : ℝ => -(x ^ (k + 1) * Real.exp (-t * x))) η := by
    fun_prop
  let M : ℝ := (((k + 1 : ℕ) : ℝ) / (t / 2)) ^ (k + 1)
  have hbound : ∀ᵐ (x : ℝ) ∂η, ∀ s ∈ Metric.ball t (t / 2),
      ‖-(x ^ (k + 1) * Real.exp (-s * x))‖ ≤ M := by
    filter_upwards [hnn] with x hx s hs
    have hs_gt : t / 2 < s := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      linarith
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx _) (Real.exp_pos _).le)]
    calc
      x ^ (k + 1) * Real.exp (-s * x)
        ≤ x ^ (k + 1) * Real.exp (-(t / 2) * x) := by gcongr
      _ ≤ M := pow_mul_exp_neg_mul_le hx hhalf (Nat.succ_pos k)
  have hderiv : ∀ᵐ (x : ℝ) ∂η, ∀ s ∈ Metric.ball t (t / 2),
      HasDerivAt (fun u : ℝ => x ^ k * Real.exp (-u * x))
        (-(x ^ (k + 1) * Real.exp (-s * x))) s :=
    ae_of_all _ fun x s _ => by
      have hlin : HasDerivAt (fun u : ℝ => -u * x) (-1 * x) s :=
        (hasDerivAt_id s).neg.mul_const x
      have hexp := hlin.exp.const_mul (x ^ k)
      convert hexp using 1
      rw [pow_succ]; ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hhalf)
    hF_meas hF_int hF'_meas hbound (integrable_const M) hderiv).2
  simpa only [integral_neg] using hd

/-- Right limit at `0`: `∫ exp (-t x) dη → 1` as `t ↓ 0`. -/
private theorem tendsto_laplace_zero_right {η : Measure ℝ} [IsProbabilityMeasure η]
    (hnn : ∀ᵐ x ∂η, 0 ≤ x) :
    Tendsto (fun t : ℝ => ∫ x, Real.exp (-t * x) ∂η) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h1 : (1 : ℝ) = ∫ _x : ℝ, (1 : ℝ) ∂η := by simp
  rw [h1]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_
    (integrable_const 1) ?_
  · exact Filter.Eventually.of_forall fun _ => by fun_prop
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hnn] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith only [show (0 : ℝ) < t from ht, hx])
  · exact ae_of_all _ fun x => by
      have hc : Continuous (fun t : ℝ => Real.exp (-t * x)) := by fun_prop
      have ht : Tendsto (fun t : ℝ => Real.exp (-t * x)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-0 * x))) :=
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa only [neg_zero, zero_mul, Real.exp_zero] using ht

/-- Right limit of the negative derivative at `0`: `∫ x exp (-t x) dη → ∫ x dη` as `t ↓ 0`. -/
private theorem tendsto_laplace_neg_deriv_zero_right {η : Measure ℝ} [IsProbabilityMeasure η]
    (hnn : ∀ᵐ x ∂η, 0 ≤ x) (h1 : Integrable id η) :
    Tendsto (fun t : ℝ => ∫ x, x * Real.exp (-t * x) ∂η) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, x ∂η)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |x|) ?_ ?_ h1.abs ?_
  · exact Filter.Eventually.of_forall fun _ => by fun_prop
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hnn] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-t * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [show (0 : ℝ) < t from ht, hx])
    nlinarith [abs_nonneg x]
  · exact ae_of_all _ fun x => by
      have hc : Continuous (fun t : ℝ => x * Real.exp (-t * x)) := by fun_prop
      have ht : Tendsto (fun t : ℝ => x * Real.exp (-t * x)) (𝓝[>] (0 : ℝ))
          (𝓝 (x * Real.exp (-0 * x))) :=
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using ht

/-! ### 3. Nondegeneracy helpers for nonnegative laws -/

private theorem integral_pos_of_nonneg_ne_dirac {η : Measure ℝ} [IsProbabilityMeasure η]
    (hn : ∀ x : ℝ, η ≠ Measure.dirac x) (h1 : Integrable id η) (hnn : ∀ᵐ x ∂η, 0 ≤ x) :
    0 < ∫ x, x ∂η := by
  have hge : 0 ≤ ∫ x, x ∂η := integral_nonneg_of_ae hnn
  rcases eq_or_lt_of_le hge with h0 | hpos
  · exfalso
    have hae0 : ∀ᵐ x ∂η, x = 0 := (integral_eq_zero_iff_of_nonneg_ae hnn h1).mp h0.symm
    have hnull : η ({(0 : ℝ)}ᶜ) = 0 := by
      rw [ae_iff] at hae0; exact hae0
    apply hn 0
    ext s hs
    have hdiff : η (s \ {0}) = 0 := measure_mono_null (fun _ hx => hx.2) hnull
    have hunion : s = (s ∩ {0}) ∪ (s \ {0}) := (inter_union_sdiff s {0}).symm
    have hdisj : Disjoint (s ∩ {0}) (s \ {0}) := disjoint_inf_sdiff
    rw [hunion, measure_union hdisj (hs.diff (measurableSet_singleton 0)), hdiff,
      add_zero, ← hunion]
    by_cases h0s : (0 : ℝ) ∈ s
    · have hinter : s ∩ {0} = {0} := inter_eq_right.mpr (singleton_subset_iff.mpr h0s)
      have hsing : η {0} = 1 := by
        have htot : η {0} + η ({0}ᶜ) = 1 := by
          rw [measure_add_measure_compl (measurableSet_singleton 0), measure_univ]
        simpa [hnull] using htot
      rw [hinter, hsing, Measure.dirac_apply' 0 hs, Set.indicator_of_mem h0s, Pi.one_apply]
    · have hinter : s ∩ {0} = ∅ := by
        ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨hxs, rfl⟩; exact h0s hxs
      rw [hinter, measure_empty, Measure.dirac_apply' 0 hs, Set.indicator_of_notMem h0s]
  · exact hpos

private theorem variance_pos_of_ne_dirac_aux {η : Measure ℝ} [IsProbabilityMeasure η]
    (hn : ∀ x : ℝ, η ≠ Measure.dirac x) (h2 : MemLp id 2 η) :
    0 < Var[id; η] := by
  rcases eq_or_lt_of_le (variance_nonneg id η) with h0 | hpos
  · exfalso
    let m : ℝ := ∫ x, x ∂η
    have hint_sq : Integrable (fun x : ℝ => (x - m) ^ 2) η := (h2.sub (memLp_const m)).integrable_sq
    have hvar : Var[id; η] = ∫ x, (x - m) ^ 2 ∂η := by
      simpa [m] using variance_eq_integral (X := id) aemeasurable_id
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg (x - m))
      hint_sq).mp (hvar.symm.trans h0.symm)
    have hae' : ∀ᵐ x ∂η, x = m := hae.mono fun x hx => sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    have hnull : η ({m}ᶜ) = 0 := by rw [ae_iff] at hae'; exact hae'
    apply hn m
    ext s hs
    have hdiff : η (s \ {m}) = 0 := measure_mono_null (fun _ hx => hx.2) hnull
    have hunion : s = (s ∩ {m}) ∪ (s \ {m}) := (inter_union_sdiff s {m}).symm
    have hdisj : Disjoint (s ∩ {m}) (s \ {m}) := disjoint_inf_sdiff
    rw [hunion, measure_union hdisj (hs.diff (measurableSet_singleton m)), hdiff,
      add_zero, ← hunion]
    by_cases hms : m ∈ s
    · have hinter : s ∩ {m} = {m} := inter_eq_right.mpr (singleton_subset_iff.mpr hms)
      have hsing : η {m} = 1 := by
        have htot : η {m} + η ({m}ᶜ) = 1 := by
          rw [measure_add_measure_compl (measurableSet_singleton m), measure_univ]
        simpa [hnull] using htot
      rw [hinter, hsing, Measure.dirac_apply' m hs, Set.indicator_of_mem hms, Pi.one_apply]
    · have hinter : s ∩ {m} = ∅ := by
        ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨hxs, rfl⟩; exact hms hxs
      rw [hinter, measure_empty, Measure.dirac_apply' m hs, Set.indicator_of_notMem hms]
  · exact hpos

/-! ### 4. Lukacs-type Gamma characterization via Laplace ODE -/

/-- Lukacs-type Gamma characterization under finite second moments:
if `μ₁, μ₂` are nondegenerate nonnegative square-integrable probability laws on `ℝ` and
`(G₁, G₂) ~ μ₁.prod μ₂` has the same law as `(B W, (1 - B) W)` for `W = G₁ + G₂` and an
independent `[0, 1]`-valued random variable `B ~ β`, then `μ₁ = gammaMeasure a₁ r` and
`μ₂ = gammaMeasure a₂ r` for positive shapes `a₁, a₂` and a common positive rate `r`. -/
theorem gamma_of_beta_product_representation
    {μ₁ μ₂ β : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure β]
    (hn₁ : ∀ x : ℝ, μ₁ ≠ Measure.dirac x)
    (hn₂ : ∀ y : ℝ, μ₂ ≠ Measure.dirac y)
    (hμ₁2 : MemLp id 2 μ₁) (hμ₂2 : MemLp id 2 μ₂)
    (hμ₁_nn : μ₁ (Iio 0) = 0) (hμ₂_nn : μ₂ (Iio 0) = 0)
    (hβ_Icc : ∀ᵐ b ∂β, b ∈ Icc (0 : ℝ) 1)
    (hrep : μ₁.prod μ₂ =
      (β.prod ((μ₁.prod μ₂).map (fun q : ℝ × ℝ => q.1 + q.2))).map
        (fun q : ℝ × ℝ => (q.1 * q.2, (1 - q.1) * q.2))) :
    ∃ a₁ a₂ r : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < r ∧
      μ₁ = gammaMeasure a₁ r ∧ μ₂ = gammaMeasure a₂ r := by
  let P : Measure (ℝ × ℝ) := μ₁.prod μ₂
  let addMap : ℝ × ℝ → ℝ := fun q => q.1 + q.2
  let Wlaw : Measure ℝ := P.map addMap
  let splitMap : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 * q.2, (1 - q.1) * q.2)
  have hadd_meas : Measurable addMap := measurable_fst.add measurable_snd
  have hsplit_meas : Measurable splitMap :=
    (measurable_fst.mul measurable_snd).prodMk ((measurable_const.sub measurable_fst).mul measurable_snd)
  have : IsProbabilityMeasure Wlaw :=
    ⟨by rw [Measure.map_apply hadd_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hae₁ : ∀ᵐ x ∂μ₁, 0 ≤ x := by
    rw [ae_iff]; convert hμ₁_nn using 2; ext x; simp
  have hae₂ : ∀ᵐ y ∂μ₂, 0 ≤ y := by
    rw [ae_iff]; convert hμ₂_nn using 2; ext y; simp
  have haeW : ∀ᵐ w ∂Wlaw, 0 ≤ w := by
    rw [ae_map_iff hadd_meas.aemeasurable measurableSet_Ici]
    have h1 : ∀ᵐ q ∂P, 0 ≤ q.1 := (measurePreserving_fst (μ := μ₁) (ν := μ₂)).quasiMeasurePreserving.ae hae₁
    have h2 : ∀ᵐ q ∂P, 0 ≤ q.2 := (measurePreserving_snd (μ := μ₁) (ν := μ₂)).quasiMeasurePreserving.ae hae₂
    filter_upwards [h1, h2] with q hq1 hq2 using add_nonneg hq1 hq2
  have hμ₁1 : Integrable id μ₁ := hμ₁2.integrable (by norm_num)
  have hμ₂1 : Integrable id μ₂ := hμ₂2.integrable (by norm_num)
  have hW2 : MemLp id 2 Wlaw := by
    have hP2 : MemLp addMap 2 P :=
      (measurePreserving_fst.hasLaw.memLp hμ₁2).add (measurePreserving_snd.hasLaw.memLp hμ₂2)
    exact (memLp_map_measure_iff (p := 2) aestronglyMeasurable_id hadd_meas.aemeasurable).mpr hP2
  have hW1 : Integrable id Wlaw := hW2.integrable (by norm_num)
  have hβ1 : Integrable id β :=
    (integrable_const (1 : ℝ)).mono' aestronglyMeasurable_id (hβ_Icc.mono fun b hb => by
      rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
  have hβ12 : Integrable (fun b : ℝ => b * (1 - b)) β :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (hβ_Icc.mono fun b hb => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 (sub_nonneg.mpr hb.2))]
      nlinarith only [hb.1, hb.2])
  -- Step 1: Moments `m₁, m₂, mW, VarW, EW2, p, q`.
  let m₁ : ℝ := ∫ x, x ∂μ₁
  let m₂ : ℝ := ∫ y, y ∂μ₂
  let mW : ℝ := ∫ w, w ∂Wlaw
  let EW2 : ℝ := ∫ w, w ^ 2 ∂Wlaw
  let VarW : ℝ := Var[id; μ₁] + Var[id; μ₂]
  let p : ℝ := ∫ b, b ∂β
  let q : ℝ := ∫ b, b * (1 - b) ∂β
  have hm₁_pos : 0 < m₁ := integral_pos_of_nonneg_ne_dirac hn₁ hμ₁1 hae₁
  have hm₂_pos : 0 < m₂ := integral_pos_of_nonneg_ne_dirac hn₂ hμ₂1 hae₂
  have hmW_eq : mW = m₁ + m₂ := by
    have hm : AEStronglyMeasurable (fun w : ℝ => w) Wlaw := aestronglyMeasurable_id
    dsimp only [mW, Wlaw]
    rw [integral_map hadd_meas.aemeasurable hm]
    dsimp only [addMap]
    have hfst : Integrable (fun r : ℝ × ℝ => r.1) P := measurePreserving_fst.hasLaw.integrable hμ₁1
    have hsnd : Integrable (fun r : ℝ × ℝ => r.2) P := measurePreserving_snd.hasLaw.integrable hμ₂1
    rw [integral_add hfst hsnd]
    have h1 := measurePreserving_fst (μ := μ₁) (ν := μ₂) |>.hasLaw.integral_comp aestronglyMeasurable_id
    have h2 := measurePreserving_snd (μ := μ₁) (ν := μ₂) |>.hasLaw.integral_comp aestronglyMeasurable_id
    simpa only [Function.comp_def, id_eq] using congrArg₂ (· + ·) h1 h2
  have hmW_pos : 0 < mW := by rw [hmW_eq]; positivity
  have hVarW_pos : 0 < VarW :=
    add_pos (variance_pos_of_ne_dirac_aux hn₁ hμ₁2) (variance_pos_of_ne_dirac_aux hn₂ hμ₂2)
  have hEW2_eq : EW2 = VarW + mW ^ 2 := by
    dsimp only [EW2, Wlaw]
    rw [integral_map hadd_meas.aemeasurable (continuous_pow 2).aestronglyMeasurable]
    dsimp only [addMap]
    have h1sq : Integrable (fun r : ℝ × ℝ => r.1 ^ 2) P :=
      (measurePreserving_fst.hasLaw.memLp hμ₁2).integrable_sq
    have h2sq : Integrable (fun r : ℝ × ℝ => r.2 ^ 2) P :=
      (measurePreserving_snd.hasLaw.memLp hμ₂2).integrable_sq
    have h12 : Integrable (fun r : ℝ × ℝ => r.1 * r.2) P := Integrable.mul_prod hμ₁1 hμ₂1
    have h12sum : Integrable (fun r : ℝ × ℝ => r.1 ^ 2 + 2 * (r.1 * r.2)) P :=
      h1sq.add (h12.const_mul 2)
    have hexp : (fun r : ℝ × ℝ => (r.1 + r.2) ^ 2) =
        fun r => (r.1 ^ 2 + 2 * (r.1 * r.2)) + r.2 ^ 2 := by funext r; ring
    rw [hexp, integral_add h12sum h2sq, integral_add h1sq (h12.const_mul 2),
      integral_const_mul]
    have hfst_sq : ∫ r : ℝ × ℝ, r.1 ^ 2 ∂P = ∫ x, x ^ 2 ∂μ₁ :=
      measurePreserving_fst.hasLaw.integral_comp (continuous_pow 2).aestronglyMeasurable
    have hsnd_sq : ∫ r : ℝ × ℝ, r.2 ^ 2 ∂P = ∫ y, y ^ 2 ∂μ₂ :=
      measurePreserving_snd.hasLaw.integral_comp (continuous_pow 2).aestronglyMeasurable
    have hprod_m : ∫ r : ℝ × ℝ, r.1 * r.2 ∂P = m₁ * m₂ :=
      integral_prod_mul (f := fun x => x) (g := fun y => y)
    have hv1 : ∫ x, x ^ 2 ∂μ₁ = Var[id; μ₁] + m₁ ^ 2 := by
      have hvar := variance_eq_integral (X := id) (μ := μ₁) aemeasurable_id
      have hexp1 : (fun x : ℝ => (x - m₁) ^ 2) = fun x => (x ^ 2 - (2 * m₁) * x) + m₁ ^ 2 := by
        funext x; ring
      have hμ1' : Integrable (fun x : ℝ => x) μ₁ := hμ₁1
      have hμ2' : Integrable (fun x : ℝ => x ^ 2) μ₁ := hμ₁2.integrable_sq
      have hsub1 : Integrable (fun x : ℝ => x ^ 2 - (2 * m₁) * x) μ₁ :=
        hμ2'.sub (hμ1'.const_mul (2 * m₁))
      simp only [id_eq] at hvar
      rw [hexp1, integral_add hsub1 (integrable_const (m₁ ^ 2)),
        integral_sub hμ2' (hμ1'.const_mul (2 * m₁)), integral_const_mul, integral_const,
        probReal_univ, one_smul] at hvar
      dsimp only [m₁] at hvar ⊢; linarith
    have hv2 : ∫ y, y ^ 2 ∂μ₂ = Var[id; μ₂] + m₂ ^ 2 := by
      have hvar := variance_eq_integral (X := id) (μ := μ₂) aemeasurable_id
      have hexp2 : (fun y : ℝ => (y - m₂) ^ 2) = fun y => (y ^ 2 - (2 * m₂) * y) + m₂ ^ 2 := by
        funext y; ring
      have hν1' : Integrable (fun y : ℝ => y) μ₂ := hμ₂1
      have hν2' : Integrable (fun y : ℝ => y ^ 2) μ₂ := hμ₂2.integrable_sq
      have hsub2 : Integrable (fun y : ℝ => y ^ 2 - (2 * m₂) * y) μ₂ :=
        hν2'.sub (hν1'.const_mul (2 * m₂))
      simp only [id_eq] at hvar
      rw [hexp2, integral_add hsub2 (integrable_const (m₂ ^ 2)),
        integral_sub hν2' (hν1'.const_mul (2 * m₂)), integral_const_mul, integral_const,
        probReal_univ, one_smul] at hvar
      dsimp only [m₂] at hvar ⊢; linarith
    rw [hfst_sq, hsnd_sq, hprod_m, hv1, hv2, hmW_eq]
    dsimp only [VarW]; ring
  have hEW2_pos : 0 < EW2 := by rw [hEW2_eq]; positivity
  -- Identify `p = m₁ / mW` and `q = m₁ * m₂ / EW2` from `hrep`.
  have hp_eq : p * mW = m₁ := by
    have h1 : ∫ r : ℝ × ℝ, r.1 ∂P = m₁ :=
      measurePreserving_fst.hasLaw.integral_comp aestronglyMeasurable_id
    have h2 : ∫ r : ℝ × ℝ, r.1 ∂P = ∫ s : ℝ × ℝ, s.1 * s.2 ∂(β.prod Wlaw) := by
      change ∫ r : ℝ × ℝ, r.1 ∂(μ₁.prod μ₂) = _
      rw [hrep, integral_map hsplit_meas.aemeasurable measurable_fst.aestronglyMeasurable]
    rw [h2, integral_prod_mul (f := fun b => b) (g := fun w => w)] at h1
    exact h1
  have hq_eq : q * EW2 = m₁ * m₂ := by
    have h1 : ∫ r : ℝ × ℝ, r.1 * r.2 ∂P = m₁ * m₂ :=
      integral_prod_mul (f := fun x => x) (g := fun y => y)
    have h2 : ∫ r : ℝ × ℝ, r.1 * r.2 ∂P =
        ∫ s : ℝ × ℝ, (s.1 * (1 - s.1)) * s.2 ^ 2 ∂(β.prod Wlaw) := by
      have hm : AEStronglyMeasurable (fun r : ℝ × ℝ => r.1 * r.2)
          ((β.prod Wlaw).map splitMap) :=
        (measurable_fst.mul measurable_snd).aestronglyMeasurable
      change ∫ r : ℝ × ℝ, r.1 * r.2 ∂(μ₁.prod μ₂) = _
      rw [show μ₁.prod μ₂ = (β.prod Wlaw).map splitMap from hrep,
        integral_map hsplit_meas.aemeasurable hm]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only [splitMap]; ring
    rw [h2, integral_prod_mul (f := fun b => b * (1 - b)) (g := fun w => w ^ 2)] at h1
    exact h1
  have hp_val : p = m₁ / mW := by field_simp [hmW_pos.ne']; linarith
  have h1mp_val : 1 - p = m₂ / mW := by
    rw [hp_val]; field_simp [hmW_pos.ne']; linarith [hmW_eq]
  have hp_pos : 0 < p := by rw [hp_val]; positivity
  have h1mp_pos : 0 < 1 - p := by rw [h1mp_val]; positivity
  have hq_pos : 0 < q := by
    have : q = m₁ * m₂ / EW2 := by field_simp [hEW2_pos.ne']; linarith
    rw [this]; positivity
  have hratio_eq : p * (1 - p) / q - 1 = VarW / mW ^ 2 := by
    have hpq : p * (1 - p) * mW ^ 2 = q * EW2 := by
      have : m₁ * m₂ = p * (1 - p) * mW ^ 2 := by
        rw [h1mp_val, hp_val]; field_simp [hmW_pos.ne']
      linarith
    rw [hEW2_eq] at hpq
    field_simp [hq_pos.ne', hmW_pos.ne']
    linarith
  -- Step 2: Laplace transforms `F₁, F₂, F` on `(0, ∞)` and their derivatives.
  let F₁ : ℝ → ℝ := fun t => ∫ x, Real.exp (-t * x) ∂μ₁
  let F₂ : ℝ → ℝ := fun t => ∫ y, Real.exp (-t * y) ∂μ₂
  let F : ℝ → ℝ := fun t => ∫ w, Real.exp (-t * w) ∂Wlaw
  have hF_prod (t : ℝ) : F t = F₁ t * F₂ t := by
    dsimp only [F, Wlaw, addMap]
    rw [integral_map hadd_meas.aemeasurable (by fun_prop)]
    have hsplit : (fun r : ℝ × ℝ => Real.exp (-t * (r.1 + r.2))) =
        fun r => Real.exp (-t * r.1) * Real.exp (-t * r.2) := by
      funext r; rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, integral_prod_mul (f := fun x => Real.exp (-t * x)) (g := fun y => Real.exp (-t * y))]
  have hF₁_pos {t : ℝ} (ht : 0 < t) : 0 < F₁ t := by
    dsimp only [F₁]
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (by simpa only [pow_zero, one_mul] using integrable_pow_mul_exp_neg_mul hae₁ ht 0)]
    have hsupp : Function.support (fun x : ℝ => Real.exp (-t * x)) = Set.univ := by
      ext x; simp [(Real.exp_pos _).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hF₂_pos {t : ℝ} (ht : 0 < t) : 0 < F₂ t := by
    dsimp only [F₂]
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (by simpa only [pow_zero, one_mul] using integrable_pow_mul_exp_neg_mul hae₂ ht 0)]
    have hsupp : Function.support (fun y : ℝ => Real.exp (-t * y)) = Set.univ := by
      ext y; simp [(Real.exp_pos _).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hF_pos {t : ℝ} (ht : 0 < t) : 0 < F t := by
    rw [hF_prod t]; exact mul_pos (hF₁_pos ht) (hF₂_pos ht)
  have hF₁_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt F₁ (-(∫ x, x * Real.exp (-t * x) ∂μ₁)) t := by
    simpa only [zero_add, pow_zero, one_mul, pow_one] using hasDerivAt_integral_pow_mul_exp_neg hae₁ 0 ht
  have hF₂_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt F₂ (-(∫ y, y * Real.exp (-t * y) ∂μ₂)) t := by
    simpa only [zero_add, pow_zero, one_mul, pow_one] using hasDerivAt_integral_pow_mul_exp_neg hae₂ 0 ht
  have hF_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt F (-(∫ w, w * Real.exp (-t * w) ∂Wlaw)) t := by
    simpa only [zero_add, pow_zero, one_mul, pow_one] using hasDerivAt_integral_pow_mul_exp_neg haeW 0 ht
  have hF_deriv2 {t : ℝ} (ht : 0 < t) :
      HasDerivAt (deriv F) (∫ w, w ^ 2 * Real.exp (-t * w) ∂Wlaw) t := by
    have hev : deriv F =ᶠ[𝓝 t] fun s => -(∫ w, w * Real.exp (-s * w) ∂Wlaw) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs using (hF_deriv hs).deriv
    have h1 := (hasDerivAt_integral_pow_mul_exp_neg haeW 1 ht).neg
    simp only [pow_one, neg_neg] at h1
    exact h1.congr_of_eventuallyEq hev
  have hF'_neg {t : ℝ} (ht : 0 < t) : deriv F t < 0 := by
    rw [(hF_deriv ht).deriv]
    suffices 0 < ∫ w, w * Real.exp (-t * w) ∂Wlaw by linarith
    have hint : Integrable (fun w : ℝ => w * Real.exp (-t * w)) Wlaw := by
      simpa only [pow_one] using integrable_pow_mul_exp_neg_mul haeW ht 1
    have hge : 0 ≤ ∫ w, w * Real.exp (-t * w) ∂Wlaw :=
      integral_nonneg_of_ae (haeW.mono fun w hw => mul_nonneg hw (Real.exp_pos _).le)
    rcases eq_or_lt_of_le hge with h0 | hpos
    · exfalso
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (haeW.mono fun w hw => mul_nonneg hw (Real.exp_pos _).le) hint).mp h0.symm
      have haeW0 : ∀ᵐ w ∂Wlaw, w = 0 :=
        hae0.mono fun w hw => (mul_eq_zero.mp hw).resolve_right (Real.exp_pos _).ne'
      have hmW0 : mW = 0 := by
        dsimp only [mW]
        rw [integral_congr_ae haeW0, integral_zero]
      linarith
    · exact hpos
  -- Step 3: Differential identities on `(0, ∞)` from `hrep`.
  have hF₁_ode {t : ℝ} (ht : 0 < t) : deriv F₁ t * F₂ t = p * deriv F t := by
    rw [(hF₁_deriv ht).deriv, (hF_deriv ht).deriv]
    have h1 : (∫ x, x * Real.exp (-t * x) ∂μ₁) * F₂ t =
        ∫ r : ℝ × ℝ, r.1 * Real.exp (-t * (r.1 + r.2)) ∂P := by
      rw [← integral_prod_mul (f := fun x => x * Real.exp (-t * x)) (g := fun y => Real.exp (-t * y))]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      dsimp only
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h2 : ∫ r : ℝ × ℝ, r.1 * Real.exp (-t * (r.1 + r.2)) ∂P =
        ∫ s : ℝ × ℝ, s.1 * (s.2 * Real.exp (-t * s.2)) ∂(β.prod Wlaw) := by
      change ∫ r : ℝ × ℝ, r.1 * Real.exp (-t * (r.1 + r.2)) ∂(μ₁.prod μ₂) = _
      rw [hrep, integral_map hsplit_meas.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only [splitMap]
      have hsum : s.1 * s.2 + (1 - s.1) * s.2 = s.2 := by ring
      rw [hsum]; ring
    rw [h2, integral_prod_mul (f := fun b => b) (g := fun w => w * Real.exp (-t * w))] at h1
    linarith
  have hF₂_ode {t : ℝ} (ht : 0 < t) : F₁ t * deriv F₂ t = (1 - p) * deriv F t := by
    have hprod_d : HasDerivAt F (deriv F₁ t * F₂ t + F₁ t * deriv F₂ t) t := by
      have h1 : HasDerivAt F₁ (deriv F₁ t) t := (hF₁_deriv ht).differentiableAt.hasDerivAt
      have h2 : HasDerivAt F₂ (deriv F₂ t) t := (hF₂_deriv ht).differentiableAt.hasDerivAt
      have heq : F = fun s => F₁ s * F₂ s := funext hF_prod
      rw [heq]; exact h1.mul h2
    have hsum : deriv F t = deriv F₁ t * F₂ t + F₁ t * deriv F₂ t := hprod_d.deriv
    linarith [hF₁_ode ht]
  have hF_ode2 {t : ℝ} (ht : 0 < t) :
      q * F t * deriv (deriv F) t = p * (1 - p) * (deriv F t) ^ 2 := by
    have h1 : (∫ x, x * Real.exp (-t * x) ∂μ₁) * (∫ y, y * Real.exp (-t * y) ∂μ₂) =
        ∫ r : ℝ × ℝ, (r.1 * r.2) * Real.exp (-t * (r.1 + r.2)) ∂P := by
      rw [← integral_prod_mul (f := fun x => x * Real.exp (-t * x))
        (g := fun y => y * Real.exp (-t * y))]
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      have hexp : Real.exp (-t * r.1) * Real.exp (-t * r.2) = Real.exp (-t * (r.1 + r.2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        r.1 * Real.exp (-t * r.1) * (r.2 * Real.exp (-t * r.2))
          = r.1 * r.2 * (Real.exp (-t * r.1) * Real.exp (-t * r.2)) := by ring
        _ = r.1 * r.2 * Real.exp (-t * (r.1 + r.2)) := by rw [hexp]
    have h2 : ∫ r : ℝ × ℝ, (r.1 * r.2) * Real.exp (-t * (r.1 + r.2)) ∂P =
        ∫ s : ℝ × ℝ, (s.1 * (1 - s.1)) * (s.2 ^ 2 * Real.exp (-t * s.2)) ∂(β.prod Wlaw) := by
      change ∫ r : ℝ × ℝ, (r.1 * r.2) * Real.exp (-t * (r.1 + r.2)) ∂(μ₁.prod μ₂) = _
      rw [hrep, integral_map hsplit_meas.aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only [splitMap]
      have hsum : s.1 * s.2 + (1 - s.1) * s.2 = s.2 := by ring
      rw [hsum]; ring
    rw [h2, integral_prod_mul (f := fun b => b * (1 - b))
      (g := fun w => w ^ 2 * Real.exp (-t * w))] at h1
    have hprod_d : deriv F₁ t * deriv F₂ t = q * deriv (deriv F) t := by
      rw [(hF₁_deriv ht).deriv, (hF₂_deriv ht).deriv, (hF_deriv2 ht).deriv]
      linarith
    have hmul : (deriv F₁ t * F₂ t) * (F₁ t * deriv F₂ t) =
        p * (1 - p) * (deriv F t) ^ 2 := by
      rw [hF₁_ode ht, hF₂_ode ht]; ring
    calc
      q * F t * deriv (deriv F) t
        = (F₁ t * F₂ t) * (q * deriv (deriv F) t) := by rw [hF_prod t]; ring
      _ = (F₁ t * F₂ t) * (deriv F₁ t * deriv F₂ t) := by rw [← hprod_d]
      _ = (deriv F₁ t * F₂ t) * (F₁ t * deriv F₂ t) := by ring
      _ = p * (1 - p) * (deriv F t) ^ 2 := hmul
  -- Step 4: Solve `(-F / F')' = c := VarW / mW^2` on `(0, ∞)`.
  let c : ℝ := VarW / mW ^ 2
  let r : ℝ := mW / VarW
  let α : ℝ := mW ^ 2 / VarW
  have hc_pos : 0 < c := div_pos hVarW_pos (sq_pos_of_pos hmW_pos)
  have hr_pos : 0 < r := div_pos hmW_pos hVarW_pos
  have hα_pos : 0 < α := div_pos (sq_pos_of_pos hmW_pos) hVarW_pos
  let g : ℝ → ℝ := fun t => -F t / deriv F t - c * t
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g 0 t := fun t ht => by
    have hF'ne : deriv F t ≠ 0 := (hF'_neg ht).ne
    have h1 : HasDerivAt (fun s => -F s) (-deriv F t) t :=
      (hF_deriv ht).differentiableAt.hasDerivAt.neg
    have h2 : HasDerivAt (deriv F) (deriv (deriv F) t) t :=
      (hF_deriv2 ht).differentiableAt.hasDerivAt
    have hq_d := h1.div h2 hF'ne
    have hlin : HasDerivAt (fun s => c * s) (c * 1) t := (hasDerivAt_id t).const_mul c
    have hd := hq_d.sub hlin
    convert hd using 1
    have hode := hF_ode2 ht
    have hF'sq : (deriv F t) ^ 2 ≠ 0 := pow_ne_zero 2 hF'ne
    have hr' : p * (1 - p) - q = c * q := by
      dsimp only [c]
      field_simp [hq_pos.ne', hmW_pos.ne'] at hratio_eq ⊢
      linarith
    field_simp [hF'sq]
    have : F t * deriv (deriv F) t * q = p * (1 - p) * (deriv F t) ^ 2 := by linarith
    have hmulq : (0 * deriv F t ^ 2 - (-deriv F t ^ 2 - -(F t * deriv (deriv F) t) - deriv F t ^ 2 * c)) * q = 0 := by
      linear_combination -this - (deriv F t) ^ 2 * hr'
    have hzero := (mul_eq_zero.mp hmulq).resolve_right hq_pos.ne'
    linarith
  have hg_const : ∀ t ∈ Ioi (0 : ℝ), g t = 1 / mW := by
    have hconst_all : ∀ s ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ), g s = g t := fun s hs t ht =>
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun x hx => (hg_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hg_deriv x hx).deriv) hs ht
    have hg_tend : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (1 / mW)) := by
      have hF0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_laplace_zero_right haeW
      have hF'0 : Tendsto (fun t => -deriv F t) (𝓝[>] (0 : ℝ)) (𝓝 mW) := by
        have h1 := tendsto_laplace_neg_deriv_zero_right haeW hW1
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [(hF_deriv ht).deriv, neg_neg]
      have hquot : Tendsto (fun t => F t / (-deriv F t)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / mW)) :=
        hF0.div hF'0 hmW_pos.ne'
      have hlin : Tendsto (fun t : ℝ => c * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc_cont : Continuous (fun t : ℝ => c * t) := by fun_prop
        simpa only [mul_zero] using (hc_cont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hsub := hquot.sub hlin
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      dsimp only [g]; ring
    intro t ht
    have hev : g =ᶠ[𝓝[>] (0 : ℝ)] fun _ => g t := by
      filter_upwards [self_mem_nhdsWithin] with s hs using hconst_all s hs t ht
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hg_tend
  have hlogF_ode {t : ℝ} (ht : 0 < t) : deriv F t / F t = -α / (r + t) := by
    have hg_t := hg_const t ht
    dsimp only [g] at hg_t
    have hF'ne : deriv F t ≠ 0 := (hF'_neg ht).ne
    have hFne : F t ≠ 0 := (hF_pos ht).ne'
    have hrt : r + t ≠ 0 := (add_pos hr_pos ht).ne'
    have h1 : -F t / deriv F t = (r + t) / α := by
      have : 1 / mW + c * t = (r + t) / α := by
        dsimp only [c, r, α]
        field_simp [hmW_pos.ne', hVarW_pos.ne']
      linarith
    field_simp [hF'ne, hFne, hrt, hα_pos.ne'] at h1 ⊢
    linarith
  -- Step 5: Integrate `F₁' / F₁ = -(p α) / (r + t)` and `F₂' / F₂ = -((1-p) α) / (r + t)`.
  let a₁ : ℝ := p * α
  let a₂ : ℝ := (1 - p) * α
  have ha₁_pos : 0 < a₁ := mul_pos hp_pos hα_pos
  have ha₂_pos : 0 < a₂ := mul_pos h1mp_pos hα_pos
  have hsolve_laplace : ∀ (η : Measure ℝ) [IsProbabilityMeasure η],
      (∀ᵐ x ∂η, 0 ≤ x) →
      ∀ (a : ℝ), 0 < a →
      (∀ t : ℝ, 0 < t → deriv (fun s => ∫ x, Real.exp (-s * x) ∂η) t /
        (∫ x, Real.exp (-t * x) ∂η) = -a / (r + t)) →
      ∀ t : ℝ, 0 < t → ∫ x, Real.exp (-t * x) ∂η = (1 + t / r) ^ (-a) := by
    intro η _ haeη a ha hode_η
    let Φ : ℝ → ℝ := fun t => ∫ x, Real.exp (-t * x) ∂η
    let h : ℝ → ℝ := fun t => Φ t * (1 + t / r) ^ a
    have hΦ_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt Φ (deriv Φ t) t := by
      have hd := hasDerivAt_integral_pow_mul_exp_neg haeη 0 ht
      have hΦ_eq : Φ = fun s => ∫ x, x ^ 0 * Real.exp (-s * x) ∂η := by
        funext s; simp only [Φ, pow_zero, one_mul]
      rw [hΦ_eq]; exact hd.differentiableAt.hasDerivAt
    have hΦ_pos {t : ℝ} (ht : 0 < t) : 0 < Φ t := by
      dsimp only [Φ]
      rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (by simpa only [pow_zero, one_mul] using integrable_pow_mul_exp_neg_mul haeη ht 0)]
      have hsupp : Function.support (fun x : ℝ => Real.exp (-t * x)) = Set.univ := by
        ext x; simp [(Real.exp_pos _).ne']
      rw [hsupp, measure_univ]; exact zero_lt_one
    have hh_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h 0 t := fun t ht => by
      have ht' : 0 < t := ht
      have h1tr_pos : 0 < 1 + t / r := by positivity
      have hbase : HasDerivAt (fun s : ℝ => 1 + s / r) (1 / r) t := by
        simpa only [id_eq] using ((hasDerivAt_id t).div_const r).const_add 1
      have hrpow := hbase.rpow_const (p := a) (Or.inl h1tr_pos.ne')
      have hmul := (hΦ_deriv ht').mul hrpow
      convert hmul using 1
      have hrpow_id : (1 + t / r) ^ (a - 1) * (1 / r) = (1 + t / r) ^ a / (r + t) := by
        have h1 : (1 + t / r) ^ a = (1 + t / r) ^ (a - 1) * (1 + t / r) := by
          rw [← Real.rpow_add_one h1tr_pos.ne', sub_add_cancel]
        have hrt : r + t ≠ 0 := (add_pos hr_pos ht').ne'
        rw [h1]
        field_simp [hr_pos.ne', hrt]
      have hode : deriv Φ t / Φ t = -a / (r + t) := hode_η t ht'
      have hΦne : Φ t ≠ 0 := (hΦ_pos ht').ne'
      have hrt : r + t ≠ 0 := (add_pos hr_pos ht').ne'
      have hΦ' : deriv Φ t = -a * Φ t / (r + t) := by
        field_simp [hΦne, hrt] at hode ⊢; linarith
      calc
        (0 : ℝ) = (deriv Φ t + a * Φ t / (r + t)) * (1 + t / r) ^ a := by
          rw [hΦ']; field_simp [hrt]; ring
        _ = deriv Φ t * (1 + t / r) ^ a + Φ t * (a * ((1 + t / r) ^ a / (r + t))) := by ring
        _ = deriv Φ t * (1 + t / r) ^ a + Φ t * (a * ((1 + t / r) ^ (a - 1) * (1 / r))) := by
          rw [← hrpow_id]
        _ = deriv Φ t * (1 + t / r) ^ a + Φ t * (1 / r * a * (1 + t / r) ^ (a - 1)) := by ring
    have hh_const : ∀ s ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ), h s = h t := fun s hs t ht =>
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun x hx => (hh_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hh_deriv x hx).deriv) hs ht
    have hh_tend : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1 : Tendsto Φ (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_laplace_zero_right haeη
      have h2 : Tendsto (fun t : ℝ => (1 + t / r) ^ a) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hbase : Tendsto (fun t : ℝ => 1 + t / r) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have hc : Continuous (fun t : ℝ => 1 + t / r) := by fun_prop
          simpa only [zero_div, add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have hpow : ContinuousAt (fun x : ℝ => x ^ a) 1 :=
          Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)
        have hcomp : Tendsto (fun t : ℝ => (1 + t / r) ^ a) (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) ^ a)) :=
          hpow.tendsto.comp hbase
        rwa [Real.one_rpow] at hcomp
      simpa only [mul_one] using h1.mul h2
    intro t ht
    have hev : h =ᶠ[𝓝[>] (0 : ℝ)] fun _ => h t := by
      filter_upwards [self_mem_nhdsWithin] with s hs using hh_const s hs t ht
    have hht1 : h t = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hh_tend
    have h1tr_pos : 0 < 1 + t / r := by positivity
    dsimp only [h] at hht1
    rw [Real.rpow_neg h1tr_pos.le]
    exact eq_inv_of_mul_eq_one_left hht1
  have hF₁_eq : ∀ t : ℝ, 0 < t → F₁ t = (1 + t / r) ^ (-a₁) := by
    refine hsolve_laplace μ₁ hae₁ a₁ ha₁_pos fun t ht => ?_
    change deriv F₁ t / F₁ t = -a₁ / (r + t)
    have h1 := hF₁_ode ht
    have h2 := hlogF_ode ht
    have hF₁ne : F₁ t ≠ 0 := (hF₁_pos ht).ne'
    have hF₂ne : F₂ t ≠ 0 := (hF₂_pos ht).ne'
    have hFne : F t ≠ 0 := (hF_pos ht).ne'
    have hrt : r + t ≠ 0 := (add_pos hr_pos ht).ne'
    have hprod := hF_prod t
    dsimp only [a₁]
    field_simp [hF₁ne, hrt]
    have h2' : deriv F t * (r + t) = -α * F t := by
      field_simp [hFne, hrt] at h2; linarith
    have hmul : (deriv F₁ t * (r + t) - -(p * α) * F₁ t) * F₂ t = 0 := by
      linear_combination (r + t) * h1 + p * h2' - p * α * hprod
    have hzero := (mul_eq_zero.mp hmul).resolve_right hF₂ne
    linarith
  have hF₂_eq : ∀ t : ℝ, 0 < t → F₂ t = (1 + t / r) ^ (-a₂) := by
    refine hsolve_laplace μ₂ hae₂ a₂ ha₂_pos fun t ht => ?_
    change deriv F₂ t / F₂ t = -a₂ / (r + t)
    have h1 := hF₂_ode ht
    have h2 := hlogF_ode ht
    have hF₁ne : F₁ t ≠ 0 := (hF₁_pos ht).ne'
    have hF₂ne : F₂ t ≠ 0 := (hF₂_pos ht).ne'
    have hFne : F t ≠ 0 := (hF_pos ht).ne'
    have hrt : r + t ≠ 0 := (add_pos hr_pos ht).ne'
    have hprod := hF_prod t
    dsimp only [a₂]
    field_simp [hF₂ne, hrt]
    have h2' : deriv F t * (r + t) = -α * F t := by
      field_simp [hFne, hrt] at h2; linarith
    have hmul : (deriv F₂ t * (r + t) - -((1 - p) * α) * F₂ t) * F₁ t = 0 := by
      linear_combination (r + t) * h1 + (1 - p) * h2' - (1 - p) * α * hprod
    have hzero := (mul_eq_zero.mp hmul).resolve_right hF₁ne
    linarith
  -- Step 6: Conclude `μ₁ = gammaMeasure a₁ r` and `μ₂ = gammaMeasure a₂ r` by Laplace uniqueness.
  have : IsProbabilityMeasure (gammaMeasure a₁ r) := isProbabilityMeasure_gammaMeasure ha₁_pos hr_pos
  have : IsProbabilityMeasure (gammaMeasure a₂ r) := isProbabilityMeasure_gammaMeasure ha₂_pos hr_pos
  refine ⟨a₁, a₂, r, ha₁_pos, ha₂_pos, hr_pos, ?_, ?_⟩
  · refine eq_of_laplace_eventuallyEq_pos hμ₁_nn (gammaMeasure_Iio_zero a₁ r) zero_lt_one ?_
    filter_upwards [isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)] with t ht
    change F₁ t = _
    rw [hF₁_eq t ht, laplace_gammaMeasure ha₁_pos hr_pos (le_of_lt ht)]
  · refine eq_of_laplace_eventuallyEq_pos hμ₂_nn (gammaMeasure_Iio_zero a₂ r) zero_lt_one ?_
    filter_upwards [isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)] with t ht
    change F₂ t = _
    rw [hF₂_eq t ht, laplace_gammaMeasure ha₂_pos hr_pos (le_of_lt ht)]

end LatticeGrowth
