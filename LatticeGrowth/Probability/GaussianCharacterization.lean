module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Special-case Darmois–Skitovich Gaussian characterization

This module proves a self-contained finite-second-moment Gaussian characterization (used in the
full-support branch of Proposition `prop:cumulant-dichotomy`):
If `μ, ν` are probability measures on `ℝ` with finite second moments (`MemLp id 2`), `p ∈ (0, 1)`,
and under `μ.prod ν` the linear forms `R = (1 - p) X + p Y` and `V = X - Y` are independent, then
`μ = gaussianReal (𝔼[X]) (Var X)` and `ν = gaussianReal (𝔼[Y]) (Var Y)`.

No exponential moments and no global nonvanishing assumption on characteristic functions are
required: after centering and reflecting `Y` to `Z = -Y`, differentiating the characteristic
functions twice yields the exact ODE `A' = -Var(X)`, `B' = -Var(Y)` near zero, and the product
identities `X = R + p V`, `Z = (1 - p) V - R` propagate the Gaussian characteristic function from
`(-δ, δ)` to all of `ℝ` on expanding radii `δ / max(p, 1 - p)^k`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped Topology NNReal

namespace LatticeGrowth

/-! ### 1. First and second derivatives of `charFun` under finite second moments -/

private theorem hasDerivAt_charFun_of_memLp_one {η : Measure ℝ} [IsProbabilityMeasure η]
    (h1 : Integrable id η) (t : ℝ) :
    HasDerivAt (charFun η) (I * ∫ x, (x : ℂ) * cexp ((t : ℂ) * (x : ℂ) * I) ∂η) t := by
  have hchar : charFun η = fun s : ℝ => ∫ x : ℝ, cexp ((s : ℂ) * (x : ℂ) * I) ∂η := by
    funext s
    rw [charFun_apply_real]
  rw [hchar]
  have hF_meas : ∀ᶠ (s : ℝ) in 𝓝 t, AEStronglyMeasurable (fun x : ℝ => cexp ((s : ℂ) * (x : ℂ) * I)) η :=
    Filter.Eventually.of_forall fun s => by fun_prop
  have hF_int : Integrable (fun x : ℝ => cexp ((t : ℂ) * (x : ℂ) * I)) η := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Complex.norm_exp]
    have hre : ((t : ℂ) * (x : ℂ) * I).re = 0 := by simp
    rw [hre, Real.exp_zero]
  have hF'_meas : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) * I * cexp ((t : ℂ) * (x : ℂ) * I)) η := by
    fun_prop
  have hbound : ∀ᵐ (x : ℝ) ∂η, ∀ s ∈ Metric.ball t 1,
      ‖(x : ℂ) * I * cexp ((s : ℂ) * (x : ℂ) * I)‖ ≤ ‖x‖ :=
    ae_of_all _ fun x s _ => by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_exp]
      have hre : ((s : ℂ) * (x : ℂ) * I).re = 0 := by simp
      rw [hre, Real.exp_zero, mul_one]
  have hderiv : ∀ᵐ (x : ℝ) ∂η, ∀ s ∈ Metric.ball t 1,
      HasDerivAt (fun u : ℝ => cexp ((u : ℂ) * (x : ℂ) * I))
        ((x : ℂ) * I * cexp ((s : ℂ) * (x : ℂ) * I)) s :=
    ae_of_all _ fun x s _ => by
      have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * ((x : ℂ) * I)) (1 * ((x : ℂ) * I)) s :=
        (Complex.ofRealCLM.hasDerivAt).mul_const ((x : ℂ) * I)
      have h1' : HasDerivAt (fun u : ℝ => (u : ℂ) * (x : ℂ) * I) ((x : ℂ) * I) s := by
        simpa only [one_mul, mul_assoc] using hlin
      simpa only [mul_comm (cexp _)] using h1'.cexp
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
    hF_meas hF_int hF'_meas hbound h1.norm hderiv).2
  convert hd using 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

private theorem hasDerivAt_integral_mul_cexp_of_memLp_two {η : Measure ℝ} [IsProbabilityMeasure η]
    (h2 : MemLp id 2 η) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x : ℝ, (x : ℂ) * cexp ((s : ℂ) * (x : ℂ) * I) ∂η)
      (I * ∫ x : ℝ, ((x : ℂ) ^ 2) * cexp ((t : ℂ) * (x : ℂ) * I) ∂η) t := by
  have h1 : Integrable id η := h2.integrable (by norm_num)
  have hF_meas : ∀ᶠ (s : ℝ) in 𝓝 t,
      AEStronglyMeasurable (fun x : ℝ => (x : ℂ) * cexp ((s : ℂ) * (x : ℂ) * I)) η :=
    Filter.Eventually.of_forall fun s => by fun_prop
  have hF_int : Integrable (fun x : ℝ => (x : ℂ) * cexp ((t : ℂ) * (x : ℂ) * I)) η := by
    refine h1.norm.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_exp]
    have hre : ((t : ℂ) * (x : ℂ) * I).re = 0 := by simp
    rw [hre, Real.exp_zero, mul_one]; rfl
  have hF'_meas : AEStronglyMeasurable
      (fun x : ℝ => ((x : ℂ) ^ 2) * I * cexp ((t : ℂ) * (x : ℂ) * I)) η := by fun_prop
  have hbound : ∀ᵐ (x : ℝ) ∂η, ∀ s ∈ Metric.ball t 1,
      ‖((x : ℂ) ^ 2) * I * cexp ((s : ℂ) * (x : ℂ) * I)‖ ≤ x ^ 2 :=
    ae_of_all _ fun x s _ => by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_I, mul_one,
        Complex.norm_exp]
      have hre : ((s : ℂ) * (x : ℂ) * I).re = 0 := by simp
      rw [hre, Real.exp_zero, mul_one, Real.norm_eq_abs, sq_abs]
  have hderiv : ∀ᵐ (x : ℝ) ∂η, ∀ s ∈ Metric.ball t 1,
      HasDerivAt (fun u : ℝ => (x : ℂ) * cexp ((u : ℂ) * (x : ℂ) * I))
        (((x : ℂ) ^ 2) * I * cexp ((s : ℂ) * (x : ℂ) * I)) s :=
    ae_of_all _ fun x s _ => by
      have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * ((x : ℂ) * I)) (1 * ((x : ℂ) * I)) s :=
        (Complex.ofRealCLM.hasDerivAt).mul_const ((x : ℂ) * I)
      have h1' : HasDerivAt (fun u : ℝ => (u : ℂ) * (x : ℂ) * I) ((x : ℂ) * I) s := by
        simpa only [one_mul, mul_assoc] using hlin
      have h2' := (h1'.cexp).const_mul (x : ℂ)
      convert h2' using 1
      ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
    hF_meas hF_int hF'_meas hbound h2.integrable_sq hderiv).2
  convert hd using 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

private theorem hasDerivAt_deriv_charFun_of_memLp_two {η : Measure ℝ} [IsProbabilityMeasure η]
    (h2 : MemLp id 2 η) (t : ℝ) :
    HasDerivAt (deriv (charFun η))
      (-(∫ x : ℝ, ((x : ℂ) ^ 2) * cexp ((t : ℂ) * (x : ℂ) * I) ∂η)) t := by
  have h1 : Integrable id η := h2.integrable (by norm_num)
  have hderiv_eq : deriv (charFun η) =
      fun s : ℝ => I * ∫ x : ℝ, (x : ℂ) * cexp ((s : ℂ) * (x : ℂ) * I) ∂η :=
    funext fun s => (hasDerivAt_charFun_of_memLp_one h1 s).deriv
  rw [hderiv_eq]
  have hd := (hasDerivAt_integral_mul_cexp_of_memLp_two h2 t).const_mul I
  convert hd using 1
  rw [← mul_assoc, I_mul_I, neg_one_mul]

private theorem integral_mul_cexp_eq_neg_I_mul_deriv {η : Measure ℝ} [IsProbabilityMeasure η]
    (h1 : Integrable id η) (t : ℝ) :
    (∫ x : ℝ, (x : ℂ) * cexp ((t : ℂ) * (x : ℂ) * I) ∂η) = -I * deriv (charFun η) t := by
  rw [(hasDerivAt_charFun_of_memLp_one h1 t).deriv, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]

private theorem integral_sq_mul_cexp_eq_neg_deriv2 {η : Measure ℝ} [IsProbabilityMeasure η]
    (h2 : MemLp id 2 η) (t : ℝ) :
    (∫ x : ℝ, ((x : ℂ) ^ 2) * cexp ((t : ℂ) * (x : ℂ) * I) ∂η) = -deriv (deriv (charFun η)) t := by
  rw [(hasDerivAt_deriv_charFun_of_memLp_two h2 t).deriv, neg_neg]

/-! ### 2. Centered special-case Darmois–Skitovich -/

private theorem charFun_eq_cexp_of_indep_linear_centered
    {μ₀ ν₀ : Measure ℝ} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    (hμ2 : MemLp id 2 μ₀) (hν2 : MemLp id 2 ν₀)
    (hμ0 : (∫ x, x ∂μ₀) = 0) (hν0 : (∫ z, z ∂ν₀) = 0)
    {p : ℝ} (hp_pos : 0 < p) (hp_lt1 : p < 1)
    (hind : IndepFun (fun q : ℝ × ℝ => (1 - p) * q.1 - p * q.2)
      (fun q : ℝ × ℝ => q.1 + q.2) (μ₀.prod ν₀)) :
    let a : ℝ := ∫ x, x ^ 2 ∂μ₀
    let b : ℝ := ∫ z, z ^ 2 ∂ν₀
    (∀ t : ℝ, charFun μ₀ t = cexp (-(a : ℂ) * (t : ℂ) ^ 2 / 2)) ∧
    (∀ t : ℝ, charFun ν₀ t = cexp (-(b : ℂ) * (t : ℂ) ^ 2 / 2)) := by
  intro a b
  let u : ℝ := 1 - p
  have hu_pos : 0 < u := by dsimp [u]; linarith only [hp_lt1]
  have hu_lt1 : u < 1 := by dsimp [u]; linarith only [hp_pos]
  have hup : u + p = 1 := by dsimp [u]; ring
  let P : Measure (ℝ × ℝ) := μ₀.prod ν₀
  let R : ℝ × ℝ → ℝ := fun q => u * q.1 - p * q.2
  let V : ℝ × ℝ → ℝ := fun q => q.1 + q.2
  have hμ1 : Integrable id μ₀ := hμ2.integrable (by norm_num)
  have hν1 : Integrable id ν₀ := hν2.integrable (by norm_num)
  -- Step 1: Moment identities under `P`: `𝔼[R] = 0`, `𝔼[R V] = 0 ⇒ u a = p b`, `𝔼[R^2] = u^2 a + p^2 b`.
  have hR_int : Integrable R P :=
    ((measurePreserving_fst.hasLaw.integrable hμ1).const_mul u).sub
      ((measurePreserving_snd.hasLaw.integrable hν1).const_mul p)
  have hR_mean : (∫ q, R q ∂P) = 0 := by
    dsimp only [R]
    rw [integral_sub ((measurePreserving_fst.hasLaw.integrable hμ1).const_mul u)
      ((measurePreserving_snd.hasLaw.integrable hν1).const_mul p),
      integral_const_mul, integral_const_mul,
      measurePreserving_fst.hasLaw.integral_eq, measurePreserving_snd.hasLaw.integral_eq,
      hμ0, hν0, mul_zero, mul_zero, sub_self]
  have hR_mem2 : MemLp R 2 P :=
    ((measurePreserving_fst.hasLaw.memLp hμ2).const_mul u).sub
      ((measurePreserving_snd.hasLaw.memLp hν2).const_mul p)
  have hV_mem2 : MemLp V 2 P :=
    (measurePreserving_fst.hasLaw.memLp hμ2).add (measurePreserving_snd.hasLaw.memLp hν2)
  have hV_mean : (∫ q, V q ∂P) = 0 := by
    dsimp only [V]
    rw [integral_add (measurePreserving_fst.hasLaw.integrable hμ1)
      (measurePreserving_snd.hasLaw.integrable hν1),
      measurePreserving_fst.hasLaw.integral_eq, measurePreserving_snd.hasLaw.integral_eq,
      hμ0, hν0, add_zero]
  have hu_a_eq_pb : u * a = p * b := by
    have hRV0 : (∫ q, R q * V q ∂P) = 0 := by
      rw [hind.integral_fun_mul_eq_mul_integral hR_mem2.aestronglyMeasurable hV_mem2.aestronglyMeasurable,
        hR_mean, zero_mul]
    have hfun : (fun q : ℝ × ℝ => R q * V q) =
        fun q => (u * q.1 ^ 2 + (u - p) * (q.1 * q.2)) - p * q.2 ^ 2 := by
      funext q; dsimp [R, V]; ring
    have hfst2 : Integrable (fun q : ℝ × ℝ => q.1 ^ 2) P :=
      (measurePreserving_fst.hasLaw.memLp hμ2).integrable_sq
    have hsnd2 : Integrable (fun q : ℝ × ℝ => q.2 ^ 2) P :=
      (measurePreserving_snd.hasLaw.memLp hν2).integrable_sq
    have hcross : Integrable (fun q : ℝ × ℝ => q.1 * q.2) P := hμ1.mul_prod hν1
    have h12 : Integrable (fun q : ℝ × ℝ => u * q.1 ^ 2 + (u - p) * (q.1 * q.2)) P :=
      (hfst2.const_mul u).add (hcross.const_mul (u - p))
    rw [hfun, integral_sub h12 (hsnd2.const_mul p),
      integral_add (hfst2.const_mul u) (hcross.const_mul (u - p)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_prod_mul (f := fun x : ℝ => x) (g := fun z : ℝ => z), hμ0, hν0, mul_zero, mul_zero,
      add_zero] at hRV0
    have ha_eq : (∫ q : ℝ × ℝ, q.1 ^ 2 ∂P) = a :=
      measurePreserving_fst.hasLaw.integral_comp (continuous_pow 2).aestronglyMeasurable
    have hb_eq : (∫ q : ℝ × ℝ, q.2 ^ 2 ∂P) = b :=
      measurePreserving_snd.hasLaw.integral_comp (continuous_pow 2).aestronglyMeasurable
    rw [ha_eq, hb_eq] at hRV0
    linarith only [hRV0]
  have hR_sq_mean : (∫ q, (R q) ^ 2 ∂P) = u ^ 2 * a + p ^ 2 * b := by
    have hfun : (fun q : ℝ × ℝ => (R q) ^ 2) =
        fun q => (u ^ 2 * q.1 ^ 2 - (2 * u * p) * (q.1 * q.2)) + p ^ 2 * q.2 ^ 2 := by
      funext q; dsimp [R]; ring
    have hfst2 : Integrable (fun q : ℝ × ℝ => q.1 ^ 2) P :=
      (measurePreserving_fst.hasLaw.memLp hμ2).integrable_sq
    have hsnd2 : Integrable (fun q : ℝ × ℝ => q.2 ^ 2) P :=
      (measurePreserving_snd.hasLaw.memLp hν2).integrable_sq
    have hcross : Integrable (fun q : ℝ × ℝ => q.1 * q.2) P := hμ1.mul_prod hν1
    have h12 : Integrable (fun q : ℝ × ℝ => u ^ 2 * q.1 ^ 2 - (2 * u * p) * (q.1 * q.2)) P :=
      (hfst2.const_mul (u ^ 2)).sub (hcross.const_mul (2 * u * p))
    rw [hfun, integral_add h12 (hsnd2.const_mul (p ^ 2)),
      integral_sub (hfst2.const_mul (u ^ 2)) (hcross.const_mul (2 * u * p)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_prod_mul (f := fun x : ℝ => x) (g := fun z : ℝ => z), hμ0, hν0, mul_zero, mul_zero,
      sub_zero]
    have ha_eq : (∫ q : ℝ × ℝ, q.1 ^ 2 ∂P) = a :=
      measurePreserving_fst.hasLaw.integral_comp (continuous_pow 2).aestronglyMeasurable
    have hb_eq : (∫ q : ℝ × ℝ, q.2 ^ 2 ∂P) = b :=
      measurePreserving_snd.hasLaw.integral_comp (continuous_pow 2).aestronglyMeasurable
    rw [ha_eq, hb_eq]
  -- Step 2: Local nonvanishing neighborhood `(-δ, δ)` of `0` and ODE for `A = φ_X'/φ_X`, `B = φ_Z'/φ_Z`.
  let φX : ℝ → ℂ := charFun μ₀
  let φZ : ℝ → ℂ := charFun ν₀
  have hφX_eq (t : ℝ) : φX t = ∫ x : ℝ, cexp ((t : ℂ) * (x : ℂ) * I) ∂μ₀ := by
    dsimp [φX]; rw [charFun_apply_real]
  have hφZ_eq (t : ℝ) : φZ t = ∫ z : ℝ, cexp ((t : ℂ) * (z : ℂ) * I) ∂ν₀ := by
    dsimp [φZ]; rw [charFun_apply_real]
  have hφX_cont : Continuous φX :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_charFun_of_memLp_one hμ1 t).continuousAt
  have hφZ_cont : Continuous φZ :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_charFun_of_memLp_one hν1 t).continuousAt
  have hφX0 : φX 0 = 1 := by simp [φX, charFun_zero]
  have hφZ0 : φZ 0 = 1 := by simp [φZ, charFun_zero]
  have hne0_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), φX t ≠ 0 ∧ φZ t ≠ 0 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), φX t ≠ 0 :=
      (hφX_cont.continuousAt.eventually_ne (by rw [hφX0]; exact one_ne_zero))
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), φZ t ≠ 0 :=
      (hφZ_cont.continuousAt.eventually_ne (by rw [hφZ0]; exact one_ne_zero))
    exact h1.and h2
  obtain ⟨δ, hδ_pos, hδ_ne⟩ := Metric.eventually_nhds_iff.mp hne0_nhds
  have hne_Ioo : ∀ t ∈ Ioo (-δ) δ, φX t ≠ 0 ∧ φZ t ≠ 0 := fun t ht =>
    hδ_ne (by rw [Real.dist_eq, sub_zero]; exact abs_lt.mpr ht)
  let A : ℝ → ℂ := fun t => deriv φX t / φX t
  let B : ℝ → ℂ := fun t => deriv φZ t / φZ t
  -- Factor `𝔼[R e^{itV}] = 0` to get `u A = p B` on `(-δ, δ)`.
  have huA_eq_pB : ∀ t ∈ Ioo (-δ) δ, (u : ℂ) * A t = (p : ℂ) * B t := by
    intro t ht
    obtain ⟨hXne, hZne⟩ := hne_Ioo t ht
    have hleft : (∫ q, (R q : ℂ) * cexp ((t : ℂ) * (V q : ℂ) * I) ∂P) = 0 := by
      have hindC : IndepFun (fun q => (R q : ℂ)) (fun q => cexp ((t : ℂ) * (V q : ℂ) * I)) P :=
        hind.comp (φ := fun r : ℝ => (r : ℂ)) (ψ := fun v : ℝ => cexp ((t : ℂ) * (v : ℂ) * I))
          Complex.continuous_ofReal.measurable (by fun_prop)
      rw [hindC.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)]
      have hRc : (∫ q, (R q : ℂ) ∂P) = 0 := by
        have := Complex.ofRealCLM.integral_comp_comm hR_int
        simpa only [Complex.ofRealCLM_apply, hR_mean, ofReal_zero] using this
      rw [hRc, zero_mul]
    have hright : (∫ q, (R q : ℂ) * cexp ((t : ℂ) * (V q : ℂ) * I) ∂P) =
        (-I) * ((u : ℂ) * deriv φX t * φZ t - (p : ℂ) * φX t * deriv φZ t) := by
      have hsplit : (fun q : ℝ × ℝ => (R q : ℂ) * cexp ((t : ℂ) * (V q : ℂ) * I)) =
          fun q => (u : ℂ) * (((q.1 : ℂ) * cexp ((t : ℂ) * (q.1 : ℂ) * I)) * cexp ((t : ℂ) * (q.2 : ℂ) * I)) -
            (p : ℂ) * (cexp ((t : ℂ) * (q.1 : ℂ) * I) * ((q.2 : ℂ) * cexp ((t : ℂ) * (q.2 : ℂ) * I))) := by
        funext q
        have he : cexp ((t : ℂ) * (V q : ℂ) * I) =
            cexp ((t : ℂ) * (q.1 : ℂ) * I) * cexp ((t : ℂ) * (q.2 : ℂ) * I) := by
          dsimp [V]; rw [ofReal_add, ← Complex.exp_add]; congr 1; ring
        rw [he]; dsimp [R]; push_cast; ring
      have hint_eX : Integrable (fun x : ℝ => cexp ((t : ℂ) * (x : ℂ) * I)) μ₀ :=
        (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => by
          rw [Complex.norm_exp]; simp)
      have hint_eZ : Integrable (fun z : ℝ => cexp ((t : ℂ) * (z : ℂ) * I)) ν₀ :=
        (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z => by
          rw [Complex.norm_exp]; simp)
      have hint_xeX : Integrable (fun x : ℝ => (x : ℂ) * cexp ((t : ℂ) * (x : ℂ) * I)) μ₀ :=
        hμ1.norm.mono' (by fun_prop) (ae_of_all _ fun x => by
          rw [norm_mul, Complex.norm_real, Complex.norm_exp]; simp)
      have hint_zeZ : Integrable (fun z : ℝ => (z : ℂ) * cexp ((t : ℂ) * (z : ℂ) * I)) ν₀ :=
        hν1.norm.mono' (by fun_prop) (ae_of_all _ fun z => by
          rw [norm_mul, Complex.norm_real, Complex.norm_exp]; simp)
      rw [hsplit, integral_sub ((hint_xeX.mul_prod hint_eZ).const_mul _) ((hint_eX.mul_prod hint_zeZ).const_mul _),
        integral_const_mul, integral_const_mul,
        integral_prod_mul (f := fun x : ℝ => (x : ℂ) * cexp ((t : ℂ) * (x : ℂ) * I))
          (g := fun z : ℝ => cexp ((t : ℂ) * (z : ℂ) * I)),
        integral_prod_mul (f := fun x : ℝ => cexp ((t : ℂ) * (x : ℂ) * I))
          (g := fun z : ℝ => (z : ℂ) * cexp ((t : ℂ) * (z : ℂ) * I)),
        integral_mul_cexp_eq_neg_I_mul_deriv hμ1 t, integral_mul_cexp_eq_neg_I_mul_deriv hν1 t,
        ← hφX_eq t, ← hφZ_eq t]
      ring
    have hzero : (u : ℂ) * deriv φX t * φZ t - (p : ℂ) * φX t * deriv φZ t = 0 := by
      have h := hleft.symm.trans hright
      rcases mul_eq_zero.mp h.symm with hI | h0
      · exact absurd hI (neg_ne_zero.mpr Complex.I_ne_zero)
      · exact h0
    dsimp only [A, B]
    field_simp [hXne, hZne]
    linear_combination hzero
  -- Factor `𝔼[R^2 e^{itV}] = (u^2 a + p^2 b) φ_X φ_Z` to get `u^2 A' + p^2 B' = -(u^2 a + p^2 b)`.
  have hA_deriv : ∀ t ∈ Ioo (-δ) δ, HasDerivAt A (deriv (deriv φX) t / φX t - (A t) ^ 2) t := by
    intro t ht
    obtain ⟨hXne, _⟩ := hne_Ioo t ht
    have h1 := hasDerivAt_charFun_of_memLp_one hμ1 t
    have h2 := hasDerivAt_deriv_charFun_of_memLp_two hμ2 t
    have h1' : HasDerivAt φX (deriv φX t) t := by rwa [h1.deriv]
    have h2' : HasDerivAt (deriv φX) (deriv (deriv φX) t) t := by rwa [h2.deriv]
    have hq := h2'.div h1' hXne
    convert hq using 1
    dsimp only [A]; field_simp [hXne]
  have hB_deriv : ∀ t ∈ Ioo (-δ) δ, HasDerivAt B (deriv (deriv φZ) t / φZ t - (B t) ^ 2) t := by
    intro t ht
    obtain ⟨_, hZne⟩ := hne_Ioo t ht
    have h1 := hasDerivAt_charFun_of_memLp_one hν1 t
    have h2 := hasDerivAt_deriv_charFun_of_memLp_two hν2 t
    have h1' : HasDerivAt φZ (deriv φZ t) t := by rwa [h1.deriv]
    have h2' : HasDerivAt (deriv φZ) (deriv (deriv φZ) t) t := by rwa [h2.deriv]
    have hq := h2'.div h1' hZne
    convert hq using 1
    dsimp only [B]; field_simp [hZne]
  have hODE : ∀ t ∈ Ioo (-δ) δ,
      (u : ℂ) ^ 2 * deriv A t + (p : ℂ) ^ 2 * deriv B t = -(((u ^ 2 * a + p ^ 2 * b : ℝ) : ℂ)) := by
    intro t ht
    obtain ⟨hXne, hZne⟩ := hne_Ioo t ht
    have hint_eX : Integrable (fun x : ℝ => cexp ((t : ℂ) * (x : ℂ) * I)) μ₀ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => by
        rw [Complex.norm_exp]; simp)
    have hint_eZ : Integrable (fun z : ℝ => cexp ((t : ℂ) * (z : ℂ) * I)) ν₀ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z => by
        rw [Complex.norm_exp]; simp)
    have hint_xeX : Integrable (fun x : ℝ => (x : ℂ) * cexp ((t : ℂ) * (x : ℂ) * I)) μ₀ :=
      hμ1.norm.mono' (by fun_prop) (ae_of_all _ fun x => by
        rw [norm_mul, Complex.norm_real, Complex.norm_exp]; simp)
    have hint_zeZ : Integrable (fun z : ℝ => (z : ℂ) * cexp ((t : ℂ) * (z : ℂ) * I)) ν₀ :=
      hν1.norm.mono' (by fun_prop) (ae_of_all _ fun z => by
        rw [norm_mul, Complex.norm_real, Complex.norm_exp]; simp)
    have hint_x2eX : Integrable (fun x : ℝ => ((x : ℂ) ^ 2) * cexp ((t : ℂ) * (x : ℂ) * I)) μ₀ :=
      hμ2.integrable_sq.mono' (by fun_prop) (ae_of_all _ fun x => by
        rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs, sq_abs]; simp)
    have hint_z2eZ : Integrable (fun z : ℝ => ((z : ℂ) ^ 2) * cexp ((t : ℂ) * (z : ℂ) * I)) ν₀ :=
      hν2.integrable_sq.mono' (by fun_prop) (ae_of_all _ fun z => by
        rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs, sq_abs]; simp)
    have hleft : (∫ q, ((R q : ℂ) ^ 2) * cexp ((t : ℂ) * (V q : ℂ) * I) ∂P) =
        ((u ^ 2 * a + p ^ 2 * b : ℝ) : ℂ) * (φX t * φZ t) := by
      have hindC : IndepFun (fun q => (R q : ℂ) ^ 2) (fun q => cexp ((t : ℂ) * (V q : ℂ) * I)) P :=
        hind.comp (φ := fun r : ℝ => (r : ℂ) ^ 2) (ψ := fun v : ℝ => cexp ((t : ℂ) * (v : ℂ) * I))
          (Complex.continuous_ofReal.pow 2).measurable (by fun_prop)
      rw [hindC.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)]
      have hR2c : (∫ q, (R q : ℂ) ^ 2 ∂P) = ((u ^ 2 * a + p ^ 2 * b : ℝ) : ℂ) := by
        have hrew : (fun q => (R q : ℂ) ^ 2) = fun q => (((R q) ^ 2 : ℝ) : ℂ) := by funext q; push_cast; rfl
        rw [hrew]
        have := Complex.ofRealCLM.integral_comp_comm hR_mem2.integrable_sq
        simpa only [Complex.ofRealCLM_apply, hR_sq_mean] using this
      have hVc : (∫ q, cexp ((t : ℂ) * (V q : ℂ) * I) ∂P) = φX t * φZ t := by
        have he : (fun q : ℝ × ℝ => cexp ((t : ℂ) * (V q : ℂ) * I)) =
            fun q => cexp ((t : ℂ) * (q.1 : ℂ) * I) * cexp ((t : ℂ) * (q.2 : ℂ) * I) := by
          funext q; dsimp [V]; rw [ofReal_add, ← Complex.exp_add]; congr 1; ring
        rw [he, integral_prod_mul (f := fun x : ℝ => cexp ((t : ℂ) * (x : ℂ) * I))
          (g := fun z : ℝ => cexp ((t : ℂ) * (z : ℂ) * I)), ← hφX_eq t, ← hφZ_eq t]
      rw [hR2c, hVc]
    have hright : (∫ q, ((R q : ℂ) ^ 2) * cexp ((t : ℂ) * (V q : ℂ) * I) ∂P) =
        -((u : ℂ) ^ 2 * deriv (deriv φX) t * φZ t) +
          2 * (u : ℂ) * (p : ℂ) * deriv φX t * deriv φZ t -
          (p : ℂ) ^ 2 * φX t * deriv (deriv φZ) t := by
      have hsplit : (fun q : ℝ × ℝ => ((R q : ℂ) ^ 2) * cexp ((t : ℂ) * (V q : ℂ) * I)) =
          fun q => ((u : ℂ) ^ 2 * ((((q.1 : ℂ) ^ 2) * cexp ((t : ℂ) * (q.1 : ℂ) * I)) * cexp ((t : ℂ) * (q.2 : ℂ) * I)) -
            (2 * (u : ℂ) * (p : ℂ)) * (((q.1 : ℂ) * cexp ((t : ℂ) * (q.1 : ℂ) * I)) * ((q.2 : ℂ) * cexp ((t : ℂ) * (q.2 : ℂ) * I)))) +
            (p : ℂ) ^ 2 * (cexp ((t : ℂ) * (q.1 : ℂ) * I) * (((q.2 : ℂ) ^ 2) * cexp ((t : ℂ) * (q.2 : ℂ) * I))) := by
        funext q
        have he : cexp ((t : ℂ) * (V q : ℂ) * I) =
            cexp ((t : ℂ) * (q.1 : ℂ) * I) * cexp ((t : ℂ) * (q.2 : ℂ) * I) := by
          dsimp [V]; rw [ofReal_add, ← Complex.exp_add]; congr 1; ring
        rw [he]; dsimp [R]; push_cast; ring
      have h12 : Integrable (fun q : ℝ × ℝ =>
          (u : ℂ) ^ 2 * ((((q.1 : ℂ) ^ 2) * cexp ((t : ℂ) * (q.1 : ℂ) * I)) * cexp ((t : ℂ) * (q.2 : ℂ) * I)) -
          (2 * (u : ℂ) * (p : ℂ)) * (((q.1 : ℂ) * cexp ((t : ℂ) * (q.1 : ℂ) * I)) * ((q.2 : ℂ) * cexp ((t : ℂ) * (q.2 : ℂ) * I)))) P :=
        ((hint_x2eX.mul_prod hint_eZ).const_mul _).sub ((hint_xeX.mul_prod hint_zeZ).const_mul _)
      rw [hsplit, integral_add h12 ((hint_eX.mul_prod hint_z2eZ).const_mul _),
        integral_sub ((hint_x2eX.mul_prod hint_eZ).const_mul _) ((hint_xeX.mul_prod hint_zeZ).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_prod_mul (f := fun x : ℝ => ((x : ℂ) ^ 2) * cexp ((t : ℂ) * (x : ℂ) * I))
          (g := fun z : ℝ => cexp ((t : ℂ) * (z : ℂ) * I)),
        integral_prod_mul (f := fun x : ℝ => (x : ℂ) * cexp ((t : ℂ) * (x : ℂ) * I))
          (g := fun z : ℝ => (z : ℂ) * cexp ((t : ℂ) * (z : ℂ) * I)),
        integral_prod_mul (f := fun x : ℝ => cexp ((t : ℂ) * (x : ℂ) * I))
          (g := fun z : ℝ => ((z : ℂ) ^ 2) * cexp ((t : ℂ) * (z : ℂ) * I)),
        integral_sq_mul_cexp_eq_neg_deriv2 hμ2 t, integral_sq_mul_cexp_eq_neg_deriv2 hν2 t,
        integral_mul_cexp_eq_neg_I_mul_deriv hμ1 t, integral_mul_cexp_eq_neg_I_mul_deriv hν1 t,
        ← hφX_eq t, ← hφZ_eq t]
      have hII : (-I) * (-I) = (-1 : ℂ) := by rw [neg_mul_neg, I_mul_I]
      linear_combination (2 * (u : ℂ) * (p : ℂ) * deriv φX t * deriv φZ t) * (-hII)
    have hdiv := hleft.symm.trans hright
    rw [(hA_deriv t ht).deriv, (hB_deriv t ht).deriv]
    have hAB := huA_eq_pB t ht
    have hsq0 : ((u : ℂ) * A t - (p : ℂ) * B t) ^ 2 = 0 := by rw [hAB, sub_self, zero_pow two_ne_zero]
    dsimp only [A, B] at hsq0 ⊢
    field_simp [hXne, hZne] at hsq0 ⊢
    linear_combination (φX t * φZ t) * hdiv - hsq0
  -- Differentiate `u A = p B` on `(-δ, δ)` to solve `A' = -a` and `B' = -b`.
  have hAB_deriv : ∀ t ∈ Ioo (-δ) δ, (u : ℂ) * deriv A t = (p : ℂ) * deriv B t := by
    intro t ht
    have hev : (fun s => (u : ℂ) * A s) =ᶠ[𝓝 t] fun s => (p : ℂ) * B s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using huA_eq_pB s hs
    have hd := hev.deriv.eq_of_nhds
    rw [deriv_const_mul _ (hA_deriv t ht).differentiableAt,
      deriv_const_mul _ (hB_deriv t ht).differentiableAt] at hd
    exact hd
  have hA'_eq : ∀ t ∈ Ioo (-δ) δ, deriv A t = -(a : ℂ) := by
    intro t ht
    have h1 := hODE t ht
    have h2 := hAB_deriv t ht
    have hupC : (u : ℂ) + (p : ℂ) = 1 := by exact_mod_cast hup
    have huab : (u : ℂ) * (a : ℂ) = (p : ℂ) * (b : ℂ) := by exact_mod_cast hu_a_eq_pb
    have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu_pos.ne'
    have hcalc : (u : ℂ) * deriv A t = -((u : ℂ) * (a : ℂ)) := by
      push_cast at h1
      linear_combination h1 + (p : ℂ) * h2 - (u : ℂ) * deriv A t * hupC + (p : ℂ) * huab -
        (u : ℂ) * (a : ℂ) * hupC
    exact mul_left_cancel₀ hu_ne (by linear_combination hcalc)
  have hB'_eq : ∀ t ∈ Ioo (-δ) δ, deriv B t = -(b : ℂ) := by
    intro t ht
    have h2 := hAB_deriv t ht
    rw [hA'_eq t ht] at h2
    have huab : (u : ℂ) * (a : ℂ) = (p : ℂ) * (b : ℂ) := by exact_mod_cast hu_a_eq_pb
    have hp_ne : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp_pos.ne'
    exact mul_left_cancel₀ hp_ne (by linear_combination -h2 - huab)
  -- Step 3: Integrate `A' = -a` and `B' = -b` to get `φX(t) = exp(-a t^2 / 2)` and `φZ(t) = exp(-b t^2 / 2)` on `(-δ, δ)`.
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith only [hδ_pos], hδ_pos⟩
  have hA_eq : ∀ t ∈ Ioo (-δ) δ, A t = -(a : ℂ) * (t : ℂ) := by
    intro t ht
    let f : ℝ → ℂ := fun s => A s + (a : ℂ) * (s : ℂ)
    have hf_diff : DifferentiableOn ℝ f (Ioo (-δ) δ) := fun s hs =>
      ((hA_deriv s hs).differentiableAt.add
        (Complex.ofRealCLM.differentiableAt.const_mul (a : ℂ))).differentiableWithinAt
    have hf_deriv : EqOn (deriv f) 0 (Ioo (-δ) δ) := fun s hs => by
      have hd : HasDerivAt f (deriv A s + (a : ℂ)) s := by
        have h1 : HasDerivAt A (deriv A s) s := (hA_deriv s hs).differentiableAt.hasDerivAt
        have h2 : HasDerivAt (fun r : ℝ => (a : ℂ) * (r : ℂ)) ((a : ℂ) * 1) s :=
          Complex.ofRealCLM.hasDerivAt.const_mul (a : ℂ)
        have h12 := h1.add h2
        rw [mul_one] at h12
        exact h12
      show deriv f s = 0
      rw [hd.deriv, hA'_eq s hs, neg_add_cancel]
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hf_diff hf_deriv ht h0_Ioo
    have hf0 : f 0 = 0 := by
      dsimp only [f, A]
      rw [(hasDerivAt_charFun_of_memLp_one hμ1 0).deriv, hφX0, div_one, ofReal_zero, mul_zero, add_zero]
      have h0int : (∫ x : ℝ, (x : ℂ) * cexp ((0 : ℂ) * (x : ℂ) * I) ∂μ₀) = 0 := by
        have hrew : (fun x : ℝ => (x : ℂ) * cexp ((0 : ℂ) * (x : ℂ) * I)) = fun x : ℝ => (x : ℂ) := by
          funext x; simp
        rw [hrew]
        have := Complex.ofRealCLM.integral_comp_comm hμ1
        simpa only [Complex.ofRealCLM_apply, id_eq, hμ0, ofReal_zero] using this
      rw [h0int, mul_zero]
    rw [hf0] at hconst
    dsimp only [f] at hconst
    linear_combination hconst
  have hB_eq : ∀ t ∈ Ioo (-δ) δ, B t = -(b : ℂ) * (t : ℂ) := by
    intro t ht
    let f : ℝ → ℂ := fun s => B s + (b : ℂ) * (s : ℂ)
    have hf_diff : DifferentiableOn ℝ f (Ioo (-δ) δ) := fun s hs =>
      ((hB_deriv s hs).differentiableAt.add
        (Complex.ofRealCLM.differentiableAt.const_mul (b : ℂ))).differentiableWithinAt
    have hf_deriv : EqOn (deriv f) 0 (Ioo (-δ) δ) := fun s hs => by
      have hd : HasDerivAt f (deriv B s + (b : ℂ)) s := by
        have h1 : HasDerivAt B (deriv B s) s := (hB_deriv s hs).differentiableAt.hasDerivAt
        have h2 : HasDerivAt (fun r : ℝ => (b : ℂ) * (r : ℂ)) ((b : ℂ) * 1) s :=
          Complex.ofRealCLM.hasDerivAt.const_mul (b : ℂ)
        have h12 := h1.add h2
        rw [mul_one] at h12
        exact h12
      show deriv f s = 0
      rw [hd.deriv, hB'_eq s hs, neg_add_cancel]
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hf_diff hf_deriv ht h0_Ioo
    have hf0 : f 0 = 0 := by
      dsimp only [f, B]
      rw [(hasDerivAt_charFun_of_memLp_one hν1 0).deriv, hφZ0, div_one, ofReal_zero, mul_zero, add_zero]
      have h0int : (∫ z : ℝ, (z : ℂ) * cexp ((0 : ℂ) * (z : ℂ) * I) ∂ν₀) = 0 := by
        have hrew : (fun z : ℝ => (z : ℂ) * cexp ((0 : ℂ) * (z : ℂ) * I)) = fun z : ℝ => (z : ℂ) := by
          funext z; simp
        rw [hrew]
        have := Complex.ofRealCLM.integral_comp_comm hν1
        simpa only [Complex.ofRealCLM_apply, id_eq, hν0, ofReal_zero] using this
      rw [h0int, mul_zero]
    rw [hf0] at hconst
    dsimp only [f] at hconst
    linear_combination hconst
  have hlocal_X : ∀ t ∈ Ioo (-δ) δ, φX t = cexp (-(a : ℂ) * (t : ℂ) ^ 2 / 2) := by
    intro t ht
    let g : ℝ → ℂ := fun s => φX s * cexp ((a : ℂ) * (s : ℂ) ^ 2 / 2)
    have hg_deriv : ∀ s ∈ Ioo (-δ) δ, HasDerivAt g 0 s := fun s hs => by
      have h1 : HasDerivAt φX (deriv φX s) s := (hasDerivAt_charFun_of_memLp_one hμ1 s).differentiableAt.hasDerivAt
      have hsq : HasDerivAt (fun r : ℝ => (a : ℂ) * (r : ℂ) ^ 2 / 2) ((a : ℂ) * (s : ℂ)) s := by
        have hpow : HasDerivAt (fun r : ℝ => (r : ℂ) ^ 2) (2 * (s : ℂ) ^ (2 - 1) * 1) s :=
          (Complex.ofRealCLM.hasDerivAt).pow 2
        have hmul := (hpow.const_mul (a : ℂ)).div_const 2
        convert hmul using 1; ring
      have hprod := h1.mul hsq.cexp
      have hdX : deriv φX s = -(a : ℂ) * (s : ℂ) * φX s := by
        have hAs := hA_eq s hs
        dsimp only [A] at hAs
        exact (div_eq_iff (hne_Ioo s hs).1).mp hAs
      convert hprod using 1
      rw [hdX]; ring
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hg_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hg_deriv s hs).deriv) ht h0_Ioo
    have hg0 : g 0 = 1 := by simp [g, hφX0]
    rw [hg0] at hconst
    calc
      φX t = g t * cexp (-(a : ℂ) * (t : ℂ) ^ 2 / 2) := by
        dsimp only [g]; rw [mul_assoc, ← Complex.exp_add]
        have h0 : (a : ℂ) * (t : ℂ) ^ 2 / 2 + -(a : ℂ) * (t : ℂ) ^ 2 / 2 = 0 := by ring
        rw [h0, Complex.exp_zero, mul_one]
      _ = cexp (-(a : ℂ) * (t : ℂ) ^ 2 / 2) := by rw [hconst, one_mul]
  have hlocal_Z : ∀ t ∈ Ioo (-δ) δ, φZ t = cexp (-(b : ℂ) * (t : ℂ) ^ 2 / 2) := by
    intro t ht
    let g : ℝ → ℂ := fun s => φZ s * cexp ((b : ℂ) * (s : ℂ) ^ 2 / 2)
    have hg_deriv : ∀ s ∈ Ioo (-δ) δ, HasDerivAt g 0 s := fun s hs => by
      have h1 : HasDerivAt φZ (deriv φZ s) s := (hasDerivAt_charFun_of_memLp_one hν1 s).differentiableAt.hasDerivAt
      have hsq : HasDerivAt (fun r : ℝ => (b : ℂ) * (r : ℂ) ^ 2 / 2) ((b : ℂ) * (s : ℂ)) s := by
        have hpow : HasDerivAt (fun r : ℝ => (r : ℂ) ^ 2) (2 * (s : ℂ) ^ (2 - 1) * 1) s :=
          (Complex.ofRealCLM.hasDerivAt).pow 2
        have hmul := (hpow.const_mul (b : ℂ)).div_const 2
        convert hmul using 1; ring
      have hprod := h1.mul hsq.cexp
      have hdZ : deriv φZ s = -(b : ℂ) * (s : ℂ) * φZ s := by
        have hBs := hB_eq s hs
        dsimp only [B] at hBs
        exact (div_eq_iff (hne_Ioo s hs).2).mp hBs
      convert hprod using 1
      rw [hdZ]; ring
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hg_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hg_deriv s hs).deriv) ht h0_Ioo
    have hg0 : g 0 = 1 := by simp [g, hφZ0]
    rw [hg0] at hconst
    calc
      φZ t = g t * cexp (-(b : ℂ) * (t : ℂ) ^ 2 / 2) := by
        dsimp only [g]; rw [mul_assoc, ← Complex.exp_add]
        have h0 : (b : ℂ) * (t : ℂ) ^ 2 / 2 + -(b : ℂ) * (t : ℂ) ^ 2 / 2 = 0 := by ring
        rw [h0, Complex.exp_zero, mul_one]
      _ = cexp (-(b : ℂ) * (t : ℂ) ^ 2 / 2) := by rw [hconst, one_mul]
  -- Step 4: Functional-equation induction on expanding radii `δ / m^k` (`m = max p u < 1`).
  have hfunc_X (t : ℝ) : φX t = φX (u * t) * φZ (-p * t) * (φX (p * t) * φZ (p * t)) := by
    have hX_id (q : ℝ × ℝ) : q.1 = R q + p * V q := by dsimp [R, V, u]; ring
    have hleft : φX t = ∫ q, cexp ((t : ℂ) * (R q : ℂ) * I) * cexp (((p * t : ℝ) : ℂ) * (V q : ℂ) * I) ∂P := by
      have h1 : φX t = ∫ q : ℝ × ℝ, cexp ((t : ℂ) * (q.1 : ℂ) * I) ∂P := by
        rw [hφX_eq t]
        exact (measurePreserving_fst.hasLaw.integral_comp
          (f := fun x : ℝ => cexp ((t : ℂ) * (x : ℂ) * I)) (by fun_prop)).symm
      rw [h1]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only
      rw [hX_id q, ofReal_add, ofReal_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hindC : IndepFun (fun q => cexp ((t : ℂ) * (R q : ℂ) * I))
        (fun q => cexp (((p * t : ℝ) : ℂ) * (V q : ℂ) * I)) P :=
      hind.comp (φ := fun r : ℝ => cexp ((t : ℂ) * (r : ℂ) * I))
        (ψ := fun v : ℝ => cexp (((p * t : ℝ) : ℂ) * (v : ℂ) * I)) (by fun_prop) (by fun_prop)
    rw [hleft, hindC.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)]
    have hR_fac : (∫ q, cexp ((t : ℂ) * (R q : ℂ) * I) ∂P) = φX (u * t) * φZ (-p * t) := by
      have he : (fun q : ℝ × ℝ => cexp ((t : ℂ) * (R q : ℂ) * I)) =
          fun q => cexp (((u * t : ℝ) : ℂ) * (q.1 : ℂ) * I) * cexp (((-p * t : ℝ) : ℂ) * (q.2 : ℂ) * I) := by
        funext q; dsimp [R]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [he, integral_prod_mul (f := fun x : ℝ => cexp (((u * t : ℝ) : ℂ) * (x : ℂ) * I))
        (g := fun z : ℝ => cexp (((-p * t : ℝ) : ℂ) * (z : ℂ) * I)), ← hφX_eq, ← hφZ_eq]
    have hV_fac : (∫ q, cexp (((p * t : ℝ) : ℂ) * (V q : ℂ) * I) ∂P) = φX (p * t) * φZ (p * t) := by
      have he : (fun q : ℝ × ℝ => cexp (((p * t : ℝ) : ℂ) * (V q : ℂ) * I)) =
          fun q => cexp (((p * t : ℝ) : ℂ) * (q.1 : ℂ) * I) * cexp (((p * t : ℝ) : ℂ) * (q.2 : ℂ) * I) := by
        funext q; dsimp [V]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [he, integral_prod_mul (f := fun x : ℝ => cexp (((p * t : ℝ) : ℂ) * (x : ℂ) * I))
        (g := fun z : ℝ => cexp (((p * t : ℝ) : ℂ) * (z : ℂ) * I)), ← hφX_eq, ← hφZ_eq]
    rw [hR_fac, hV_fac]
  have hfunc_Z (t : ℝ) : φZ t = φX (-u * t) * φZ (p * t) * (φX (u * t) * φZ (u * t)) := by
    have hZ_id (q : ℝ × ℝ) : q.2 = (-R q) + u * V q := by dsimp [R, V, u]; ring
    have hleft : φZ t = ∫ q, cexp (((-t : ℝ) : ℂ) * (R q : ℂ) * I) * cexp (((u * t : ℝ) : ℂ) * (V q : ℂ) * I) ∂P := by
      have h1 : φZ t = ∫ q : ℝ × ℝ, cexp ((t : ℂ) * (q.2 : ℂ) * I) ∂P := by
        rw [hφZ_eq t]
        exact (measurePreserving_snd.hasLaw.integral_comp
          (f := fun z : ℝ => cexp ((t : ℂ) * (z : ℂ) * I)) (by fun_prop)).symm
      rw [h1]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only
      rw [hZ_id q, ofReal_add, ofReal_neg, ofReal_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hindC : IndepFun (fun q => cexp (((-t : ℝ) : ℂ) * (R q : ℂ) * I))
        (fun q => cexp (((u * t : ℝ) : ℂ) * (V q : ℂ) * I)) P :=
      hind.comp (φ := fun r : ℝ => cexp (((-t : ℝ) : ℂ) * (r : ℂ) * I))
        (ψ := fun v : ℝ => cexp (((u * t : ℝ) : ℂ) * (v : ℂ) * I)) (by fun_prop) (by fun_prop)
    rw [hleft, hindC.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)]
    have hR_fac : (∫ q, cexp (((-t : ℝ) : ℂ) * (R q : ℂ) * I) ∂P) = φX (-u * t) * φZ (p * t) := by
      have he : (fun q : ℝ × ℝ => cexp (((-t : ℝ) : ℂ) * (R q : ℂ) * I)) =
          fun q => cexp (((-u * t : ℝ) : ℂ) * (q.1 : ℂ) * I) * cexp (((p * t : ℝ) : ℂ) * (q.2 : ℂ) * I) := by
        funext q; dsimp [R]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [he, integral_prod_mul (f := fun x : ℝ => cexp (((-u * t : ℝ) : ℂ) * (x : ℂ) * I))
        (g := fun z : ℝ => cexp (((p * t : ℝ) : ℂ) * (z : ℂ) * I)), ← hφX_eq, ← hφZ_eq]
    have hV_fac : (∫ q, cexp (((u * t : ℝ) : ℂ) * (V q : ℂ) * I) ∂P) = φX (u * t) * φZ (u * t) := by
      have he : (fun q : ℝ × ℝ => cexp (((u * t : ℝ) : ℂ) * (V q : ℂ) * I)) =
          fun q => cexp (((u * t : ℝ) : ℂ) * (q.1 : ℂ) * I) * cexp (((u * t : ℝ) : ℂ) * (q.2 : ℂ) * I) := by
        funext q; dsimp [V]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [he, integral_prod_mul (f := fun x : ℝ => cexp (((u * t : ℝ) : ℂ) * (x : ℂ) * I))
        (g := fun z : ℝ => cexp (((u * t : ℝ) : ℂ) * (z : ℂ) * I)), ← hφX_eq, ← hφZ_eq]
    rw [hR_fac, hV_fac]
  let m : ℝ := max p u
  have hm_pos : 0 < m := lt_of_lt_of_le hp_pos (le_max_left _ _)
  have hm_lt1 : m < 1 := max_lt hp_lt1 hu_lt1
  have hind_rad : ∀ k : ℕ, ∀ t : ℝ, |t| < δ / m ^ k →
      φX t = cexp (-(a : ℂ) * (t : ℂ) ^ 2 / 2) ∧ φZ t = cexp (-(b : ℂ) * (t : ℂ) ^ 2 / 2) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simp only [pow_zero, div_one] at ht
      exact ⟨hlocal_X t (abs_lt.mp ht), hlocal_Z t (abs_lt.mp ht)⟩
    | succ k ih =>
      intro t ht
      have hmt : m * |t| < δ / m ^ k := by
        have h1 : |t| * m ^ (k + 1) < δ := (lt_div_iff₀ (pow_pos hm_pos (k + 1))).mp ht
        rw [lt_div_iff₀ (pow_pos hm_pos k)]
        calc
          m * |t| * m ^ k = |t| * m ^ (k + 1) := by rw [pow_succ]; ring
          _ < δ := h1
      have hpt : |p * t| < δ / m ^ k := by
        rw [abs_mul, abs_of_pos hp_pos]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left p u) (abs_nonneg t)) hmt
      have hnpt : |-p * t| < δ / m ^ k := by
        rw [show -p * t = -(p * t) by ring, abs_neg]; exact hpt
      have hut : |u * t| < δ / m ^ k := by
        rw [abs_mul, abs_of_pos hu_pos]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right p u) (abs_nonneg t)) hmt
      have hnut : |-u * t| < δ / m ^ k := by
        rw [show -u * t = -(u * t) by ring, abs_neg]; exact hut
      have hupC : (u : ℂ) + (p : ℂ) = 1 := by exact_mod_cast hup
      have huab : (u : ℂ) * (a : ℂ) = (p : ℂ) * (b : ℂ) := by exact_mod_cast hu_a_eq_pb
      constructor
      · rw [hfunc_X t, (ih _ hut).1, (ih _ hnpt).2, (ih _ hpt).1, (ih _ hpt).2,
          ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        have hcoeff : (a : ℂ) * ((u : ℂ) ^ 2 + (p : ℂ) ^ 2) + 2 * (b : ℂ) * (p : ℂ) ^ 2 = (a : ℂ) := by
          linear_combination -2 * (p : ℂ) * huab + (a : ℂ) * ((u : ℂ) + (p : ℂ) + 1) * hupC
        linear_combination -((t : ℂ) ^ 2 / 2) * hcoeff
      · rw [hfunc_Z t, (ih _ hnut).1, (ih _ hpt).2, (ih _ hut).1, (ih _ hut).2,
          ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        have hcoeff : 2 * (a : ℂ) * (u : ℂ) ^ 2 + (b : ℂ) * ((p : ℂ) ^ 2 + (u : ℂ) ^ 2) = (b : ℂ) := by
          linear_combination 2 * (u : ℂ) * huab + (b : ℂ) * ((u : ℂ) + (p : ℂ) + 1) * hupC
        linear_combination -((t : ℂ) ^ 2 / 2) * hcoeff
  -- Since `m^k → 0`, every `t : ℝ` satisfies `|t| < δ / m^k` for some `k`.
  have hglobal (t : ℝ) : φX t = cexp (-(a : ℂ) * (t : ℂ) ^ 2 / 2) ∧ φZ t = cexp (-(b : ℂ) * (t : ℂ) ^ 2 / 2) := by
    have htend : Tendsto (fun k : ℕ => m ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hm_pos.le hm_lt1
    have hev : ∀ᶠ k : ℕ in atTop, m ^ k < δ / (|t| + 1) :=
      htend.eventually (gt_mem_nhds (div_pos hδ_pos (by positivity)))
    obtain ⟨k, hk⟩ := eventually_atTop.mp hev
    have hlt : |t| < δ / m ^ k := by
      have h1 : m ^ k * (|t| + 1) < δ := (lt_div_iff₀ (by positivity)).mp (hk k le_rfl)
      rw [lt_div_iff₀ (pow_pos hm_pos k)]
      nlinarith only [h1, pow_pos hm_pos k]
    exact hind_rad k t hlt
  exact ⟨fun t => (hglobal t).1, fun t => (hglobal t).2⟩

/-! ### 3. Public Gaussian characterization theorem -/

/-- Special-case Darmois–Skitovich theorem under finite second moments:
if `μ, ν` are probability laws on `ℝ` with `MemLp id 2`, `p ∈ (0, 1)`, and under `μ.prod ν`
the linear forms `(1 - p) X + p Y` and `X - Y` are independent, then `μ` and `ν` are Gaussian
(`gaussianReal`). -/
theorem gaussian_of_indepFun_linear_forms {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    {p : ℝ} (hp_pos : 0 < p) (hp_lt1 : p < 1)
    (hind : IndepFun (fun q : ℝ × ℝ => (1 - p) * q.1 + p * q.2)
      (fun q : ℝ × ℝ => q.1 - q.2) (μ.prod ν)) :
    μ = gaussianReal (∫ x, x ∂μ) ⟨Var[id; μ], variance_nonneg _ _⟩ ∧
    ν = gaussianReal (∫ y, y ∂ν) ⟨Var[id; ν], variance_nonneg _ _⟩ := by
  let mx : ℝ := ∫ x, x ∂μ
  let my : ℝ := ∫ y, y ∂ν
  let μ₀ : Measure ℝ := μ.map (fun x => x - mx)
  let ν₀ : Measure ℝ := ν.map (fun y => my - y)
  have hmeas_x : Measurable (fun x : ℝ => x - mx) := measurable_id.sub_const mx
  have hmeas_y : Measurable (fun y : ℝ => my - y) := measurable_const.sub measurable_id
  have : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.map_apply hmeas_x MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ν₀ :=
    ⟨by rw [Measure.map_apply hmeas_y MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmp_x : MeasurePreserving (fun x : ℝ => x - mx) μ μ₀ := ⟨hmeas_x, rfl⟩
  have hmp_y : MeasurePreserving (fun y : ℝ => my - y) ν ν₀ := ⟨hmeas_y, rfl⟩
  have hμ₀2 : MemLp id 2 μ₀ := by
    have h1 : MemLp (id ∘ fun x : ℝ => x - mx) 2 μ := hμ2.sub (memLp_const mx)
    exact (memLp_map_measure_iff (p := 2) aestronglyMeasurable_id hmeas_x.aemeasurable).mpr h1
  have hν₀2 : MemLp id 2 ν₀ := by
    have h1 : MemLp (id ∘ fun y : ℝ => my - y) 2 ν := (memLp_const my).sub hν2
    exact (memLp_map_measure_iff (p := 2) aestronglyMeasurable_id hmeas_y.aemeasurable).mpr h1
  have hμ₀0 : (∫ x, x ∂μ₀) = 0 := by
    have hm : AEStronglyMeasurable (fun x : ℝ => x) μ₀ := aestronglyMeasurable_id
    have hμ1 : Integrable (fun x : ℝ => x) μ := hμ2.integrable (by norm_num)
    rw [integral_map hmeas_x.aemeasurable hm,
      integral_sub hμ1 (integrable_const mx),
      integral_const, probReal_univ, one_smul, sub_self]
  have hν₀0 : (∫ z, z ∂ν₀) = 0 := by
    have hm : AEStronglyMeasurable (fun z : ℝ => z) ν₀ := aestronglyMeasurable_id
    have hν1 : Integrable (fun y : ℝ => y) ν := hν2.integrable (by norm_num)
    rw [integral_map hmeas_y.aemeasurable hm,
      integral_sub (integrable_const my) hν1,
      integral_const, probReal_univ, one_smul, sub_self]
  have hμ₀_sq : (∫ x, x ^ 2 ∂μ₀) = Var[id; μ] := by
    rw [integral_map hmeas_x.aemeasurable (continuous_pow 2).aestronglyMeasurable,
      variance_eq_integral aemeasurable_id]
    rfl
  have hν₀_sq : (∫ z, z ^ 2 ∂ν₀) = Var[id; ν] := by
    rw [integral_map hmeas_y.aemeasurable (continuous_pow 2).aestronglyMeasurable,
      variance_eq_integral aemeasurable_id]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [id_eq]; ring)
  -- Push independence of `(1 - p) X + p Y` and `X - Y` forward to `μ₀.prod ν₀`.
  have hind₀ : IndepFun (fun q : ℝ × ℝ => (1 - p) * q.1 - p * q.2)
      (fun q : ℝ × ℝ => q.1 + q.2) (μ₀.prod ν₀) := by
    have hmp_prod : MeasurePreserving (Prod.map (fun x => x - mx) (fun y => my - y))
        (μ.prod ν) (μ₀.prod ν₀) := hmp_x.prod hmp_y
    have hshift : IndepFun (fun q : ℝ × ℝ => ((1 - p) * q.1 + p * q.2) - ((1 - p) * mx + p * my))
        (fun q : ℝ × ℝ => (q.1 - q.2) - (mx - my)) (μ.prod ν) :=
      hind.comp (measurable_id.sub_const _) (measurable_id.sub_const _)
    have h1 : (fun q : ℝ × ℝ => (1 - p) * q.1 - p * q.2) ∘ Prod.map (fun x => x - mx) (fun y => my - y) =
        fun q => ((1 - p) * q.1 + p * q.2) - ((1 - p) * mx + p * my) := by
      funext ⟨x, y⟩; simp only [Function.comp_def, Prod.map_apply]; ring
    have h2 : (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map (fun x => x - mx) (fun y => my - y) =
        fun q => (q.1 - q.2) - (mx - my) := by
      funext ⟨x, y⟩; simp only [Function.comp_def, Prod.map_apply]; ring
    rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
    rw [← hmp_prod.map_eq, Measure.map_map (by fun_prop) hmp_prod.measurable,
      Measure.map_map (by fun_prop) hmp_prod.measurable,
      Measure.map_map (by fun_prop) hmp_prod.measurable]
    have hpair : ((fun q : ℝ × ℝ => ((1 - p) * q.1 - p * q.2, q.1 + q.2)) ∘
        Prod.map (fun x => x - mx) (fun y => my - y)) =
        fun q => (((1 - p) * q.1 + p * q.2) - ((1 - p) * mx + p * my), (q.1 - q.2) - (mx - my)) := by
      funext ⟨x, y⟩; simp only [Function.comp_def, Prod.map_apply]; ext <;> ring
    rw [hpair, h1, h2]
    exact (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hshift
  obtain ⟨hφX, hφZ⟩ := charFun_eq_cexp_of_indep_linear_centered hμ₀2 hν₀2 hμ₀0 hν₀0 hp_pos hp_lt1 hind₀
  -- Identify `μ₀` and `ν₀` as centered Gaussians via `Measure.ext_of_charFun`.
  let vμ : ℝ≥0 := ⟨Var[id; μ], variance_nonneg _ _⟩
  let vν : ℝ≥0 := ⟨Var[id; ν], variance_nonneg _ _⟩
  have hμ₀_gauss : μ₀ = gaussianReal 0 vμ := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [hφX t, hμ₀_sq, charFun_gaussianReal]
    simp only [ofReal_zero, mul_zero, zero_mul, zero_sub]
    congr 1
    have hvμ : ((vμ : ℝ) : ℂ) = (Var[id; μ] : ℂ) := rfl
    rw [hvμ]; ring
  have hν₀_gauss : ν₀ = gaussianReal 0 vν := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [hφZ t, hν₀_sq, charFun_gaussianReal]
    simp only [ofReal_zero, mul_zero, zero_mul, zero_sub]
    congr 1
    have hvν : ((vν : ℝ) : ℂ) = (Var[id; ν] : ℂ) := rfl
    rw [hvν]; ring
  -- Undo centering and reflection to identify `μ` and `ν`.
  constructor
  · have hinv : μ = μ₀.map (fun x => x + mx) := by
      dsimp only [μ₀]
      rw [Measure.map_map (by fun_prop) hmeas_x]
      have hid : ((fun x : ℝ => x + mx) ∘ fun x : ℝ => x - mx) = id := by funext x; simp
      rw [hid, Measure.map_id]
    calc
      μ = μ₀.map (fun x => x + mx) := hinv
      _ = (gaussianReal 0 vμ).map (fun x => x + mx) := by rw [hμ₀_gauss]
      _ = gaussianReal (0 + mx) vμ := gaussianReal_map_add_const mx
      _ = gaussianReal mx vμ := by rw [zero_add]
  · have hinv : ν = ν₀.map (fun z => my - z) := by
      dsimp only [ν₀]
      rw [Measure.map_map hmeas_y hmeas_y]
      have hid : ((fun z : ℝ => my - z) ∘ fun y : ℝ => my - y) = id := by funext y; simp
      rw [hid, Measure.map_id]
    calc
      ν = ν₀.map (fun z => my - z) := hinv
      _ = (gaussianReal 0 vν).map (fun z => my - z) := by rw [hν₀_gauss]
      _ = gaussianReal (my - 0) vν := gaussianReal_map_const_sub my
      _ = gaussianReal my vν := by rw [sub_zero]

end LatticeGrowth
