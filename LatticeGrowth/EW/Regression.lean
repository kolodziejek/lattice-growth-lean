module

public import LatticeGrowth.Analysis.LaplaceUniqueness
public import LatticeGrowth.EW.AffineRegression
public import LatticeGrowth.KPZ.TiltSeparation
public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cumulant characterization of affine regression (`prop:EW-affine-regression`)

This module proves Proposition `prop:EW-affine-regression` (`Ck_def`, `eq:EW-cgf-relation`,
`eq:EW-regression-transform`):
For nondegenerate probability laws `μ, ν` on `ℝ` with `0 ∈ int(𝒟(μ) ∩ 𝒟(ν))`, the following three
conditions are equivalent:
1. `AffineRegression μ ν` (`AR`): `𝔼[X | X - Y] = 𝔼[X] + p ((X - Y) - 𝔼[X - Y])` a.s., where
   `p = Var(X) / (Var(X) + Var(Y))`.
2. There exists `r > 0` such that `K̄_{ν̂}(t) = r K̄_μ(t)` on a neighborhood of `0` (and necessarily
   `r = Var(Y) / Var(X) = (1 - p) / p`).
3. `C_k(μ, ν) = κ_k(μ) / Var(μ) + (-1)^(k+1) κ_k(ν) / Var(ν) = 0` for every `k ≥ 3`.

The converse `(ii) → (i)` pushes the positive and negative parts of the regression residual
`X - 𝔼[X] - p(V - 𝔼[V])` forward by `V = X - Y` to two finite measures on `ℝ` and invokes local
bilateral Laplace uniqueness (`eq_of_mgf_eventuallyEq_zero`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace LatticeGrowth

/-! ### 1. Reflected law, centered CGF, and cumulant coefficients (`Ck_def`) -/

/-- Reflected probability measure `ν̂(B) = ν(-B)`, the law of `-Y` (`prop:symmetries`). -/
@[expose] noncomputable def reflectMeasure (η : Measure ℝ) : Measure ℝ :=
  η.map Neg.neg

/-- Centered cumulant generating function `K̄_η(t) = K_η(t) - (∫ x, x ∂η) * t` (`sec:EW`). -/
@[expose] noncomputable def centeredCGF (η : Measure ℝ) (t : ℝ) : ℝ :=
  cgf id η t - (∫ x, x ∂η) * t

/-- `k`-th cumulant coefficient `C_k(μ, ν) = κ_k(μ) / Var(μ) + (-1)^(k+1) κ_k(ν) / Var(ν)`
(`Ck_def`). -/
@[expose] noncomputable def cumulantCoeff (k : ℕ) (μ ν : Measure ℝ) : ℝ :=
  iteratedDeriv k (cgf id μ) 0 / Var[id; μ] +
    (-1 : ℝ) ^ (k + 1) * iteratedDeriv k (cgf id ν) 0 / Var[id; ν]

instance reflectMeasure_isProbabilityMeasure (η : Measure ℝ) [IsProbabilityMeasure η] :
    IsProbabilityMeasure (reflectMeasure η) :=
  ⟨by rw [reflectMeasure, Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-! ### 2. Basic properties of `reflectMeasure`, `centeredCGF`, and derivatives at `0` -/

private theorem variance_pos_of_nonDirac_reg {η : Measure ℝ} [IsProbabilityMeasure η]
    (hη : MemLp id 2 η) (hn : ∀ a : ℝ, η ≠ Measure.dirac a) : 0 < Var[id; η] := by
  apply lt_of_le_of_ne (variance_nonneg ..)
  intro h
  have he := ae_eq_integral_of_variance_eq_zero hη h.symm
  have hm := Measure.map_congr (mβ := (inferInstance : MeasurableSpace ℝ)) he
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at hm
  exact hn _ hm

private theorem iteratedDeriv_two_cgf_zero_reg {η : Measure ℝ} [IsProbabilityMeasure η]
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet id η)) :
    iteratedDeriv 2 (cgf id η) 0 = Var[id; η] := by
  have h2 : MemLp id 2 η := memLp_of_mem_interior_integrableExpSet h0 2
  rw [iteratedDeriv_two_cgf h0, deriv_cgf_zero h0, variance_eq_sub h2]
  simp [probReal_univ]

private theorem mgf_reflectMeasure (η : Measure ℝ) (t : ℝ) :
    mgf id (reflectMeasure η) t = mgf id η (-t) := by
  unfold mgf reflectMeasure
  have hm : AEStronglyMeasurable (fun ω : ℝ => Real.exp (t * id ω)) (η.map Neg.neg) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  rw [integral_map measurable_neg.aemeasurable hm]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [id_eq, mul_neg, neg_mul]

private theorem cgf_reflectMeasure (η : Measure ℝ) (t : ℝ) :
    cgf id (reflectMeasure η) t = cgf id η (-t) := by
  simp only [cgf, mgf_reflectMeasure]

private theorem integral_reflectMeasure (η : Measure ℝ) :
    (∫ y, y ∂reflectMeasure η) = -(∫ y, y ∂η) := by
  unfold reflectMeasure
  have hm : AEStronglyMeasurable (fun y : ℝ => y) (η.map Neg.neg) := aestronglyMeasurable_id
  rw [integral_map measurable_neg.aemeasurable hm, integral_neg]

private theorem centeredCGF_reflectMeasure (η : Measure ℝ) (t : ℝ) :
    centeredCGF (reflectMeasure η) t = centeredCGF η (-t) := by
  unfold centeredCGF
  rw [cgf_reflectMeasure, integral_reflectMeasure]
  ring

private theorem integrableExpSet_reflectMeasure (η : Measure ℝ) (t : ℝ) :
    t ∈ integrableExpSet id (reflectMeasure η) ↔ (-t) ∈ integrableExpSet id η := by
  simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq, reflectMeasure]
  have hm : AEStronglyMeasurable (fun ω : ℝ => Real.exp (t * ω)) (η.map Neg.neg) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  rw [integrable_map_measure hm measurable_neg.aemeasurable]
  simp only [Function.comp_def, mul_neg, neg_mul]

private theorem zero_mem_interior_integrableExpSet_reflectMeasure {η : Measure ℝ}
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet id η)) :
    (0 : ℝ) ∈ interior (integrableExpSet id (reflectMeasure η)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rw [integrableExpSet_reflectMeasure]
  refine interior_subset (hball ?_)
  rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
  simpa using ht

private theorem iteratedDeriv_const_mul_eq (c : ℝ) (f : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t => c * f t) x = c * iteratedDeriv k f x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t => c * f t) = fun t => c * iteratedDeriv k f t := funext ih
    rw [hfun, deriv_const_mul_field']

private theorem iteratedDeriv_comp_neg_at_zero (f : ℝ → ℝ) (k : ℕ) :
    iteratedDeriv k (fun t => f (-t)) 0 = (-1 : ℝ) ^ k * iteratedDeriv k f 0 := by
  have hgen : ∀ (k : ℕ) (x : ℝ), iteratedDeriv k (fun t => f (-t)) x = (-1 : ℝ) ^ k * iteratedDeriv k f (-x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv k (fun t => f (-t)) = fun t => (-1 : ℝ) ^ k * iteratedDeriv k f (-t) :=
        funext ih
      rw [hfun, deriv_const_mul_field']
      dsimp only
      rw [deriv_comp_neg (iteratedDeriv k f) x]
      ring
  simpa only [neg_zero] using hgen k 0

private theorem analyticAt_centeredCGF {η : Measure ℝ}
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet id η)) :
    AnalyticAt ℝ (centeredCGF η) 0 :=
  (analyticAt_cgf h0).sub (analyticAt_const.mul analyticAt_id)

private theorem centeredCGF_zero {η : Measure ℝ} [IsProbabilityMeasure η] :
    centeredCGF η 0 = 0 := by
  simp [centeredCGF, cgf_zero]

/-- On the exponential-moment domain, `centeredCGF η t` equals the CGF `log 𝔼[e^{t (Z - 𝔼[Z])}]`
of the centered random variable `Z - 𝔼[Z]` (`sec:EW`). -/
theorem centeredCGF_eq_cgf_sub_mean {η : Measure ℝ} [IsProbabilityMeasure η] {t : ℝ}
    (ht : t ∈ integrableExpSet id η) :
    centeredCGF η t = cgf (fun x : ℝ => x - ∫ z, z ∂η) η t := by
  unfold centeredCGF cgf mgf
  have hmgf_pos : 0 < ∫ x, Real.exp (t * x) ∂η := mgf_pos ht
  have hexp_eq : (fun x : ℝ => Real.exp (t * (x - ∫ z, z ∂η))) =
      fun x => Real.exp (-(t * ∫ z, z ∂η)) * Real.exp (t * x) := by
    funext x
    rw [← Real.exp_add]
    congr 1; ring
  rw [hexp_eq, integral_const_mul,
    Real.log_mul (Real.exp_pos _).ne' hmgf_pos.ne', Real.log_exp]
  simp only [id_eq]
  ring

/-- At order `k = 3`, `cumulantCoeff 3 μ ν` coincides with `nonlinearityCoeff μ ν` (`Ck_def`,
`eq:nonlinearity-coefficient`). -/
theorem cumulantCoeff_three_eq_nonlinearityCoeff {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : (0 : ℝ) ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν)) :
    cumulantCoeff 3 μ ν = nonlinearityCoeff μ ν := by
  have h0μ : (0 : ℝ) ∈ interior (integrableExpSet id μ) := interior_mono Set.inter_subset_left hdom
  have h0ν : (0 : ℝ) ∈ interior (integrableExpSet id ν) := interior_mono Set.inter_subset_right hdom
  unfold cumulantCoeff nonlinearityCoeff
  rw [iteratedDeriv_three_cgf_zero h0μ, iteratedDeriv_three_cgf_zero h0ν]
  norm_num

private theorem deriv_centeredCGF_eq {η : Measure ℝ} {t : ℝ}
    (ht : t ∈ interior (integrableExpSet id η)) :
    deriv (centeredCGF η) t = deriv (cgf id η) t - ∫ x, x ∂η := by
  unfold centeredCGF
  have hd1 : DifferentiableAt ℝ (cgf id η) t := (analyticAt_cgf ht).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun s : ℝ => (∫ x, x ∂η) * s) t :=
    differentiableAt_id.const_mul _
  rw [deriv_fun_sub hd1 hd2, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]

private theorem deriv_centeredCGF_zero {η : Measure ℝ} [IsProbabilityMeasure η]
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet id η)) :
    deriv (centeredCGF η) 0 = 0 := by
  rw [deriv_centeredCGF_eq h0, deriv_cgf_zero h0, probReal_univ, div_one]
  simp only [id_eq, sub_self]

private theorem iteratedDeriv_centeredCGF_ge_two {η : Measure ℝ}
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet id η)) {k : ℕ} (hk : 2 ≤ k) :
    iteratedDeriv k (centeredCGF η) 0 = iteratedDeriv k (cgf id η) 0 := by
  have hlin : iteratedDeriv k (fun t : ℝ => (∫ x, x ∂η) * t) 0 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 2 + m = m + 2 by omega, iteratedDeriv_succ, iteratedDeriv_succ]
    have h1 : deriv (fun t : ℝ => (∫ x, x ∂η) * t) = fun _ => ∫ x, x ∂η := by
      funext t
      rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    have h2 : iteratedDeriv 1 (fun t : ℝ => (∫ x, x ∂η) * t) = fun _ => ∫ x, x ∂η := by
      rw [iteratedDeriv_one]; exact h1
    have h3 : iteratedDeriv 2 (fun t : ℝ => (∫ x, x ∂η) * t) = fun _ => 0 := by
      rw [iteratedDeriv_succ, h2]; funext t; exact deriv_const t _
    -- Prove directly for any `k ≥ 2` via `iteratedDeriv_succ'`.
    have hgen : ∀ n : ℕ, iteratedDeriv (n + 2) (fun t : ℝ => (∫ x, x ∂η) * t) = fun _ => 0 := by
      intro n
      induction n with
      | zero => exact h3
      | succ n ihn =>
        rw [iteratedDeriv_succ, ihn]
        funext t; exact deriv_const t 0
    have := congrFun (hgen m) 0
    simpa only [iteratedDeriv_succ] using this
  have hc1 : ContDiffAt ℝ k (cgf id η) 0 := ((analyticAt_cgf h0).contDiffAt (n := (⊤ : WithTop ℕ∞))).of_le (by simp)
  have hc2 : ContDiffAt ℝ k (fun t : ℝ => (∫ x, x ∂η) * t) 0 :=
    (contDiffAt_const.mul contDiffAt_id)
  change iteratedDeriv k (fun t => cgf id η t - (∫ x, x ∂η) * t) 0 = _
  rw [iteratedDeriv_fun_sub hc1 hc2, hlin, sub_zero]

/-! ### 3. Analytic equivalence `(ii) ↔ (iii)` and uniqueness of the ratio `r` -/

/-- If `K̄_{ν̂} = r K̄_μ` near `0` for nondegenerate `μ, ν` with exponential moments at `0`,
then necessarily `r = Var(ν) / Var(μ)`. -/
theorem centeredCGF_ratio_eq_variance_div {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hdom : (0 : ℝ) ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν))
    {r : ℝ} (heq : centeredCGF (reflectMeasure ν) =ᶠ[𝓝 (0 : ℝ)] fun t => r * centeredCGF μ t) :
    r = Var[id; ν] / Var[id; μ] := by
  have h0μ : (0 : ℝ) ∈ interior (integrableExpSet id μ) := interior_mono Set.inter_subset_left hdom
  have h0ν : (0 : ℝ) ∈ interior (integrableExpSet id ν) := interior_mono Set.inter_subset_right hdom
  have h0νr : (0 : ℝ) ∈ interior (integrableExpSet id (reflectMeasure ν)) :=
    zero_mem_interior_integrableExpSet_reflectMeasure h0ν
  have ha_pos : 0 < Var[id; μ] :=
    variance_pos_of_nonDirac_reg (memLp_of_mem_interior_integrableExpSet h0μ 2) hnμ
  have h2 := heq.iteratedDeriv 2
  have h2_at0 : iteratedDeriv 2 (centeredCGF (reflectMeasure ν)) 0 =
      iteratedDeriv 2 (fun t => r * centeredCGF μ t) 0 := h2.eq_of_nhds
  rw [iteratedDeriv_centeredCGF_ge_two h0νr le_rfl, iteratedDeriv_const_mul_eq,
    iteratedDeriv_centeredCGF_ge_two h0μ le_rfl, iteratedDeriv_two_cgf_zero_reg h0μ] at h2_at0
  have hν_eq : iteratedDeriv 2 (cgf id (reflectMeasure ν)) 0 = Var[id; ν] := by
    have hfun : cgf id (reflectMeasure ν) = fun t => cgf id ν (-t) :=
      funext (cgf_reflectMeasure ν)
    rw [hfun, iteratedDeriv_comp_neg_at_zero, iteratedDeriv_two_cgf_zero_reg h0ν]
    ring
  rw [hν_eq] at h2_at0
  exact (eq_div_iff ha_pos.ne').mpr h2_at0.symm

/-- Equivalence `(ii) ↔ (iii)` in Proposition `prop:EW-affine-regression`. -/
theorem centeredCGF_eventuallyEq_iff_cumulantCoeff_eq_zero {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hdom : (0 : ℝ) ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν)) :
    (∃ r > 0, centeredCGF (reflectMeasure ν) =ᶠ[𝓝 (0 : ℝ)] fun t => r * centeredCGF μ t) ↔
      ∀ k : ℕ, 3 ≤ k → cumulantCoeff k μ ν = 0 := by
  have h0μ : (0 : ℝ) ∈ interior (integrableExpSet id μ) := interior_mono Set.inter_subset_left hdom
  have h0ν : (0 : ℝ) ∈ interior (integrableExpSet id ν) := interior_mono Set.inter_subset_right hdom
  have h0νr : (0 : ℝ) ∈ interior (integrableExpSet id (reflectMeasure ν)) :=
    zero_mem_interior_integrableExpSet_reflectMeasure h0ν
  have ha_pos : 0 < Var[id; μ] :=
    variance_pos_of_nonDirac_reg (memLp_of_mem_interior_integrableExpSet h0μ 2) hnμ
  have hb_pos : 0 < Var[id; ν] :=
    variance_pos_of_nonDirac_reg (memLp_of_mem_interior_integrableExpSet h0ν 2) hnν
  have hν_deriv : ∀ k : ℕ, 2 ≤ k →
      iteratedDeriv k (centeredCGF (reflectMeasure ν)) 0 = (-1 : ℝ) ^ k * iteratedDeriv k (cgf id ν) 0 := by
    intro k hk
    rw [iteratedDeriv_centeredCGF_ge_two h0νr hk]
    have hfun : cgf id (reflectMeasure ν) = fun t => cgf id ν (-t) := funext (cgf_reflectMeasure ν)
    rw [hfun, iteratedDeriv_comp_neg_at_zero]
  constructor
  · rintro ⟨r, _, heq⟩ k hk
    have hr : r = Var[id; ν] / Var[id; μ] := centeredCGF_ratio_eq_variance_div hnμ hdom heq
    have hk_eq : iteratedDeriv k (centeredCGF (reflectMeasure ν)) 0 =
        iteratedDeriv k (fun t => r * centeredCGF μ t) 0 := (heq.iteratedDeriv k).eq_of_nhds
    rw [hν_deriv k (by omega), iteratedDeriv_const_mul_eq,
      iteratedDeriv_centeredCGF_ge_two h0μ (by omega), hr] at hk_eq
    unfold cumulantCoeff
    have hsign : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by ring
    rw [hsign]
    field_simp [ha_pos.ne', hb_pos.ne']
    have hmul : (-1 : ℝ) ^ k * iteratedDeriv k (cgf id ν) 0 * Var[id; μ] =
        Var[id; ν] * iteratedDeriv k (cgf id μ) 0 := by
      have := congrArg (· * Var[id; μ]) hk_eq
      field_simp [ha_pos.ne'] at this
      linarith only [this]
    linarith only [hmul]
  · intro hC
    let r : ℝ := Var[id; ν] / Var[id; μ]
    have hr_pos : 0 < r := div_pos hb_pos ha_pos
    refine ⟨r, hr_pos, ?_⟩
    let f : ℝ → ℝ := fun t => centeredCGF (reflectMeasure ν) t - r * centeredCGF μ t
    have hf_ana : AnalyticAt ℝ f 0 :=
      (analyticAt_centeredCGF h0νr).sub (analyticAt_const.mul (analyticAt_centeredCGF h0μ))
    have hf_deriv_zero : ∀ k : ℕ, iteratedDeriv k f 0 = 0 := by
      intro k
      have hc1 : ContDiffAt ℝ k (centeredCGF (reflectMeasure ν)) 0 :=
        ((analyticAt_centeredCGF h0νr).contDiffAt (n := (⊤ : WithTop ℕ∞))).of_le (by simp)
      have hc2 : ContDiffAt ℝ k (fun t => r * centeredCGF μ t) 0 :=
        contDiffAt_const.mul (((analyticAt_centeredCGF h0μ).contDiffAt (n := (⊤ : WithTop ℕ∞))).of_le (by simp))
      change iteratedDeriv k (fun t => centeredCGF (reflectMeasure ν) t - r * centeredCGF μ t) 0 = 0
      rw [iteratedDeriv_fun_sub hc1 hc2, iteratedDeriv_const_mul_eq]
      match k with
      | 0 => simp [centeredCGF_zero]
      | 1 =>
        rw [iteratedDeriv_one, iteratedDeriv_one, deriv_centeredCGF_zero h0νr,
          deriv_centeredCGF_zero h0μ, mul_zero, sub_self]
      | 2 =>
        rw [hν_deriv 2 le_rfl, iteratedDeriv_centeredCGF_ge_two h0μ le_rfl,
          iteratedDeriv_two_cgf_zero_reg h0ν, iteratedDeriv_two_cgf_zero_reg h0μ]
        dsimp [r]; field_simp [ha_pos.ne']; ring
      | k + 3 =>
        have hk3 : 3 ≤ k + 3 := by omega
        have hk2 : 2 ≤ k + 3 := by omega
        rw [hν_deriv (k + 3) hk2, iteratedDeriv_centeredCGF_ge_two h0μ hk2]
        have hCk := hC (k + 3) hk3
        unfold cumulantCoeff at hCk
        have hsign : (-1 : ℝ) ^ (k + 3 + 1) = -((-1 : ℝ) ^ (k + 3)) := by ring
        rw [hsign] at hCk
        dsimp [r]
        field_simp [ha_pos.ne', hb_pos.ne'] at hCk ⊢
        linarith only [hCk]
    have horder_top : analyticOrderAt f 0 = ⊤ := by
      refine eq_top_iff.mpr ?_
      by_contra hlt
      have hne : analyticOrderAt f 0 ≠ ⊤ := fun h => hlt (by simp [h])
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
      have hle : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt f 0 :=
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf_ana).mpr
          fun i _ => hf_deriv_zero i
      rw [← hn] at hle
      norm_cast at hle
      omega
    have hzero_ev : ∀ᶠ t in 𝓝 (0 : ℝ), f t = 0 := analyticOrderAt_eq_top.mp horder_top
    filter_upwards [hzero_ev] with t ht
    exact sub_eq_zero.mp ht

/-! ### 4. Equivalence `(i) ↔ (ii)` via local bilateral Laplace uniqueness -/

/-- Elementary exponential moment bound `|x| * exp (t * x) ≤ C * (exp (2δ x) + exp (-2δ x))`
for `|t| < δ`. -/
private theorem abs_mul_exp_le_exp_add_exp {δ t : ℝ} (hδ : 0 < δ) (ht : |t| < δ) (x : ℝ) :
    |x| * Real.exp (t * x) ≤ (1 / δ) * (Real.exp (2 * δ * x) + Real.exp (-2 * δ * x)) := by
  have hexp_abs : δ * |x| ≤ Real.exp (δ * |x|) := by
    have := Real.add_one_le_exp (δ * |x|); linarith only [this]
  have hx_le : |x| ≤ (1 / δ) * Real.exp (δ * |x|) := by
    have h1 : |x| ≤ Real.exp (δ * |x|) / δ :=
      (le_div_iff₀ hδ).mpr (by linarith only [hexp_abs, mul_comm δ |x|])
    linarith only [h1, show Real.exp (δ * |x|) / δ = (1 / δ) * Real.exp (δ * |x|) by ring]
  have htx : t * x + δ * |x| ≤ 2 * δ * |x| := by
    have h1 : t * x ≤ |t| * |x| := (le_abs_self _).trans_eq (abs_mul t x)
    have h2 : |t| * |x| ≤ δ * |x| := mul_le_mul_of_nonneg_right ht.le (abs_nonneg x)
    linarith only [h1, h2]
  have h2δ : Real.exp (2 * δ * |x|) ≤ Real.exp (2 * δ * x) + Real.exp (-2 * δ * x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith only [Real.exp_pos (-2 * δ * x)]
    · rw [abs_of_nonpos hx, show 2 * δ * -x = -2 * δ * x by ring]
      linarith only [Real.exp_pos (2 * δ * x)]
  calc
    |x| * Real.exp (t * x)
        ≤ ((1 / δ) * Real.exp (δ * |x|)) * Real.exp (t * x) :=
          mul_le_mul_of_nonneg_right hx_le (Real.exp_pos _).le
    _ = (1 / δ) * Real.exp (t * x + δ * |x|) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (1 / δ) * Real.exp (2 * δ * |x|) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htx) (by positivity)
    _ ≤ (1 / δ) * (Real.exp (2 * δ * x) + Real.exp (-2 * δ * x)) :=
          mul_le_mul_of_nonneg_left h2δ (by positivity)

/-- Equivalence `(i) ↔ (ii)` in Proposition `prop:EW-affine-regression`. -/
theorem affineRegression_iff_centeredCGF_eventuallyEq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hdom : (0 : ℝ) ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν)) :
    AffineRegression μ ν ↔
      ∃ r > 0, centeredCGF (reflectMeasure ν) =ᶠ[𝓝 (0 : ℝ)] fun t => r * centeredCGF μ t := by
  have h0μ : (0 : ℝ) ∈ interior (integrableExpSet id μ) := interior_mono Set.inter_subset_left hdom
  have h0ν : (0 : ℝ) ∈ interior (integrableExpSet id ν) := interior_mono Set.inter_subset_right hdom
  have h0νr : (0 : ℝ) ∈ interior (integrableExpSet id (reflectMeasure ν)) :=
    zero_mem_interior_integrableExpSet_reflectMeasure h0ν
  have hμ2 : MemLp id 2 μ := memLp_of_mem_interior_integrableExpSet h0μ 2
  have hν2 : MemLp id 2 ν := memLp_of_mem_interior_integrableExpSet h0ν 2
  have hμ1 : Integrable id μ := hμ2.integrable (by norm_num)
  have hν1 : Integrable id ν := hν2.integrable (by norm_num)
  have ha_pos : 0 < Var[id; μ] := variance_pos_of_nonDirac_reg hμ2 hnμ
  have hb_pos : 0 < Var[id; ν] := variance_pos_of_nonDirac_reg hν2 hnν
  let P : Measure (ℝ × ℝ) := μ.prod ν
  let V : ℝ × ℝ → ℝ := fun q => q.1 - q.2
  have hV_meas : Measurable V := measurable_fst.sub measurable_snd
  let m_x : ℝ := ∫ x, x ∂μ
  let m_y : ℝ := ∫ y, y ∂ν
  let p : ℝ := ewSlope μ ν
  have hp_pos : 0 < p := div_pos ha_pos (add_pos ha_pos hb_pos)
  have hp_lt1 : p < 1 := (div_lt_one (add_pos ha_pos hb_pos)).mpr (by linarith only [hb_pos])
  have h1subp_div : (1 - p) / p = Var[id; ν] / Var[id; μ] := by
    dsimp [p, ewSlope]; field_simp [ha_pos.ne', (add_pos ha_pos hb_pos).ne']; ring
  let g_reg : ℝ × ℝ → ℝ := fun q => m_x + p * (V q - ∫ z, z ∂gapLaw μ ν)
  let R : ℝ × ℝ → ℝ := fun q => q.1 - g_reg q
  have hR_eq (q : ℝ × ℝ) : R q = (1 - p) * (q.1 - m_x) + p * (q.2 - m_y) := by
    have hgap : (∫ z, z ∂gapLaw μ ν) = m_x - m_y := integral_gapLaw μ ν hμ1 hν1
    dsimp only [R, g_reg, V]; rw [hgap]; ring
  let Rpos : ℝ × ℝ → ℝ := fun q => max (R q) 0
  let Rneg : ℝ × ℝ → ℝ := fun q => max (-R q) 0
  have hR_meas : Measurable R := by
    have : R = fun q => (1 - p) * (q.1 - m_x) + p * (q.2 - m_y) := funext hR_eq
    rw [this]; fun_prop
  have hRpos_meas : Measurable Rpos := hR_meas.max measurable_const
  have hRneg_meas : Measurable Rneg := hR_meas.neg.max measurable_const
  have hfst_int : Integrable Prod.fst P := measurePreserving_fst.hasLaw.integrable hμ1
  have hsnd_int : Integrable Prod.snd P := measurePreserving_snd.hasLaw.integrable hν1
  have hg_int : Integrable g_reg P :=
    (integrable_const m_x).add (((hfst_int.sub hsnd_int).sub (integrable_const _)).const_mul p)
  have hR_int : Integrable R P := hfst_int.sub hg_int
  have hRpos_int : Integrable Rpos P := hR_int.pos_part
  have hRneg_int : Integrable Rneg P := hR_int.neg.pos_part
  -- Finite positive measures `lamPos, lamNeg` pushing `R₊ dP` and `R₋ dP` forward by `V = X - Y`.
  let lamPos : Measure ℝ := (P.withDensity (fun q => ENNReal.ofReal (Rpos q))).map V
  let lamNeg : Measure ℝ := (P.withDensity (fun q => ENNReal.ofReal (Rneg q))).map V
  have hfin_pos_pre : IsFiniteMeasure (P.withDensity (fun q => ENNReal.ofReal (Rpos q))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => le_max_right _ _)).mp
      hRpos_int.hasFiniteIntegral
  have hfin_neg_pre : IsFiniteMeasure (P.withDensity (fun q => ENNReal.ofReal (Rneg q))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => le_max_right _ _)).mp
      hRneg_int.hasFiniteIntegral
  have hfin_pos : IsFiniteMeasure lamPos := Measure.isFiniteMeasure_map _ V
  have hfin_neg : IsFiniteMeasure lamNeg := Measure.isFiniteMeasure_map _ V
  -- Step 1: `AffineRegression μ ν ↔ lamPos = lamNeg`.
  have hAR_iff_eq : AffineRegression μ ν ↔ lamPos = lamNeg := by
    have hmeasure_eq (B : Set ℝ) (hB : MeasurableSet B) :
        lamPos B = ENNReal.ofReal (∫ q in V ⁻¹' B, Rpos q ∂P) ∧
        lamNeg B = ENNReal.ofReal (∫ q in V ⁻¹' B, Rneg q ∂P) := by
      constructor
      · rw [Measure.map_apply hV_meas hB, withDensity_apply _ (hV_meas hB),
          ← ofReal_integral_eq_lintegral_ofReal hRpos_int.integrableOn
            (ae_of_all _ fun q => le_max_right _ _)]
      · rw [Measure.map_apply hV_meas hB, withDensity_apply _ (hV_meas hB),
          ← ofReal_integral_eq_lintegral_ofReal hRneg_int.integrableOn
            (ae_of_all _ fun q => le_max_right _ _)]
    have hset_iff : (lamPos = lamNeg) ↔ ∀ B : Set ℝ, MeasurableSet B → ∫ q in V ⁻¹' B, R q ∂P = 0 := by
      constructor
      · intro heq B hB
        obtain ⟨h1, h2⟩ := hmeasure_eq B hB
        rw [heq] at h1
        have hof : ENNReal.ofReal (∫ q in V ⁻¹' B, Rpos q ∂P) =
            ENNReal.ofReal (∫ q in V ⁻¹' B, Rneg q ∂P) := h1.symm.trans h2
        have hpos_nn : 0 ≤ ∫ q in V ⁻¹' B, Rpos q ∂P :=
          setIntegral_nonneg (hV_meas hB) fun q _ => le_max_right _ _
        have hneg_nn : 0 ≤ ∫ q in V ⁻¹' B, Rneg q ∂P :=
          setIntegral_nonneg (hV_meas hB) fun q _ => le_max_right _ _
        have heq_int : (∫ q in V ⁻¹' B, Rpos q ∂P) = ∫ q in V ⁻¹' B, Rneg q ∂P :=
          (ENNReal.ofReal_eq_ofReal_iff hpos_nn hneg_nn).mp hof
        have hR_sub : R = fun q => Rpos q - Rneg q := funext fun q => by
          dsimp only [Rpos, Rneg]
          rcases le_total 0 (R q) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith only [h]), sub_zero]
          · rw [max_eq_right h, max_eq_left (by linarith only [h]), zero_sub, neg_neg]
        rw [hR_sub, integral_sub hRpos_int.integrableOn hRneg_int.integrableOn, heq_int, sub_self]
      · intro hzero
        refine Measure.ext fun B hB => ?_
        obtain ⟨h1, h2⟩ := hmeasure_eq B hB
        have hR_sub : R = fun q => Rpos q - Rneg q := funext fun q => by
          dsimp only [Rpos, Rneg]
          rcases le_total 0 (R q) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith only [h]), sub_zero]
          · rw [max_eq_right h, max_eq_left (by linarith only [h]), zero_sub, neg_neg]
        have hsub0 : (∫ q in V ⁻¹' B, Rpos q ∂P) - (∫ q in V ⁻¹' B, Rneg q ∂P) = 0 := by
          rw [← integral_sub hRpos_int.integrableOn hRneg_int.integrableOn, ← hR_sub]
          exact hzero B hB
        rw [h1, h2, sub_eq_zero.mp hsub0]
    rw [hset_iff]
    have hmV : MeasurableSpace.comap V inferInstance ≤ (inferInstance : MeasurableSpace (ℝ × ℝ)) :=
      hV_meas.comap_le
    constructor
    · intro hAR B hB
      have hs : MeasurableSet[MeasurableSpace.comap V inferInstance] (V ⁻¹' B) := ⟨B, hB, rfl⟩
      have hce := setIntegral_condExp hmV hfst_int hs
      have hcongr : (∫ q in V ⁻¹' B, P[Prod.fst | MeasurableSpace.comap V inferInstance] q ∂P) =
          ∫ q in V ⁻¹' B, g_reg q ∂P :=
        setIntegral_congr_ae (hV_meas hB) (hAR.mono fun q hq _ => hq)
      have hfst_eq : (∫ q in V ⁻¹' B, q.1 ∂P) = ∫ q in V ⁻¹' B, g_reg q ∂P := hce.symm.trans hcongr
      change (∫ q in V ⁻¹' B, (q.1 - g_reg q) ∂P) = 0
      rw [integral_sub hfst_int.integrableOn hg_int.integrableOn, hfst_eq, sub_self]
    · intro hzero
      have hg_meas : StronglyMeasurable[MeasurableSpace.comap V inferInstance] g_reg := by
        have hcomp : g_reg = (fun v : ℝ => m_x + p * (v - ∫ z, z ∂gapLaw μ ν)) ∘ V := rfl
        rw [hcomp]
        exact (show Measurable (fun v : ℝ => m_x + p * (v - ∫ z, z ∂gapLaw μ ν)) by fun_prop).stronglyMeasurable.comp_measurable
          (comap_measurable V)
      have hae : g_reg =ᵐ[P] P[Prod.fst | MeasurableSpace.comap V inferInstance] :=
        ae_eq_condExp_of_forall_setIntegral_eq hmV hfst_int
          (fun _ _ _ => hg_int.integrableOn)
          (fun s hs _ => by
            rcases hs with ⟨B, hB, rfl⟩
            have h0 := hzero B hB
            change (∫ q in V ⁻¹' B, (q.1 - g_reg q) ∂P) = 0 at h0
            rw [integral_sub hfst_int.integrableOn hg_int.integrableOn] at h0
            linarith only [h0])
          hg_meas.aestronglyMeasurable
      exact hae.symm
  -- Step 2: Common exponential-moment strip `(-δ, δ)` and exact MGF difference formula (`eq:EW-regression-transform`).
  obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hdom
  let δ : ℝ := δ₂ / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have h2δ_mem : ∀ s : ℝ, |s| ≤ 2 * δ → s ∈ integrableExpSet id μ ∧ s ∈ integrableExpSet id ν := by
    intro s hs
    have hmem : s ∈ Metric.ball (0 : ℝ) δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      dsimp [δ] at hs; linarith only [hs, hδ₂_pos]
    exact interior_subset (s := integrableExpSet id μ ∩ integrableExpSet id ν) (hball₂ hmem)
  have hball_μ_int : ∀ {t : ℝ}, |t| < δ → t ∈ interior (integrableExpSet id μ) := fun {t} ht =>
    interior_mono Set.inter_subset_left (hball₂ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; dsimp [δ] at ht; linarith only [ht, hδ₂_pos]))
  have hball_ν_int : ∀ {t : ℝ}, |t| < δ → (-t) ∈ interior (integrableExpSet id ν) := fun {t} ht =>
    interior_mono Set.inter_subset_right (hball₂ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg]; dsimp [δ] at ht; linarith only [ht, hδ₂_pos]))
  have hball_νr_int : ∀ {t : ℝ}, |t| < δ → t ∈ interior (integrableExpSet id (reflectMeasure ν)) := by
    intro t ht
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨δ - |t|, sub_pos.mpr ht, fun s hs => ?_⟩
    rw [integrableExpSet_reflectMeasure]
    have hs_lt : |s| < δ := by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have := abs_sub_abs_le_abs_sub s t
      linarith only [hs, this]
    exact (h2δ_mem (-s) (by rw [abs_neg]; linarith only [hs_lt, hδ_pos])).2
  -- Integrability of `|R q| * exp (t * V q)` on `P` for `|t| < δ`.
  have hRexp_int : ∀ {t : ℝ}, |t| < δ →
      Integrable (fun q : ℝ × ℝ => |R q| * Real.exp (t * V q)) P ∧
      Integrable (fun q : ℝ × ℝ => Rpos q * Real.exp (t * V q)) P ∧
      Integrable (fun q : ℝ × ℝ => Rneg q * Real.exp (t * V q)) P := by
    intro t ht
    have hμ_pos : Integrable (fun x => Real.exp (2 * δ * x)) μ :=
      (h2δ_mem (2 * δ) (by rw [abs_of_pos (by positivity)])).1
    have hμ_neg : Integrable (fun x => Real.exp (-2 * δ * x)) μ :=
      (h2δ_mem (-2 * δ) (by rw [show (-2 : ℝ) * δ = -(2 * δ) by ring, abs_neg, abs_of_pos (by positivity)])).1
    have hν_pos : Integrable (fun y => Real.exp (2 * δ * y)) ν :=
      (h2δ_mem (2 * δ) (by rw [abs_of_pos (by positivity)])).2
    have hν_neg : Integrable (fun y => Real.exp (-2 * δ * y)) ν :=
      (h2δ_mem (-2 * δ) (by rw [show (-2 : ℝ) * δ = -(2 * δ) by ring, abs_neg, abs_of_pos (by positivity)])).2
    have hμ_t : Integrable (fun x => Real.exp (t * x)) μ := (h2δ_mem t (by linarith only [ht, hδ_pos])).1
    have hν_nt : Integrable (fun y => Real.exp (-t * y)) ν := (h2δ_mem (-t) (by rw [abs_neg]; linarith only [ht, hδ_pos])).2
    have hμ_abs : Integrable (fun x => |x| * Real.exp (t * x)) μ :=
      ((hμ_pos.add hμ_neg).const_mul (1 / δ)).mono'
        (continuous_abs.measurable.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
          exact abs_mul_exp_le_exp_add_exp hδ_pos ht x)
    have hν_abs : Integrable (fun y => |y| * Real.exp (-t * y)) ν :=
      ((hν_pos.add hν_neg).const_mul (1 / δ)).mono'
        (continuous_abs.measurable.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
          exact abs_mul_exp_le_exp_add_exp hδ_pos (by rwa [abs_neg]) y)
    have hprod1 : Integrable (fun q : ℝ × ℝ => (|q.1| * Real.exp (t * q.1)) * Real.exp (-t * q.2)) P :=
      hμ_abs.mul_prod hν_nt
    have hprod2 : Integrable (fun q : ℝ × ℝ => Real.exp (t * q.1) * (|q.2| * Real.exp (-t * q.2))) P :=
      hμ_t.mul_prod hν_abs
    have hprod3 : Integrable (fun q : ℝ × ℝ => Real.exp (t * q.1) * Real.exp (-t * q.2)) P :=
      hμ_t.mul_prod hν_nt
    let C0 : ℝ := (1 - p) * |m_x| + p * |m_y|
    have hmaj_int : Integrable (fun q : ℝ × ℝ =>
        (1 - p) * ((|q.1| * Real.exp (t * q.1)) * Real.exp (-t * q.2)) +
        p * (Real.exp (t * q.1) * (|q.2| * Real.exp (-t * q.2))) +
        C0 * (Real.exp (t * q.1) * Real.exp (-t * q.2))) P :=
      ((hprod1.const_mul (1 - p)).add (hprod2.const_mul p)).add (hprod3.const_mul C0)
    have hR_le (q : ℝ × ℝ) : |R q| ≤ (1 - p) * |q.1| + p * |q.2| + C0 := by
      rw [hR_eq q]
      have h1 : |(1 - p) * (q.1 - m_x)| ≤ (1 - p) * (|q.1| + |m_x|) := by
        rw [abs_mul, abs_of_pos (by linarith only [hp_lt1])]
        exact mul_le_mul_of_nonneg_left (abs_sub q.1 m_x) (by linarith only [hp_lt1])
      have h2 : |p * (q.2 - m_y)| ≤ p * (|q.2| + |m_y|) := by
        rw [abs_mul, abs_of_pos hp_pos]
        exact mul_le_mul_of_nonneg_left (abs_sub q.2 m_y) hp_pos.le
      have h3 := abs_add_le ((1 - p) * (q.1 - m_x)) (p * (q.2 - m_y))
      dsimp [C0]; linarith only [h1, h2, h3]
    have hpt_abs (q : ℝ × ℝ) :
        |R q| * Real.exp (t * V q) ≤
          (1 - p) * ((|q.1| * Real.exp (t * q.1)) * Real.exp (-t * q.2)) +
          p * (Real.exp (t * q.1) * (|q.2| * Real.exp (-t * q.2))) +
          C0 * (Real.exp (t * q.1) * Real.exp (-t * q.2)) := by
      have hexp_split : Real.exp (t * V q) = Real.exp (t * q.1) * Real.exp (-t * q.2) := by
        dsimp [V]; rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      have := mul_le_mul_of_nonneg_right (hR_le q)
        (mul_nonneg (Real.exp_pos (t * q.1)).le (Real.exp_pos (-t * q.2)).le)
      linarith only [this]
    have hmeas_exp : Measurable (fun q : ℝ × ℝ => Real.exp (t * V q)) :=
      Real.measurable_exp.comp (measurable_const.mul hV_meas)
    have h1 : Integrable (fun q : ℝ × ℝ => |R q| * Real.exp (t * V q)) P :=
      hmaj_int.mono' ((continuous_abs.measurable.comp hR_meas).mul hmeas_exp).aestronglyMeasurable
        (ae_of_all _ fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
          exact hpt_abs q)
    have h2 : Integrable (fun q : ℝ × ℝ => Rpos q * Real.exp (t * V q)) P :=
      h1.mono' (hRpos_meas.mul hmeas_exp).aestronglyMeasurable (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (Real.exp_pos _).le)
    have h3 : Integrable (fun q : ℝ × ℝ => Rneg q * Real.exp (t * V q)) P :=
      h1.mono' (hRneg_meas.mul hmeas_exp).aestronglyMeasurable (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) (Real.exp_pos _).le)
    exact ⟨h1, h2, h3⟩
  have hRpos_enn : Measurable (fun q => ENNReal.ofReal (Rpos q)) :=
    ENNReal.measurable_ofReal.comp hRpos_meas
  have hRneg_enn : Measurable (fun q => ENNReal.ofReal (Rneg q)) :=
    ENNReal.measurable_ofReal.comp hRneg_meas
  have h0_mem_lam : (0 : ℝ) ∈ interior (integrableExpSet id lamPos ∩ integrableExpSet id lamNeg) := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨δ, hδ_pos, fun t ht => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    obtain ⟨_, hp_int, hn_int⟩ := hRexp_int ht
    have hmeas_e : AEStronglyMeasurable (fun v : ℝ => Real.exp (t * v)) lamPos :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    have hmeas_e' : AEStronglyMeasurable (fun v : ℝ => Real.exp (t * v)) lamNeg :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    constructor
    · simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq, lamPos]
      rw [integrable_map_measure hmeas_e hV_meas.aemeasurable]
      change Integrable (fun q => Real.exp (t * V q)) (P.withDensity (fun q => ENNReal.ofReal (Rpos q)))
      rw [integrable_withDensity_iff hRpos_enn (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine hp_int.congr (ae_of_all _ fun q => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (show 0 ≤ Rpos q from le_max_right _ _)]
      ring
    · simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq, lamNeg]
      rw [integrable_map_measure hmeas_e' hV_meas.aemeasurable]
      change Integrable (fun q => Real.exp (t * V q)) (P.withDensity (fun q => ENNReal.ofReal (Rneg q)))
      rw [integrable_withDensity_iff hRneg_enn (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine hn_int.congr (ae_of_all _ fun q => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (show 0 ≤ Rneg q from le_max_right _ _)]
      ring
  -- Key transform identity (`eq:EW-regression-transform`) for `|t| < δ`:
  have hmgf_diff : ∀ {t : ℝ}, |t| < δ →
      mgf id lamPos t - mgf id lamNeg t =
        mgf id μ t * mgf id ν (-t) *
          ((1 - p) * deriv (centeredCGF μ) t - p * deriv (centeredCGF (reflectMeasure ν)) t) := by
    intro t ht
    obtain ⟨_, hp_int, hn_int⟩ := hRexp_int ht
    have hmgf_pos_eq : mgf id lamPos t = ∫ q, Rpos q * Real.exp (t * V q) ∂P := by
      unfold mgf lamPos
      have hm : AEStronglyMeasurable (fun v : ℝ => Real.exp (t * id v))
          ((P.withDensity (fun q => ENNReal.ofReal (Rpos q))).map V) :=
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
      rw [integral_map hV_meas.aemeasurable hm]
      change (∫ q, Real.exp (t * V q) ∂P.withDensity (fun q => ENNReal.ofReal (Rpos q))) = _
      rw [integral_withDensity_eq_integral_toReal_smul hRpos_enn
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (show 0 ≤ Rpos q from le_max_right _ _)]
    have hmgf_neg_eq : mgf id lamNeg t = ∫ q, Rneg q * Real.exp (t * V q) ∂P := by
      unfold mgf lamNeg
      have hm : AEStronglyMeasurable (fun v : ℝ => Real.exp (t * id v))
          ((P.withDensity (fun q => ENNReal.ofReal (Rneg q))).map V) :=
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
      rw [integral_map hV_meas.aemeasurable hm]
      change (∫ q, Real.exp (t * V q) ∂P.withDensity (fun q => ENNReal.ofReal (Rneg q))) = _
      rw [integral_withDensity_eq_integral_toReal_smul hRneg_enn
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (show 0 ≤ Rneg q from le_max_right _ _)]
    rw [hmgf_pos_eq, hmgf_neg_eq, ← integral_sub hp_int hn_int]
    have hsub_eq : (fun q => Rpos q * Real.exp (t * V q) - Rneg q * Real.exp (t * V q)) =
        fun q => (1 - p) * (((q.1 - m_x) * Real.exp (t * q.1)) * Real.exp (-t * q.2)) +
          p * (Real.exp (t * q.1) * ((q.2 - m_y) * Real.exp (-t * q.2))) := by
      funext q
      have hR_sub : Rpos q - Rneg q = R q := by
        dsimp only [Rpos, Rneg]
        rcases le_total 0 (R q) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith only [h]), sub_zero]
        · rw [max_eq_right h, max_eq_left (by linarith only [h]), zero_sub, neg_neg]
      have hexp_split : Real.exp (t * V q) = Real.exp (t * q.1) * Real.exp (-t * q.2) := by
        dsimp [V]; rw [← Real.exp_add]; congr 1; ring
      have h1 : Rpos q * Real.exp (t * V q) - Rneg q * Real.exp (t * V q) = R q * Real.exp (t * V q) := by
        rw [← sub_mul, hR_sub]
      rw [h1, hR_eq q, hexp_split]; ring
    rw [hsub_eq]
    have hμ_t : Integrable (fun x => Real.exp (t * x)) μ := (h2δ_mem t (by linarith only [ht, hδ_pos])).1
    have hν_nt : Integrable (fun y => Real.exp (-t * y)) ν := (h2δ_mem (-t) (by rw [abs_neg]; linarith only [ht, hδ_pos])).2
    have hμ_xexp : Integrable (fun x => x * Real.exp (t * x)) μ := by
      have h1 : Integrable (fun x => Real.exp (2 * δ * x)) μ := (h2δ_mem (2 * δ) (by rw [abs_of_pos (by positivity)])).1
      have h2 : Integrable (fun x => Real.exp (-2 * δ * x)) μ :=
        (h2δ_mem (-2 * δ) (by rw [show (-2 : ℝ) * δ = -(2 * δ) by ring, abs_neg, abs_of_pos (by positivity)])).1
      exact ((h1.add h2).const_mul (1 / δ)).mono'
        (measurable_id.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact abs_mul_exp_le_exp_add_exp hδ_pos ht x)
    have hν_yexp : Integrable (fun y => y * Real.exp (-t * y)) ν := by
      have h1 : Integrable (fun y => Real.exp (2 * δ * y)) ν := (h2δ_mem (2 * δ) (by rw [abs_of_pos (by positivity)])).2
      have h2 : Integrable (fun y => Real.exp (-2 * δ * y)) ν :=
        (h2δ_mem (-2 * δ) (by rw [show (-2 : ℝ) * δ = -(2 * δ) by ring, abs_neg, abs_of_pos (by positivity)])).2
      exact ((h1.add h2).const_mul (1 / δ)).mono'
        (measurable_id.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact abs_mul_exp_le_exp_add_exp hδ_pos (by rwa [abs_neg]) y)
    have hμ_sub : Integrable (fun x => (x - m_x) * Real.exp (t * x)) μ := by
      have hrew : (fun x => (x - m_x) * Real.exp (t * x)) = fun x => x * Real.exp (t * x) - m_x * Real.exp (t * x) :=
        funext fun x => by ring
      rw [hrew]; exact hμ_xexp.sub (hμ_t.const_mul m_x)
    have hν_sub : Integrable (fun y => (y - m_y) * Real.exp (-t * y)) ν := by
      have hrew : (fun y => (y - m_y) * Real.exp (-t * y)) = fun y => y * Real.exp (-t * y) - m_y * Real.exp (-t * y) :=
        funext fun y => by ring
      rw [hrew]; exact hν_yexp.sub (hν_nt.const_mul m_y)
    rw [integral_add ((hμ_sub.mul_prod hν_nt).const_mul (1 - p)) ((hμ_t.mul_prod hν_sub).const_mul p),
      integral_const_mul, integral_const_mul,
      integral_prod_mul (f := fun x => (x - m_x) * Real.exp (t * x)) (g := fun y => Real.exp (-t * y)),
      integral_prod_mul (f := fun x => Real.exp (t * x)) (g := fun y => (y - m_y) * Real.exp (-t * y))]
    have htμ := hball_μ_int ht
    have htν := hball_ν_int ht
    have htνr := hball_νr_int ht
    have hMμ_pos : 0 < mgf id μ t := mgf_pos hμ_t
    have hMν_pos : 0 < mgf id ν (-t) := mgf_pos hν_nt
    have hIx : (∫ x, (x - m_x) * Real.exp (t * x) ∂μ) = mgf id μ t * deriv (centeredCGF μ) t := by
      have hrew : (fun x => (x - m_x) * Real.exp (t * x)) = fun x => x * Real.exp (t * x) - m_x * Real.exp (t * x) :=
        funext fun x => by ring
      rw [hrew, integral_sub hμ_xexp (hμ_t.const_mul m_x), integral_const_mul,
        deriv_centeredCGF_eq htμ, deriv_cgf htμ]
      let Ix : ℝ := ∫ x, x * Real.exp (t * x) ∂μ
      change Ix - m_x * mgf id μ t = mgf id μ t * (Ix / mgf id μ t - m_x)
      field_simp [hMμ_pos.ne']
    have hIy : (∫ y, (y - m_y) * Real.exp (-t * y) ∂ν) =
        -(mgf id ν (-t) * deriv (centeredCGF (reflectMeasure ν)) t) := by
      have hrew : (fun y => (y - m_y) * Real.exp (-t * y)) = fun y => y * Real.exp (-t * y) - m_y * Real.exp (-t * y) :=
        funext fun y => by ring
      rw [hrew, integral_sub hν_yexp (hν_nt.const_mul m_y), integral_const_mul]
      have hd_ref : deriv (centeredCGF (reflectMeasure ν)) t = -(deriv (cgf id ν) (-t) - m_y) := by
        have hfun : centeredCGF (reflectMeasure ν) = fun s => centeredCGF ν (-s) :=
          funext (centeredCGF_reflectMeasure ν)
        rw [hfun, deriv_comp_neg (centeredCGF ν) t, deriv_centeredCGF_eq htν]
      rw [hd_ref, deriv_cgf htν]
      let Iy : ℝ := ∫ y, y * Real.exp (-t * y) ∂ν
      change Iy - m_y * mgf id ν (-t) = -(mgf id ν (-t) * -(Iy / mgf id ν (-t) - m_y))
      field_simp [hMν_pos.ne']
    rw [hIx, hIy]
    change (1 - p) * (mgf id μ t * deriv (centeredCGF μ) t * mgf id ν (-t)) +
        p * (mgf id μ t * -(mgf id ν (-t) * deriv (centeredCGF (reflectMeasure ν)) t)) = _
    ring
  -- Step 3: Conclude `(i) ↔ (ii)`.
  rw [hAR_iff_eq]
  constructor
  · intro hlam_eq
    refine ⟨(1 - p) / p, div_pos (by linarith only [hp_lt1]) hp_pos, ?_⟩
    let hfun : ℝ → ℝ := fun t => centeredCGF (reflectMeasure ν) t - ((1 - p) / p) * centeredCGF μ t
    have hderiv_zero : ∀ t ∈ Ioo (-δ) δ, deriv hfun t = 0 := by
      intro t ht
      have habs : |t| < δ := abs_lt.mpr ht
      have hdiff := hmgf_diff habs
      rw [hlam_eq, sub_self] at hdiff
      have hMμ_pos : 0 < mgf id μ t := mgf_pos (h2δ_mem t (by linarith only [habs, hδ_pos])).1
      have hMν_pos : 0 < mgf id ν (-t) := mgf_pos (h2δ_mem (-t) (by rw [abs_neg]; linarith only [habs, hδ_pos])).2
      have hlin0 : (1 - p) * deriv (centeredCGF μ) t - p * deriv (centeredCGF (reflectMeasure ν)) t = 0 := by
        rcases mul_eq_zero.mp hdiff.symm with hM | hlin
        · exact absurd hM (mul_pos hMμ_pos hMν_pos).ne'
        · exact hlin
      have hd1 : DifferentiableAt ℝ (centeredCGF (reflectMeasure ν)) t :=
        ((analyticAt_cgf (hball_νr_int habs)).sub (analyticAt_const.mul analyticAt_id)).differentiableAt
      have hd2 : DifferentiableAt ℝ (centeredCGF μ) t :=
        ((analyticAt_cgf (hball_μ_int habs)).sub (analyticAt_const.mul analyticAt_id)).differentiableAt
      dsimp only [hfun]
      rw [deriv_fun_sub hd1 (hd2.const_mul _), deriv_const_mul _ hd2]
      field_simp [hp_pos.ne']
      linarith only [hlin0]
    have hdiff_on : DifferentiableOn ℝ hfun (Ioo (-δ) δ) := fun t ht => by
      have habs : |t| < δ := abs_lt.mpr ht
      have hd1 : DifferentiableAt ℝ (centeredCGF (reflectMeasure ν)) t :=
        ((analyticAt_cgf (hball_νr_int habs)).sub (analyticAt_const.mul analyticAt_id)).differentiableAt
      have hd2 : DifferentiableAt ℝ (centeredCGF μ) t :=
        ((analyticAt_cgf (hball_μ_int habs)).sub (analyticAt_const.mul analyticAt_id)).differentiableAt
      exact (hd1.sub (hd2.const_mul _)).differentiableWithinAt
    have hconst : ∀ t ∈ Ioo (-δ) δ, hfun t = hfun 0 := fun t ht =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff_on hderiv_zero ht
        ⟨by linarith only [hδ_pos], hδ_pos⟩
    have h0_val : hfun 0 = 0 := by simp [hfun, centeredCGF_zero]
    have h0_Ioo : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith only [hδ_pos], hδ_pos⟩
    filter_upwards [isOpen_Ioo.mem_nhds h0_Ioo] with t ht
    exact sub_eq_zero.mp ((hconst t ht).trans h0_val)
  · rintro ⟨r, _, heq⟩
    have hr : r = (1 - p) / p :=
      (centeredCGF_ratio_eq_variance_div hnμ hdom heq).trans h1subp_div.symm
    rw [hr] at heq
    have hderiv_ev : deriv (centeredCGF (reflectMeasure ν)) =ᶠ[𝓝 (0 : ℝ)]
        deriv (fun t => ((1 - p) / p) * centeredCGF μ t) := heq.deriv
    have h0_Ioo : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith only [hδ_pos], hδ_pos⟩
    have hmgf_ev : mgf id lamPos =ᶠ[𝓝 (0 : ℝ)] mgf id lamNeg := by
      filter_upwards [hderiv_ev, isOpen_Ioo.mem_nhds h0_Ioo] with t ht_d ht_Ioo
      have habs : |t| < δ := abs_lt.mpr ht_Ioo
      have hd2 : DifferentiableAt ℝ (centeredCGF μ) t :=
        ((analyticAt_cgf (hball_μ_int habs)).sub (analyticAt_const.mul analyticAt_id)).differentiableAt
      have hderiv_t : deriv (centeredCGF (reflectMeasure ν)) t = ((1 - p) / p) * deriv (centeredCGF μ) t := by
        rw [ht_d, deriv_const_mul _ hd2]
      have hdiff := hmgf_diff habs
      rw [hderiv_t] at hdiff
      have hzero : (1 - p) * deriv (centeredCGF μ) t - p * (((1 - p) / p) * deriv (centeredCGF μ) t) = 0 := by
        field_simp [hp_pos.ne']; ring
      rw [hzero, mul_zero] at hdiff
      exact sub_eq_zero.mp hdiff
    exact eq_of_mgf_eventuallyEq_zero h0_mem_lam hmgf_ev

/-! ### 5. Complete Proposition `prop:EW-affine-regression` -/

/-- Proposition `prop:EW-affine-regression`: for nondegenerate probability laws `μ, ν` on `ℝ`
with `0 ∈ int(𝒟(μ) ∩ 𝒟(ν))`, the following are equivalent:
(i) `AffineRegression μ ν`,
(ii) `∃ r > 0, centeredCGF (reflectMeasure ν) =ᶠ[𝓝 0] fun t => r * centeredCGF μ t` (with
     necessarily `r = Var[id; ν] / Var[id; μ]`),
(iii) `∀ k ≥ 3, cumulantCoeff k μ ν = 0`. -/
theorem affineRegression_cumulant_characterization {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hdom : (0 : ℝ) ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν)) :
    (AffineRegression μ ν ↔
      ∃ r > 0, centeredCGF (reflectMeasure ν) =ᶠ[𝓝 (0 : ℝ)] fun t => r * centeredCGF μ t) ∧
    ((∃ r > 0, centeredCGF (reflectMeasure ν) =ᶠ[𝓝 (0 : ℝ)] fun t => r * centeredCGF μ t) ↔
      ∀ k : ℕ, 3 ≤ k → cumulantCoeff k μ ν = 0) ∧
    (AffineRegression μ ν ↔ ∀ k : ℕ, 3 ≤ k → cumulantCoeff k μ ν = 0) := by
  have h1 := affineRegression_iff_centeredCGF_eventuallyEq hnμ hnν hdom
  have h2 := centeredCGF_eventuallyEq_iff_cumulantCoeff_eq_zero hnμ hnν hdom
  exact ⟨h1, h2, h1.trans h2⟩

end LatticeGrowth
