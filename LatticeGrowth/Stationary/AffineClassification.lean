module

public import LatticeGrowth.Probability.GammaCharacterization
public import LatticeGrowth.Probability.GaussianCharacterization
public import LatticeGrowth.Stationary.Nonlinearity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification of affine conditional updates and Proposition `prop:cumulant-dichotomy`

This module completes Proposition `prop:cumulant-dichotomy` (`manuscript/v4-b/main.tex`) under the
exact manuscript hypotheses: nondegenerate boundary laws `μ, ν` with finite third absolute moments
(`MemLp id 3`) and microscopic convexity `(C)` (with no exponential moment assumptions).

Main results:
* `GaussianOrShiftedGammaPair`: condition `(c)` of `prop:cumulant-dichotomy`, stating that `μ, ν`
  are nondegenerate Gaussians or, up to simultaneous reflection `(x, y) ↦ (-x, -y)`, shifted
  common-scale gamma laws `Law(τ₁ + Γ₁)` and `Law(τ₂ - Γ₂)`.
* `nonlinearityCoeff_eq_zero_of_gaussianOrShiftedGammaPair`: converse `(c) → (a)`.
* `ConditionalUpdate.gaussianOrShiftedGammaPair_of_affineOnGaps`: classification `(b) → (c)`,
  handling full real gap support via `gaussian_of_indepFun_linear_forms` and finite lower/upper
  endpoints via `gamma_of_beta_product_representation`.
* `ConditionalUpdate.cumulant_dichotomy`: complete statement of Proposition
  `prop:cumulant-dichotomy` combining parts `(i)` (`0 ≤ C_3` and `(a) ↔ (b) ↔ (c)`) and `(ii)`
  (`APC → 0 < C_3`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

namespace LatticeGrowth

/-- Condition `(c)` of Proposition `prop:cumulant-dichotomy` (`eq:affine-gamma-laws`):
`μ` and `ν` are nondegenerate Gaussians or, up to simultaneous reflection `(x, y) ↦ (-x, -y)`,
shifted independent gamma laws `Law(τ₁ + Γ₁)` and `Law(τ₂ - Γ₂)` with common positive scale
(equivalently common positive rate `r > 0` in Mathlib's `gammaMeasure a r`). -/
@[expose] def GaussianOrShiftedGammaPair (μ ν : Measure ℝ) : Prop :=
  (∃ (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0), 0 < v₁ ∧ 0 < v₂ ∧
    μ = gaussianReal m₁ v₁ ∧ ν = gaussianReal m₂ v₂) ∨
  (∃ (τ₁ τ₂ a₁ a₂ r : ℝ), 0 < a₁ ∧ 0 < a₂ ∧ 0 < r ∧
    μ = (gammaMeasure a₁ r).map (fun x => τ₁ + x) ∧
    ν = (gammaMeasure a₂ r).map (fun y => τ₂ - y)) ∨
  (∃ (τ₁ τ₂ a₁ a₂ r : ℝ), 0 < a₁ ∧ 0 < a₂ ∧ 0 < r ∧
    μ = (gammaMeasure a₁ r).map (fun x => τ₁ - x) ∧
    ν = (gammaMeasure a₂ r).map (fun y => τ₂ + y))

/-! ### 1. Converse `(c) → (a)`: vanishing of `nonlinearityCoeff` -/

/-- A real Gaussian distribution has zero third cumulant (by symmetry around its mean). -/
theorem thirdCumulant_gaussianReal (m : ℝ) (v : ℝ≥0) :
    thirdCumulant (gaussianReal m v) = 0 := by
  unfold thirdCumulant
  rw [integral_id_gaussianReal]
  have hsub : ∫ x, (x - m) ^ 3 ∂gaussianReal m v = ∫ x, x ^ 3 ∂gaussianReal 0 v := by
    have h1 := integral_map (μ := gaussianReal m v) (φ := fun x : ℝ => x - m)
      (f := fun x : ℝ => x ^ 3) (by fun_prop) (continuous_pow 3).aestronglyMeasurable
    rw [gaussianReal_map_sub_const, sub_self] at h1
    exact h1.symm
  rw [hsub]
  have hneg : ∫ x, x ^ 3 ∂gaussianReal 0 v = -(∫ x, x ^ 3 ∂gaussianReal 0 v) := by
    have h1 := integral_map (μ := gaussianReal 0 v) (φ := fun x : ℝ => -x)
      (f := fun x : ℝ => x ^ 3) measurable_neg.aemeasurable
      (continuous_pow 3).aestronglyMeasurable
    rw [show (gaussianReal 0 v).map (fun x : ℝ => -x) = gaussianReal 0 v by
      simpa only [neg_zero] using gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)] at h1
    have hcube : (fun x : ℝ => (-x) ^ 3) = fun x : ℝ => -(x ^ 3) := by funext x; ring
    rw [hcube, integral_neg] at h1
    exact h1
  linarith

private theorem integral_map_const_add {η : Measure ℝ} [IsProbabilityMeasure η]
    (h1 : Integrable id η) (c : ℝ) :
    ∫ x, x ∂η.map (fun x => c + x) = c + ∫ x, x ∂η := by
  have hm : AEStronglyMeasurable (fun x : ℝ => x) (η.map (fun x => c + x)) :=
    aestronglyMeasurable_id
  have h1' : Integrable (fun x : ℝ => x) η := h1
  rw [integral_map (by fun_prop) hm,
    integral_add (integrable_const c) h1', integral_const, probReal_univ, one_smul]

private theorem integral_map_const_sub {η : Measure ℝ} [IsProbabilityMeasure η]
    (h1 : Integrable id η) (c : ℝ) :
    ∫ x, x ∂η.map (fun x => c - x) = c - ∫ x, x ∂η := by
  have hm : AEStronglyMeasurable (fun x : ℝ => x) (η.map (fun x => c - x)) :=
    aestronglyMeasurable_id
  have h1' : Integrable (fun x : ℝ => x) η := h1
  rw [integral_map (by fun_prop) hm,
    integral_sub (integrable_const c) h1', integral_const, probReal_univ, one_smul]

private theorem variance_map_const_add {η : Measure ℝ} [IsProbabilityMeasure η]
    (h1 : Integrable id η) (c : ℝ) :
    Var[id; η.map (fun x => c + x)] = Var[id; η] := by
  have hmeas : Measurable (fun x : ℝ => c + x) := by fun_prop
  rw [variance_eq_integral aemeasurable_id, variance_eq_integral aemeasurable_id]
  simp only [id_eq]
  rw [integral_map_const_add h1 c, integral_map hmeas.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

private theorem variance_map_const_sub {η : Measure ℝ} [IsProbabilityMeasure η]
    (h1 : Integrable id η) (c : ℝ) :
    Var[id; η.map (fun x => c - x)] = Var[id; η] := by
  have hmeas : Measurable (fun x : ℝ => c - x) := by fun_prop
  rw [variance_eq_integral aemeasurable_id, variance_eq_integral aemeasurable_id]
  simp only [id_eq]
  rw [integral_map_const_sub h1 c, integral_map hmeas.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

private theorem thirdCumulant_map_const_add {η : Measure ℝ} [IsProbabilityMeasure η]
    (h1 : Integrable id η) (c : ℝ) :
    thirdCumulant (η.map (fun x => c + x)) = thirdCumulant η := by
  have hmeas : Measurable (fun x : ℝ => c + x) := by fun_prop
  unfold thirdCumulant
  rw [integral_map_const_add h1 c, integral_map hmeas.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

private theorem thirdCumulant_map_const_sub {η : Measure ℝ} [IsProbabilityMeasure η]
    (h1 : Integrable id η) (c : ℝ) :
    thirdCumulant (η.map (fun x => c - x)) = -thirdCumulant η := by
  have hmeas : Measurable (fun x : ℝ => c - x) := by fun_prop
  unfold thirdCumulant
  rw [integral_map_const_sub h1 c, integral_map hmeas.aemeasurable (by fun_prop)]
  have heq : (fun x : ℝ => (c - x - (c - ∫ z, z ∂η)) ^ 3) =
      fun x : ℝ => -((x - ∫ z, z ∂η) ^ 3) := by funext x; ring
  rw [heq, integral_neg]

/-- Converse `(c) → (a)` of Proposition `prop:cumulant-dichotomy` (i): every Gaussian or
shifted/reflected common-scale gamma pair satisfies `C_3(μ, ν) = 0`. -/
theorem nonlinearityCoeff_eq_zero_of_gaussianOrShiftedGammaPair {μ ν : Measure ℝ}
    (h : GaussianOrShiftedGammaPair μ ν) :
    nonlinearityCoeff μ ν = 0 := by
  rcases h with ⟨m₁, m₂, v₁, v₂, _, _, rfl, rfl⟩ |
    ⟨τ₁, τ₂, a₁, a₂, r, ha₁, ha₂, hr, rfl, rfl⟩ |
    ⟨τ₁, τ₂, a₁, a₂, r, ha₁, ha₂, hr, rfl, rfl⟩
  · unfold nonlinearityCoeff
    rw [thirdCumulant_gaussianReal, thirdCumulant_gaussianReal]
    simp
  · have : IsProbabilityMeasure (gammaMeasure a₁ r) := isProbabilityMeasure_gammaMeasure ha₁ hr
    have : IsProbabilityMeasure (gammaMeasure a₂ r) := isProbabilityMeasure_gammaMeasure ha₂ hr
    have h1₁ : Integrable id (gammaMeasure a₁ r) :=
      (memLp_id_nat_gammaMeasure ha₁ hr 1 one_pos).integrable (by norm_num)
    have h1₂ : Integrable id (gammaMeasure a₂ r) :=
      (memLp_id_nat_gammaMeasure ha₂ hr 1 one_pos).integrable (by norm_num)
    unfold nonlinearityCoeff
    rw [thirdCumulant_map_const_add h1₁ τ₁, variance_map_const_add h1₁ τ₁,
      thirdCumulant_map_const_sub h1₂ τ₂, variance_map_const_sub h1₂ τ₂,
      variance_id_gammaMeasure ha₁ hr, variance_id_gammaMeasure ha₂ hr]
    have ht1 : thirdCumulant (gammaMeasure a₁ r) = 2 * a₁ / r ^ 3 :=
      thirdCenteredMoment_gammaMeasure ha₁ hr
    have ht2 : thirdCumulant (gammaMeasure a₂ r) = 2 * a₂ / r ^ 3 :=
      thirdCenteredMoment_gammaMeasure ha₂ hr
    rw [ht1, ht2]
    field_simp [ha₁.ne', ha₂.ne', hr.ne']
    ring
  · have : IsProbabilityMeasure (gammaMeasure a₁ r) := isProbabilityMeasure_gammaMeasure ha₁ hr
    have : IsProbabilityMeasure (gammaMeasure a₂ r) := isProbabilityMeasure_gammaMeasure ha₂ hr
    have h1₁ : Integrable id (gammaMeasure a₁ r) :=
      (memLp_id_nat_gammaMeasure ha₁ hr 1 one_pos).integrable (by norm_num)
    have h1₂ : Integrable id (gammaMeasure a₂ r) :=
      (memLp_id_nat_gammaMeasure ha₂ hr 1 one_pos).integrable (by norm_num)
    unfold nonlinearityCoeff
    rw [thirdCumulant_map_const_sub h1₁ τ₁, variance_map_const_sub h1₁ τ₁,
      thirdCumulant_map_const_add h1₂ τ₂, variance_map_const_add h1₂ τ₂,
      variance_id_gammaMeasure ha₁ hr, variance_id_gammaMeasure ha₂ hr]
    have ht1 : thirdCumulant (gammaMeasure a₁ r) = 2 * a₁ / r ^ 3 :=
      thirdCenteredMoment_gammaMeasure ha₁ hr
    have ht2 : thirdCumulant (gammaMeasure a₂ r) = 2 * a₂ / r ^ 3 :=
      thirdCenteredMoment_gammaMeasure ha₂ hr
    rw [ht1, ht2]
    field_simp [ha₁.ne', ha₂.ne', hr.ne']
    ring

/-! ### 2. Classification `(b) → (c)` under `(C)` and finite second moments -/

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (D : ConditionalUpdate μ ν)

local notation "𝒰" => (volume.restrict (Ioo (0 : ℝ) 1))
local notation "S" => gapSet μ.support ν.support

local instance : IsProbabilityMeasure 𝒰 := ⟨by simp [Real.volume_Ioo]⟩

/-- Helper: if a continuous function on `ρ.support` is nonnegative `ρ`-a.e., then it is
nonnegative everywhere on `ρ.support`. -/
private theorem nonneg_on_support_of_ae_nonneg {ρ : Measure ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f ρ.support) (hae : ∀ᵐ v ∂ρ, 0 ≤ f v) :
    ∀ v ∈ ρ.support, 0 ≤ f v := by
  intro v hv
  by_contra hlt
  push Not at hlt
  have hpos : 0 < -f v := by linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hf v hv _ (half_pos hpos)
  rw [Measure.mem_support_iff_forall] at hv
  have hball_pos : 0 < ρ (Metric.ball v δ) := hv _ (Metric.ball_mem_nhds v hδ)
  have hae_supp : ∀ᵐ w ∂ρ, w ∈ ρ.support := Measure.support_mem_ae
  have hae_not : ∀ᵐ w ∂ρ, w ∉ Metric.ball v δ := by
    filter_upwards [hae_supp, hae] with w hwS hw0 hw_ball
    have hd := hball w hwS hw_ball
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hnull : ρ (Metric.ball v δ) = 0 := by
    rw [ae_iff] at hae_not
    exact measure_mono_null (fun w hw => not_not.mpr hw) hae_not
  exact hball_pos.ne' hnull

/-- Helper: nondegeneracy is preserved by `x ↦ x - c`. -/
private theorem ne_dirac_map_sub_const {η : Measure ℝ} (hn : ∀ x : ℝ, η ≠ Measure.dirac x)
    (c : ℝ) : ∀ x : ℝ, η.map (fun z => z - c) ≠ Measure.dirac x := by
  intro x h
  apply hn (x + c)
  have hinv : η = (η.map (fun z => z - c)).map (fun z => z + c) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : ((fun z : ℝ => z + c) ∘ fun z : ℝ => z - c) = id := by funext z; simp
    rw [hid, Measure.map_id]
  rw [hinv, h, Measure.map_dirac' (by fun_prop) x]

/-- Helper: nondegeneracy is preserved by `x ↦ c - x`. -/
private theorem ne_dirac_map_const_sub {η : Measure ℝ} (hn : ∀ x : ℝ, η ≠ Measure.dirac x)
    (c : ℝ) : ∀ x : ℝ, η.map (fun z => c - z) ≠ Measure.dirac x := by
  intro x h
  apply hn (c - x)
  have hinv : η = (η.map (fun z => c - z)).map (fun z => c - z) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : ((fun z : ℝ => c - z) ∘ fun z : ℝ => c - z) = id := by funext z; simp
    rw [hid, Measure.map_id]
  rw [hinv, h, Measure.map_dirac' (by fun_prop) x]

/-- Direction `(b) → (c)` of Proposition `prop:cumulant-dichotomy` (i): under `(C)`,
nondegeneracy, and finite second moments, if every conditional-quantile slice `D.theta u`
(`u ∈ (0, 1)`) is affine on `S`, then `(μ, ν)` is a Gaussian or shifted/reflected common-scale
gamma pair. -/
theorem gaussianOrShiftedGammaPair_of_affineOnGaps
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hμ₂ : MemLp id 2 μ) (hν₂ : MemLp id 2 ν)
    (hC : D.ConvexOnGaps)
    (haff : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ α β : ℝ, ∀ v ∈ S, D.theta u v = α + β * v) :
    GaussianOrShiftedGammaPair μ ν := by
  have hM : D.MonotoneOnGaps := hC.monotoneOnGaps
  have hS_supp : S = (gapLaw μ ν).support := hM.gapSet_eq_support
  have hnt : Set.Nontrivial S := nontrivial_gapSet_of_ne_dirac hnμ hnν hμ₂ hν₂
  obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := hnt
  have hex : ∃ v₀ ∈ S, ∃ v₁ ∈ S, v₀ < v₁ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨x₀, hx₀, x₁, hx₁, hlt⟩
    · exact ⟨x₁, hx₁, x₀, hx₀, hgt⟩
  obtain ⟨v₀, hv₀, v₁, hv₁, hv₀₁⟩ := hex
  have hdiff_pos : 0 < v₁ - v₀ := sub_pos.mpr hv₀₁
  let B : ℝ → ℝ := fun u => (D.theta u v₁ - D.theta u v₀) / (v₁ - v₀)
  let A : ℝ → ℝ := fun u => D.theta u v₀ - B u * v₀
  have hB_meas : Measurable B :=
    ((measurable_lowerQuantile (D.kernel v₁)).sub
      (measurable_lowerQuantile (D.kernel v₀))).div_const (v₁ - v₀)
  have hA_meas : Measurable A :=
    (measurable_lowerQuantile (D.kernel v₀)).sub (hB_meas.mul_const v₀)
  have hθ_aff : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ S, D.theta u v = A u + B u * v := by
    intro u hu v hv
    obtain ⟨α, β, hαβ⟩ := haff u hu
    dsimp only [A, B]
    rw [hαβ v hv, hαβ v₀ hv₀, hαβ v₁ hv₁]
    field_simp [hdiff_pos.ne']
    ring
  have hB_Icc : ∀ u ∈ Ioo (0 : ℝ) 1, B u ∈ Icc (0 : ℝ) 1 := by
    intro u hu
    obtain ⟨hl, hr⟩ := hM u hu v₀ hv₀ v₁ hv₁ hv₀₁
    exact ⟨div_nonneg hl hdiff_pos.le, (div_le_one hdiff_pos).mpr hr⟩
  let ρ : Measure ℝ := gapLaw μ ν
  let P : Measure (ℝ × ℝ) := μ.prod ν
  let Q : Measure (ℝ × ℝ) := Measure.prod 𝒰 ρ
  have hmp : MeasurePreserving D.pair Q P := ⟨D.measurable_pair, D.map_pair⟩
  have haeU_Q : ∀ᵐ q ∂Q, q.1 ∈ Ioo (0 : ℝ) 1 :=
    (measurePreserving_fst (μ := 𝒰) (ν := ρ)).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Ioo)
  have haeV_Q : ∀ᵐ q ∂Q, q.2 ∈ S :=
    (measurePreserving_snd (μ := 𝒰) (ν := ρ)).quasiMeasurePreserving.ae (gapSet_mem_ae_gapLaw μ ν)
  -- Split on whether `S` is bounded below, bounded above, or unbounded on both sides.
  by_cases hbb : BddBelow S
  · -- Case 2: `S` is bounded below (`τ₁ = inf supp μ`, `τ₂ = sup supp ν`, shifted gamma).
    right; left
    obtain ⟨M, hM_lb⟩ := hbb
    obtain ⟨x_supp, hx_supp⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
    obtain ⟨y_supp, hy_supp⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
    have hbbμ : BddBelow μ.support := by
      refine ⟨M + y_supp, fun x hx => ?_⟩
      have hmem : x - y_supp ∈ S := by
        rw [gapSet_eq_image_sub]; exact ⟨(x, y_supp), ⟨hx, hy_supp⟩, rfl⟩
      linarith [hM_lb hmem]
    have hbaν : BddAbove ν.support := by
      refine ⟨x_supp - M, fun y hy => ?_⟩
      have hmem : x_supp - y ∈ S := by
        rw [gapSet_eq_image_sub]; exact ⟨(x_supp, y), ⟨hx_supp, hy⟩, rfl⟩
      linarith [hM_lb hmem]
    let τ₁ : ℝ := sInf μ.support
    let τ₂ : ℝ := sSup ν.support
    let ℓ : ℝ := τ₁ - τ₂
    have hτ₁_mem : τ₁ ∈ μ.support :=
      μ.isClosed_support.csInf_mem ⟨x_supp, hx_supp⟩ hbbμ
    have hτ₂_mem : τ₂ ∈ ν.support :=
      ν.isClosed_support.csSup_mem ⟨y_supp, hy_supp⟩ hbaν
    have hℓ_mem : ℓ ∈ S := by
      rw [gapSet_eq_image_sub]; exact ⟨(τ₁, τ₂), ⟨hτ₁_mem, hτ₂_mem⟩, rfl⟩
    have hμ_Iio : μ (Iio τ₁) = 0 := by
      have hsub : Iio τ₁ ⊆ μ.supportᶜ := fun x hx hxS => by
        have : τ₁ ≤ x := csInf_le hbbμ hxS
        linarith [show x < τ₁ from hx]
      exact measure_mono_null hsub Measure.measure_compl_support
    have hν_Ioi : ν (Ioi τ₂) = 0 := by
      have hsub : Ioi τ₂ ⊆ ν.supportᶜ := fun y hy hyS => by
        have : y ≤ τ₂ := le_csSup hbaν hyS
        linarith [show τ₂ < y from hy]
      exact measure_mono_null hsub Measure.measure_compl_support
    -- Endpoint identity `D.theta u ℓ = τ₁` for `𝒰`-a.e. `u`.
    have hae_P_bd : ∀ᵐ p ∂P, τ₁ ≤ p.1 ∧ p.1 ≤ (p.1 - p.2) + τ₂ := by
      have h1 : ∀ᵐ p ∂P, τ₁ ≤ p.1 := by
        have hμ_ge : ∀ᵐ x ∂μ, τ₁ ≤ x := by
          rw [ae_iff]; convert hμ_Iio using 2; ext x; simp
        exact (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hμ_ge
      have h2 : ∀ᵐ p ∂P, p.2 ≤ τ₂ := by
        have hν_le : ∀ᵐ y ∂ν, y ≤ τ₂ := by
          rw [ae_iff]; convert hν_Ioi using 2; ext y; simp
        exact (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hν_le
      filter_upwards [h1, h2] with p hp1 hp2
      exact ⟨hp1, by linarith⟩
    have hae_Q_bd : ∀ᵐ q ∂Q, τ₁ ≤ D.theta q.1 q.2 ∧ D.theta q.1 q.2 ≤ q.2 + τ₂ := by
      have hm_set : MeasurableSet {p : ℝ × ℝ | τ₁ ≤ p.1 ∧ p.1 ≤ (p.1 - p.2) + τ₂} :=
        (measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_le measurable_fst ((measurable_fst.sub measurable_snd).add measurable_const))
      have h := hmp.quasiMeasurePreserving.ae hae_P_bd
      filter_upwards [h] with ⟨u, v⟩ huv
      change τ₁ ≤ D.theta u v ∧ D.theta u v ≤ (D.theta u v - (D.theta u v - v)) + τ₂ at huv
      exact ⟨huv.1, by linarith [huv.2]⟩
    have hae_u_ell : ∀ᵐ u ∂𝒰, D.theta u ℓ = τ₁ := by
      have hprod := Measure.ae_ae_of_ae_prod hae_Q_bd
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hprod] with u hu hu_ae
      have hlow_cont : ContinuousOn (fun v => D.theta u v - τ₁) ρ.support := by
        rw [← hS_supp]
        exact (hC u hu).2.sub continuousOn_const
      have hhigh_cont : ContinuousOn (fun v => v + τ₂ - D.theta u v) ρ.support := by
        rw [← hS_supp]
        exact (continuousOn_id.add continuousOn_const).sub (hC u hu).2
      have h1 := nonneg_on_support_of_ae_nonneg hlow_cont
        (hu_ae.mono fun v hv => sub_nonneg.mpr hv.1) ℓ (hS_supp ▸ hℓ_mem)
      have h2 := nonneg_on_support_of_ae_nonneg hhigh_cont
        (hu_ae.mono fun v hv => sub_nonneg.mpr hv.2) ℓ (hS_supp ▸ hℓ_mem)
      dsimp only [ℓ] at h1 h2
      linarith
    -- Shift to nonnegative `μ₁ = Law(X - τ₁)` and `μ₂ = Law(τ₂ - Y)` and apply Lukacs.
    let f₁ : ℝ → ℝ := fun x => x - τ₁
    let f₂ : ℝ → ℝ := fun y => τ₂ - y
    let μ₁ : Measure ℝ := μ.map f₁
    let μ₂ : Measure ℝ := ν.map f₂
    let β : Measure ℝ := Measure.map B 𝒰
    have hf₁ : Measurable f₁ := by fun_prop
    have hf₂ : Measurable f₂ := by fun_prop
    have : IsProbabilityMeasure μ₁ :=
      ⟨by rw [Measure.map_apply hf₁ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure μ₂ :=
      ⟨by rw [Measure.map_apply hf₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have : IsProbabilityMeasure β :=
      ⟨by rw [Measure.map_apply hB_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hμ₁2 : MemLp id 2 μ₁ :=
      (memLp_map_measure_iff (p := 2) aestronglyMeasurable_id hf₁.aemeasurable).mpr
        (hμ₂.sub (memLp_const τ₁))
    have hμ₂2 : MemLp id 2 μ₂ :=
      (memLp_map_measure_iff (p := 2) aestronglyMeasurable_id hf₂.aemeasurable).mpr
        ((memLp_const τ₂).sub hν₂)
    have hμ₁_nn : μ₁ (Iio 0) = 0 := by
      rw [Measure.map_apply hf₁ measurableSet_Iio]
      have : f₁ ⁻¹' Iio 0 = Iio τ₁ := by ext x; simp [f₁]
      rw [this, hμ_Iio]
    have hμ₂_nn : μ₂ (Iio 0) = 0 := by
      rw [Measure.map_apply hf₂ measurableSet_Iio]
      have : f₂ ⁻¹' Iio 0 = Ioi τ₂ := by ext y; simp [f₂]
      rw [this, hν_Ioi]
    have hβ_Icc : ∀ᵐ b ∂β, b ∈ Icc (0 : ℝ) 1 := by
      refine (ae_map_iff hB_meas.aemeasurable measurableSet_Icc).mpr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hB_Icc u hu
    have hrep : μ₁.prod μ₂ =
        (β.prod ((μ₁.prod μ₂).map (fun q : ℝ × ℝ => q.1 + q.2))).map
          (fun q : ℝ × ℝ => (q.1 * q.2, (1 - q.1) * q.2)) := by
      have hprod_eq : μ₁.prod μ₂ = P.map (Prod.map f₁ f₂) :=
        Measure.map_prod_map μ ν hf₁ hf₂
      have hW_eq : (μ₁.prod μ₂).map (fun q : ℝ × ℝ => q.1 + q.2) = ρ.map (fun v => v - ℓ) := by
        rw [hprod_eq, Measure.map_map (by fun_prop) (hf₁.prodMap hf₂)]
        dsimp only [ρ]
        rw [gapLaw_eq_map μ ν, Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1; funext ⟨x, y⟩; simp [f₁, f₂, ℓ]; ring
      have hsplit_meas : Measurable (fun q : ℝ × ℝ => (q.1 * q.2, (1 - q.1) * q.2)) := by
        fun_prop
      have hsubℓ : Measurable (fun v : ℝ => v - ℓ) := by fun_prop
      have hbw_eq : β.prod (ρ.map (fun v => v - ℓ)) = Q.map (Prod.map B (fun v => v - ℓ)) :=
        Measure.map_prod_map 𝒰 ρ hB_meas hsubℓ
      rw [hW_eq, hbw_eq, Measure.map_map hsplit_meas (hB_meas.prodMap hsubℓ), hprod_eq]
      dsimp only [P]
      rw [← D.map_pair, Measure.map_map (hf₁.prodMap hf₂) D.measurable_pair]
      refine Measure.map_congr ?_
      have hae_ell_Q : ∀ᵐ q ∂Q, D.theta q.1 ℓ = τ₁ :=
        (measurePreserving_fst (μ := 𝒰) (ν := ρ)).quasiMeasurePreserving.ae hae_u_ell
      filter_upwards [haeU_Q, haeV_Q, hae_ell_Q] with ⟨u, v⟩ hu hv hℓu
      have hA_val : A u + B u * ℓ = τ₁ := by rw [← hθ_aff u hu ℓ hℓ_mem, hℓu]
      simp only [Function.comp_def, Prod.map_apply, ConditionalUpdate.pair, localPair, f₁, f₂]
      rw [hθ_aff u hu v hv]
      ext <;> dsimp only [ℓ] at hA_val ⊢ <;> linarith
    obtain ⟨a₁, a₂, r, ha₁, ha₂, hr, hμ₁_g, hμ₂_g⟩ :=
      gamma_of_beta_product_representation (ne_dirac_map_sub_const hnμ τ₁)
        (ne_dirac_map_const_sub hnν τ₂) hμ₁2 hμ₂2 hμ₁_nn hμ₂_nn hβ_Icc hrep
    refine ⟨τ₁, τ₂, a₁, a₂, r, ha₁, ha₂, hr, ?_, ?_⟩
    · rw [← hμ₁_g, Measure.map_map (by fun_prop) hf₁]
      have hid : ((fun x : ℝ => τ₁ + x) ∘ f₁) = id := by funext x; simp [f₁]
      rw [hid, Measure.map_id]
    · rw [← hμ₂_g, Measure.map_map (by fun_prop) hf₂]
      have hid : ((fun y : ℝ => τ₂ - y) ∘ f₂) = id := by funext y; simp [f₂]
      rw [hid, Measure.map_id]
  · by_cases hba : BddAbove S
    · -- Case 3: `S` is bounded above (`τ₁ = sup supp μ`, `τ₂ = inf supp ν`, reflected shifted gamma).
      right; right
      obtain ⟨M, hM_ub⟩ := hba
      obtain ⟨x_supp, hx_supp⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
      obtain ⟨y_supp, hy_supp⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
      have hbaμ : BddAbove μ.support := by
        refine ⟨M + y_supp, fun x hx => ?_⟩
        have hmem : x - y_supp ∈ S := by
          rw [gapSet_eq_image_sub]; exact ⟨(x, y_supp), ⟨hx, hy_supp⟩, rfl⟩
        linarith [hM_ub hmem]
      have hbbν : BddBelow ν.support := by
        refine ⟨x_supp - M, fun y hy => ?_⟩
        have hmem : x_supp - y ∈ S := by
          rw [gapSet_eq_image_sub]; exact ⟨(x_supp, y), ⟨hx_supp, hy⟩, rfl⟩
        linarith [hM_ub hmem]
      let τ₁ : ℝ := sSup μ.support
      let τ₂ : ℝ := sInf ν.support
      let u_end : ℝ := τ₁ - τ₂
      have hτ₁_mem : τ₁ ∈ μ.support :=
        μ.isClosed_support.csSup_mem ⟨x_supp, hx_supp⟩ hbaμ
      have hτ₂_mem : τ₂ ∈ ν.support :=
        ν.isClosed_support.csInf_mem ⟨y_supp, hy_supp⟩ hbbν
      have hu_mem : u_end ∈ S := by
        rw [gapSet_eq_image_sub]; exact ⟨(τ₁, τ₂), ⟨hτ₁_mem, hτ₂_mem⟩, rfl⟩
      have hμ_Ioi : μ (Ioi τ₁) = 0 := by
        have hsub : Ioi τ₁ ⊆ μ.supportᶜ := fun x hx hxS => by
          have : x ≤ τ₁ := le_csSup hbaμ hxS
          linarith [show τ₁ < x from hx]
        exact measure_mono_null hsub Measure.measure_compl_support
      have hν_Iio : ν (Iio τ₂) = 0 := by
        have hsub : Iio τ₂ ⊆ ν.supportᶜ := fun y hy hyS => by
          have : τ₂ ≤ y := csInf_le hbbν hyS
          linarith [show y < τ₂ from hy]
        exact measure_mono_null hsub Measure.measure_compl_support
      -- Endpoint identity `D.theta u u_end = τ₁` for `𝒰`-a.e. `u`.
      have hae_P_bd : ∀ᵐ p ∂P, (p.1 - p.2) + τ₂ ≤ p.1 ∧ p.1 ≤ τ₁ := by
        have h1 : ∀ᵐ p ∂P, p.1 ≤ τ₁ := by
          have hμ_le : ∀ᵐ x ∂μ, x ≤ τ₁ := by
            rw [ae_iff]; convert hμ_Ioi using 2; ext x; simp
          exact (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hμ_le
        have h2 : ∀ᵐ p ∂P, τ₂ ≤ p.2 := by
          have hν_ge : ∀ᵐ y ∂ν, τ₂ ≤ y := by
            rw [ae_iff]; convert hν_Iio using 2; ext y; simp
          exact (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hν_ge
        filter_upwards [h1, h2] with p hp1 hp2
        exact ⟨by linarith, hp1⟩
      have hae_Q_bd : ∀ᵐ q ∂Q, q.2 + τ₂ ≤ D.theta q.1 q.2 ∧ D.theta q.1 q.2 ≤ τ₁ := by
        have h := hmp.quasiMeasurePreserving.ae hae_P_bd
        filter_upwards [h] with ⟨u, v⟩ huv
        change (D.theta u v - (D.theta u v - v)) + τ₂ ≤ D.theta u v ∧ D.theta u v ≤ τ₁ at huv
        exact ⟨by linarith [huv.1], huv.2⟩
      have hae_u_end : ∀ᵐ u ∂𝒰, D.theta u u_end = τ₁ := by
        have hprod := Measure.ae_ae_of_ae_prod hae_Q_bd
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hprod] with u hu hu_ae
        have hlow_cont : ContinuousOn (fun v => D.theta u v - (v + τ₂)) ρ.support := by
          rw [← hS_supp]
          exact (hC u hu).2.sub (continuousOn_id.add continuousOn_const)
        have hhigh_cont : ContinuousOn (fun v => τ₁ - D.theta u v) ρ.support := by
          rw [← hS_supp]
          exact continuousOn_const.sub (hC u hu).2
        have h1 := nonneg_on_support_of_ae_nonneg hlow_cont
          (hu_ae.mono fun v hv => sub_nonneg.mpr hv.1) u_end (hS_supp ▸ hu_mem)
        have h2 := nonneg_on_support_of_ae_nonneg hhigh_cont
          (hu_ae.mono fun v hv => sub_nonneg.mpr hv.2) u_end (hS_supp ▸ hu_mem)
        dsimp only [u_end] at h1 h2
        linarith
      -- Shift and reflect to nonnegative `μ₁ = Law(τ₁ - X)` and `μ₂ = Law(Y - τ₂)` and apply Lukacs.
      let f₁ : ℝ → ℝ := fun x => τ₁ - x
      let f₂ : ℝ → ℝ := fun y => y - τ₂
      let μ₁ : Measure ℝ := μ.map f₁
      let μ₂ : Measure ℝ := ν.map f₂
      let β : Measure ℝ := Measure.map B 𝒰
      have hf₁ : Measurable f₁ := by fun_prop
      have hf₂ : Measurable f₂ := by fun_prop
      have : IsProbabilityMeasure μ₁ :=
        ⟨by rw [Measure.map_apply hf₁ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure μ₂ :=
        ⟨by rw [Measure.map_apply hf₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure β :=
        ⟨by rw [Measure.map_apply hB_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hμ₁2 : MemLp id 2 μ₁ :=
        (memLp_map_measure_iff (p := 2) aestronglyMeasurable_id hf₁.aemeasurable).mpr
          ((memLp_const τ₁).sub hμ₂)
      have hμ₂2 : MemLp id 2 μ₂ :=
        (memLp_map_measure_iff (p := 2) aestronglyMeasurable_id hf₂.aemeasurable).mpr
          (hν₂.sub (memLp_const τ₂))
      have hμ₁_nn : μ₁ (Iio 0) = 0 := by
        rw [Measure.map_apply hf₁ measurableSet_Iio]
        have : f₁ ⁻¹' Iio 0 = Ioi τ₁ := by ext x; simp [f₁]
        rw [this, hμ_Ioi]
      have hμ₂_nn : μ₂ (Iio 0) = 0 := by
        rw [Measure.map_apply hf₂ measurableSet_Iio]
        have : f₂ ⁻¹' Iio 0 = Iio τ₂ := by ext y; simp [f₂]
        rw [this, hν_Iio]
      have hβ_Icc : ∀ᵐ b ∂β, b ∈ Icc (0 : ℝ) 1 := by
        refine (ae_map_iff hB_meas.aemeasurable measurableSet_Icc).mpr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hB_Icc u hu
      have hrep : μ₁.prod μ₂ =
          (β.prod ((μ₁.prod μ₂).map (fun q : ℝ × ℝ => q.1 + q.2))).map
            (fun q : ℝ × ℝ => (q.1 * q.2, (1 - q.1) * q.2)) := by
        have hprod_eq : μ₁.prod μ₂ = P.map (Prod.map f₁ f₂) :=
          Measure.map_prod_map μ ν hf₁ hf₂
        have hW_eq : (μ₁.prod μ₂).map (fun q : ℝ × ℝ => q.1 + q.2) =
            ρ.map (fun v => u_end - v) := by
          rw [hprod_eq, Measure.map_map (by fun_prop) (hf₁.prodMap hf₂)]
          dsimp only [ρ]
          rw [gapLaw_eq_map μ ν, Measure.map_map (by fun_prop) (by fun_prop)]
          congr 1; funext ⟨x, y⟩; simp [f₁, f₂, u_end]; ring
        have hsplit_meas : Measurable (fun q : ℝ × ℝ => (q.1 * q.2, (1 - q.1) * q.2)) := by
          fun_prop
        have hsubu : Measurable (fun v : ℝ => u_end - v) := by fun_prop
        have hbw_eq : β.prod (ρ.map (fun v => u_end - v)) =
            Q.map (Prod.map B (fun v => u_end - v)) :=
          Measure.map_prod_map 𝒰 ρ hB_meas hsubu
        rw [hW_eq, hbw_eq, Measure.map_map hsplit_meas (hB_meas.prodMap hsubu), hprod_eq]
        dsimp only [P]
        rw [← D.map_pair, Measure.map_map (hf₁.prodMap hf₂) D.measurable_pair]
        refine Measure.map_congr ?_
        have hae_end_Q : ∀ᵐ q ∂Q, D.theta q.1 u_end = τ₁ :=
          (measurePreserving_fst (μ := 𝒰) (ν := ρ)).quasiMeasurePreserving.ae hae_u_end
        filter_upwards [haeU_Q, haeV_Q, hae_end_Q] with ⟨u, v⟩ hu hv huu
        have hA_val : A u + B u * u_end = τ₁ := by rw [← hθ_aff u hu u_end hu_mem, huu]
        simp only [Function.comp_def, Prod.map_apply, ConditionalUpdate.pair, localPair, f₁, f₂]
        rw [hθ_aff u hu v hv]
        ext <;> dsimp only [u_end] at hA_val ⊢ <;> linarith
      obtain ⟨a₁, a₂, r, ha₁, ha₂, hr, hμ₁_g, hμ₂_g⟩ :=
        gamma_of_beta_product_representation (ne_dirac_map_const_sub hnμ τ₁)
          (ne_dirac_map_sub_const hnν τ₂) hμ₁2 hμ₂2 hμ₁_nn hμ₂_nn hβ_Icc hrep
      refine ⟨τ₁, τ₂, a₁, a₂, r, ha₁, ha₂, hr, ?_, ?_⟩
      · rw [← hμ₁_g, Measure.map_map (by fun_prop) hf₁]
        have hid : ((fun x : ℝ => τ₁ - x) ∘ f₁) = id := by funext x; simp [f₁]
        rw [hid, Measure.map_id]
      · rw [← hμ₂_g, Measure.map_map (by fun_prop) hf₂]
        have hid : ((fun y : ℝ => τ₂ + y) ∘ f₂) = id := by funext y; simp [f₂]
        rw [hid, Measure.map_id]
    · -- Case 1: `S` is unbounded both above and below (Gaussian case via Darmois–Skitovich).
      left
      have hB_const : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, B u₁ = B u₂ := by
        have hle_slope : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ ≤ u₂ → B u₁ = B u₂ := by
          intro u₁ hu₁ u₂ hu₂ h12
          have hord : ∀ v ∈ S, A u₁ + B u₁ * v ≤ A u₂ + B u₂ * v := fun v hv => by
            rw [← hθ_aff u₁ hu₁ v hv, ← hθ_aff u₂ hu₂ v hv]
            exact monotoneOn_lowerQuantile (D.kernel v) hu₁ hu₂ h12
          rcases lt_trichotomy (B u₁) (B u₂) with hlt | heq | hgt
          · exfalso
            have hdpos : 0 < B u₂ - B u₁ := sub_pos.mpr hlt
            rw [not_bddBelow_iff] at hbb
            obtain ⟨v, hvS, hvlt⟩ := hbb ((A u₁ - A u₂) / (B u₂ - B u₁))
            have hmul : v * (B u₂ - B u₁) < A u₁ - A u₂ := (lt_div_iff₀ hdpos).mp hvlt
            linarith [hord v hvS]
          · exact heq
          · exfalso
            have hdpos : 0 < B u₁ - B u₂ := sub_pos.mpr hgt
            rw [not_bddAbove_iff] at hba
            obtain ⟨v, hvS, hvgt⟩ := hba ((A u₂ - A u₁) / (B u₁ - B u₂))
            have hmul : A u₂ - A u₁ < v * (B u₁ - B u₂) := (div_lt_iff₀ hdpos).mp hvgt
            linarith [hord v hvS]
        intro u₁ hu₁ u₂ hu₂
        rcases le_total u₁ u₂ with h12 | h21
        · exact hle_slope u₁ hu₁ u₂ hu₂ h12
        · exact (hle_slope u₂ hu₂ u₁ hu₁ h21).symm
      let p : ℝ := B (1 / 2)
      have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hB_eq_p : ∀ u ∈ Ioo (0 : ℝ) 1, B u = p := fun u hu => hB_const u hu (1 / 2) hhalf
      -- Under `P = μ.prod ν`, `(1 - p) X + p Y` and `X - Y` are independent (same law as `(A U, V)`).
      have hind : IndepFun (fun q : ℝ × ℝ => (1 - p) * q.1 + p * q.2)
          (fun q : ℝ × ℝ => q.1 - q.2) P := by
        have hindQ : IndepFun (fun q : ℝ × ℝ => A q.1) (fun q : ℝ × ℝ => q.2) Q :=
          indepFun_prod hA_meas measurable_id
        rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
        dsimp only [P]
        rw [← D.map_pair, Measure.map_map (by fun_prop) D.measurable_pair,
          Measure.map_map (by fun_prop) D.measurable_pair,
          Measure.map_map (by fun_prop) D.measurable_pair]
        have hfst_ae : ((fun q : ℝ × ℝ => (1 - p) * q.1 + p * q.2) ∘ D.pair) =ᵐ[Q]
            fun q => A q.1 := by
          filter_upwards [haeU_Q, haeV_Q] with ⟨u, v⟩ hu hv
          simp only [Function.comp_def, ConditionalUpdate.pair, localPair]
          rw [hθ_aff u hu v hv, hB_eq_p u hu]; ring
        have hsnd_ae : ((fun q : ℝ × ℝ => q.1 - q.2) ∘ D.pair) =ᵐ[Q] fun q => q.2 := by
          filter_upwards [haeU_Q, haeV_Q] with ⟨u, v⟩ _ _
          simp only [Function.comp_def, ConditionalUpdate.pair, localPair]; ring
        have hpair_ae : ((fun q : ℝ × ℝ => ((1 - p) * q.1 + p * q.2, q.1 - q.2)) ∘ D.pair) =ᵐ[Q]
            fun q => (A q.1, q.2) := by
          filter_upwards [hfst_ae, hsnd_ae] with q h1 h2
          exact Prod.ext h1 h2
        rw [Measure.map_congr hpair_ae, Measure.map_congr hfst_ae, Measure.map_congr hsnd_ae]
        exact (indepFun_iff_map_prod_eq_prod_map_map (hA_meas.comp measurable_fst).aemeasurable
          measurable_snd.aemeasurable).mp hindQ
      -- Zero covariance of `(1 - p) X + p Y` and `X - Y` identifies `p = Var(X) / (Var(X) + Var(Y)) ∈ (0, 1)`.
      have ha_pos : 0 < Var[id; μ] := variance_pos_of_ne_dirac hnμ hμ₂
      have hb_pos : 0 < Var[id; ν] := variance_pos_of_ne_dirac hnν hν₂
      have hX2 : MemLp (fun q : ℝ × ℝ => q.1) 2 P := measurePreserving_fst.hasLaw.memLp hμ₂
      have hY2 : MemLp (fun q : ℝ × ℝ => q.2) 2 P := measurePreserving_snd.hasLaw.memLp hν₂
      have hcov0 : cov[fun q : ℝ × ℝ => (1 - p) * q.1 + p * q.2, fun q => q.1 - q.2; P] = 0 :=
        hind.covariance_eq_zero ((hX2.const_mul (1 - p)).add (hY2.const_mul p)) (hX2.sub hY2)
      have hcov_val : cov[fun q : ℝ × ℝ => (1 - p) * q.1 + p * q.2, fun q => q.1 - q.2; P] =
          (1 - p) * Var[id; μ] - p * Var[id; ν] := by
        have hXY : IndepFun (fun q : ℝ × ℝ => q.1) (fun q => q.2) P :=
          indepFun_prod measurable_id measurable_id
        change cov[(fun q : ℝ × ℝ => (1 - p) * q.1) + (fun q => p * q.2),
            (fun q => q.1) - (fun q => q.2); P] = _
        rw [covariance_add_left (hX2.const_mul (1 - p)) (hY2.const_mul p) (hX2.sub hY2),
          covariance_sub_right (hX2.const_mul (1 - p)) hX2 hY2,
          covariance_sub_right (hY2.const_mul p) hX2 hY2,
          covariance_const_mul_left, covariance_const_mul_left,
          covariance_const_mul_left, covariance_const_mul_left,
          covariance_self measurable_fst.aemeasurable, covariance_self measurable_snd.aemeasurable,
          hXY.covariance_eq_zero hX2 hY2, hXY.symm.covariance_eq_zero hY2 hX2,
          measurePreserving_fst.hasLaw.variance_eq, measurePreserving_snd.hasLaw.variance_eq]
        ring
      have hp_eq : (1 - p) * Var[id; μ] = p * Var[id; ν] := by linarith
      have hp_pos : 0 < p := by nlinarith only [hp_eq, ha_pos, hb_pos]
      have hp_lt1 : p < 1 := by nlinarith only [hp_eq, ha_pos, hb_pos]
      obtain ⟨hμ_g, hν_g⟩ := gaussian_of_indepFun_linear_forms hμ₂ hν₂ hp_pos hp_lt1 hind
      exact ⟨∫ x, x ∂μ, ∫ y, y ∂ν, ⟨Var[id; μ], variance_nonneg _ _⟩,
        ⟨Var[id; ν], variance_nonneg _ _⟩, ha_pos, hb_pos, hμ_g, hν_g⟩

/-- Equivalence `(b) ↔ (c)` in Proposition `prop:cumulant-dichotomy` (i). -/
theorem affineOnGaps_iff_gaussianOrShiftedGammaPair
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hμ₃ : MemLp id 3 μ) (hν₃ : MemLp id 3 ν)
    (hC : D.ConvexOnGaps) :
    (∀ u ∈ Ioo (0 : ℝ) 1, ∃ α β : ℝ, ∀ v ∈ S, D.theta u v = α + β * v) ↔
      GaussianOrShiftedGammaPair μ ν :=
  ⟨fun haff => D.gaussianOrShiftedGammaPair_of_affineOnGaps hnμ hnν
      (hμ₃.mono_exponent (by norm_num)) (hν₃.mono_exponent (by norm_num)) hC haff,
    fun hgg => (D.nonlinearityCoeff_eq_zero_iff_affineOnGaps hnμ hnν hμ₃ hν₃ hC).mp
      (nonlinearityCoeff_eq_zero_of_gaussianOrShiftedGammaPair hgg)⟩

/-- Equivalence `(a) ↔ (c)` in Proposition `prop:cumulant-dichotomy` (i). -/
theorem nonlinearityCoeff_eq_zero_iff_gaussianOrShiftedGammaPair
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hμ₃ : MemLp id 3 μ) (hν₃ : MemLp id 3 ν)
    (hC : D.ConvexOnGaps) :
    nonlinearityCoeff μ ν = 0 ↔ GaussianOrShiftedGammaPair μ ν :=
  (D.nonlinearityCoeff_eq_zero_iff_affineOnGaps hnμ hnν hμ₃ hν₃ hC).trans
    (D.affineOnGaps_iff_gaussianOrShiftedGammaPair hnμ hnν hμ₃ hν₃ hC)

/-- **Proposition `prop:cumulant-dichotomy`** (complete nonlinearity dichotomy):
for nondegenerate boundary laws `μ, ν` with finite third absolute moments (`MemLp id 3`):
1. Under microscopic convexity `(C)`, `0 ≤ C_3(μ, ν)` and the three conditions
   `(a) C_3(μ, ν) = 0`,
   `(b) θ_u` is affine on `S` for every `u ∈ (0, 1)`, and
   `(c) (μ, ν)` is a Gaussian pair or (up to simultaneous reflection `(x, y) ↦ (-x, -y)`) a shifted
   common-scale gamma pair `Law(τ₁ + Γ₁), Law(τ₂ - Γ₂)`
   are equivalent.
2. Under approximate polymer convexity `(APC)`, `0 < C_3(μ, ν)`. -/
theorem cumulant_dichotomy
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hμ₃ : MemLp id 3 μ) (hν₃ : MemLp id 3 ν) :
    (D.ConvexOnGaps →
      0 ≤ nonlinearityCoeff μ ν ∧
      (nonlinearityCoeff μ ν = 0 ↔
        ∀ u ∈ Ioo (0 : ℝ) 1, ∃ α β : ℝ, ∀ v ∈ S, D.theta u v = α + β * v) ∧
      ((∀ u ∈ Ioo (0 : ℝ) 1, ∃ α β : ℝ, ∀ v ∈ S, D.theta u v = α + β * v) ↔
        GaussianOrShiftedGammaPair μ ν) ∧
      (nonlinearityCoeff μ ν = 0 ↔ GaussianOrShiftedGammaPair μ ν)) ∧
    (D.ApproxPolymerConvexOnGaps → 0 < nonlinearityCoeff μ ν) :=
  ⟨fun hC =>
    ⟨D.nonlinearityCoeff_nonneg hnμ hnν hμ₃ hν₃ hC,
      D.nonlinearityCoeff_eq_zero_iff_affineOnGaps hnμ hnν hμ₃ hν₃ hC,
      D.affineOnGaps_iff_gaussianOrShiftedGammaPair hnμ hnν hμ₃ hν₃ hC,
      D.nonlinearityCoeff_eq_zero_iff_gaussianOrShiftedGammaPair hnμ hnν hμ₃ hν₃ hC⟩,
    fun hAPC => D.nonlinearityCoeff_pos hnμ hnν hμ₃ hν₃ hAPC⟩

end ConditionalUpdate

end LatticeGrowth
