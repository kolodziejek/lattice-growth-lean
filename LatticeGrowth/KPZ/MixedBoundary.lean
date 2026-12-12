module

public import LatticeGrowth.KPZ.TiltSeparation
public import LatticeGrowth.KPZ.VarianceUpper
public import LatticeGrowth.Path.ExponentialComparison
public import LatticeGrowth.Stationary.PrefixBoundaryTilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed-boundary comparison, window exit mass, and high-deviation event

This module implements the mixed-field comparison step in the proof of the lower bound of
Theorem `thm:variance` (`eq:variance-window-mass`, `eq:variance-mixed-loss`,
`eq:variance-mixed-high`):

1. **Window exit mass (`eq:variance-window-mass`)**: using the tilted vertical exit-mean control
   from `LatticeGrowth.KPZ.TiltSeparation` (`eq:variance-tilted-controls`), for
   `L = ⌈R ϑ N^{2/3}⌉` and `R ≥ max 1 (16 C_tilt)`, the quenched exit-mass event
   `{ω | 1/2 ≤ Q̂_{m,n}(τ_Y ≤ L)}` has probability at least `7/8` (complement at most `1/8`).
2. **Boundary monotonicity and localized `APC` loss (`eq:variance-mixed-loss`)**: on the
   common-uniform coupling, comparing the opposite-tilted field `Ĥ = H^{(-ε,ε)}` (`0 ≤ ε`) with
   the finite-prefix mixed field `H^{mix}` (`mixedHeight ε L`) gives `V̂ ≤ V^{mix}`, `Ĥ ≤ H^{mix}`
   on the south boundary and first `L` vertical boundary sites, and (via
   `variance_barrier_of_good_rect` at `r = N^{-1/3}`)
   `H^{mix}_{m,n} ≥ Ĥ_{m,n} - (log 2 + 2 C₀ C_APC) N^{1/3}` on the intersection of the exit-mass
   and gap-localization events, with loss constant independent of `ϑ` and `R`.
3. **High-deviation event (`eq:variance-mixed-high`)**: combining the exit-mass bound,
   `variance_localization`, Chebyshev's inequality on `Ĥ_{m,n}`, and the tilted mean separation
   `eq:variance-tilt-separation` yields
   `ℙ(H^{mix}_{m,n} - 𝔼[H_{m,n}] ≥ (a/2) ϑ^2 N^{1/3}) ≥ 1/2` (in fact `≥ 5/8`).
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth

section ProbabilityHelpers

/-- Complement identity `P.real (Sᶜ) + P.real S = 1` for any measurable event `S` on a probability
space `P`. -/
theorem probReal_compl_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {S : Set Ω} (hS : MeasurableSet S) :
    P.real (Sᶜ) + P.real S = 1 := by
  have hpart (ω : Ω) :
      (Sᶜ).indicator (fun _ => (1 : ℝ)) ω + S.indicator (fun _ => (1 : ℝ)) ω = 1 := by
    by_cases h : ω ∈ S <;> simp [h]
  have hsum :
      (∫ ω, ((Sᶜ).indicator (fun _ => (1 : ℝ)) ω + S.indicator (fun _ => (1 : ℝ)) ω) ∂P) =
        ∫ _ω, (1 : ℝ) ∂P :=
    integral_congr_ae (ae_of_all _ hpart)
  rw [integral_add ((integrable_const (1 : ℝ)).indicator hS.compl)
      ((integrable_const (1 : ℝ)).indicator hS),
    integral_indicator_const _ hS.compl, integral_indicator_const _ hS,
    integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, mul_one] at hsum
  exact hsum

end ProbabilityHelpers

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (D : ConditionalUpdate μ ν)

/-! ### 1. Quenched vertical exit window mass (`eq:variance-window-mass`) -/

private theorem exit_snd_le {m n : ℕ} (p : UpRightPath m n) : p.exit.2 ≤ n := by
  rcases UpRightPath.exit_on_axes p with ⟨_, h0⟩ | ⟨_, hle⟩
  · omega
  · exact hle

private theorem quenchedPathMeasure_exit_snd_partition (q : TransitionField) (m n L : ℕ) :
    (quenchedPathMeasure q m n).real {p : UpRightPath m n | p.exit.2 ≤ L} +
      (quenchedPathMeasure q m n).real {p : UpRightPath m n | L < p.exit.2} = 1 := by
  have hcompl :
      ({p : UpRightPath m n | p.exit.2 ≤ L})ᶜ = {p : UpRightPath m n | L < p.exit.2} := by
    ext p
    simp
  rw [← hcompl, add_comm]
  exact probReal_compl_add (quenchedPathMeasure q m n) MeasurableSet.of_discrete

private theorem mul_quenchedPathMeasure_gt_le_integral_exit_snd
    (q : TransitionField) (m n L : ℕ) :
    ((L : ℝ) + 1) * (quenchedPathMeasure q m n).real {p : UpRightPath m n | L < p.exit.2} ≤
      ∫ p, (p.exit.2 : ℝ) ∂quenchedPathMeasure q m n := by
  let S : Set (UpRightPath m n) := {p | L < p.exit.2}
  have hpt (p : UpRightPath m n) :
      S.indicator (fun _ => (L : ℝ) + 1) p ≤ (p.exit.2 : ℝ) := by
    by_cases hp : p ∈ S
    · have hlt : L < p.exit.2 := hp
      have hle : L + 1 ≤ p.exit.2 := Nat.succ_le_of_lt hlt
      have hcast : ((L + 1 : ℕ) : ℝ) ≤ (p.exit.2 : ℝ) := Nat.cast_le.mpr hle
      simpa [S, hp, Nat.cast_add] using hcast
    · simp [S, hp]
  have hint := integral_mono (μ := quenchedPathMeasure q m n)
    Integrable.of_finite Integrable.of_finite hpt
  rwa [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm] at hint

private theorem measurable_boundaryQuantileEnvironment_any' (α β : Measure ℝ) :
    Measurable (boundaryQuantileEnvironment α β) := by
  refine Measurable.of_eval fun s => ?_
  cases s with
  | bottom i => exact (measurable_lowerQuantile α).comp (measurable_pi_apply (InputSite.bottom i))
  | left j => exact (measurable_lowerQuantile β).comp (measurable_pi_apply (InputSite.left j))
  | bulk i j => exact measurable_pi_apply (InputSite.bulk i j)

private theorem integrable_quenched_exit_snd (hD : D.MonotoneOnGaps) (a b : ℝ) (m n : ℕ) :
    Integrable
      (fun ω => ∫ p, (p.exit.2 : ℝ) ∂D.diniPathMeasure hD a b ω m n)
      uniformInputMeasure := by
  have hmeas : Measurable
      (fun ω => ∫ p, (p.exit.2 : ℝ) ∂D.diniPathMeasure hD a b ω m n) :=
    (measurable_integral_quenchedPathMeasure (fun p : UpRightPath m n => (p.exit.2 : ℝ))).comp
      ((D.measurable_transitionField (measurable_diniRoute hD)).comp
        (measurable_boundaryQuantileEnvironment_any' _ _))
  refine (integrable_const (n : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have hnn : 0 ≤ ∫ p, (p.exit.2 : ℝ) ∂D.diniPathMeasure hD a b ω m n :=
    integral_nonneg fun p => Nat.cast_nonneg p.exit.2
  have hle : ∫ p, (p.exit.2 : ℝ) ∂D.diniPathMeasure hD a b ω m n ≤ (n : ℝ) := by
    have hm := integral_mono (μ := D.diniPathMeasure hD a b ω m n)
      Integrable.of_finite Integrable.of_finite
      (fun p : UpRightPath m n => (Nat.cast_le.mpr (exit_snd_le p) : (p.exit.2 : ℝ) ≤ (n : ℝ)))
    simpa only [integral_const, probReal_univ, one_smul] using hm
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

/-- Quenched vertical exit-window mass estimate (`eq:variance-window-mass`): if the annealed
vertical exit mean at tilts `(-ε, ε)` is at most `C_tilt * ϑ * N^{2/3}` and `R ≥ max 1 (16 C_tilt)`
with `L = ⌈R ϑ N^{2/3}⌉`, then `{ω | 1/2 ≤ Q̂_{m,n}(τ_Y ≤ L)}` has complement probability at most
`1/8` and probability at least `7/8`. -/
theorem window_exit_mass_ge_seven_eighths
    (hD : D.MonotoneOnGaps) {ε C_tilt ϑ N R : ℝ} {m n : ℕ}
    (hC_tilt : 0 < C_tilt) (hϑ : 0 < ϑ) (hN : 0 < N)
    (hR : max 1 (16 * C_tilt) ≤ R)
    (hexit : D.coupledAnnealedExit hD (-ε) ε (fun p : UpRightPath m n => p.exit.2) ≤
      C_tilt * ϑ * N ^ (2 / 3 : ℝ)) :
    let L : ℕ := Nat.ceil (R * ϑ * N ^ (2 / 3 : ℝ))
    let E₁ : Set (InputSite → ℝ) :=
      {ω | (1 / 2 : ℝ) ≤
        (D.diniPathMeasure hD (-ε) ε ω m n).real {p : UpRightPath m n | p.exit.2 ≤ L}}
    uniformInputMeasure.real (E₁ᶜ) ≤ 1 / 8 ∧
      (7 / 8 : ℝ) ≤ uniformInputMeasure.real E₁ := by
  intro L E₁
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR)
  have h16C : 16 * C_tilt ≤ R := (le_max_right _ _).trans hR
  have hN23_pos : 0 < N ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hN _
  have hL_ge : R * ϑ * N ^ (2 / 3 : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hL1_pos : 0 < (L : ℝ) + 1 := by positivity
  let Z : (InputSite → ℝ) → ℝ := fun ω =>
    (D.diniPathMeasure hD (-ε) ε ω m n).real {p : UpRightPath m n | L < p.exit.2}
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun _ => measureReal_nonneg
  have hZ_int : Integrable Z uniformInputMeasure :=
    D.integrable_diniPathMeasure_real hD (-ε) ε m n {p : UpRightPath m n | L < p.exit.2}
  have hpt : ∀ ω, ((L : ℝ) + 1) * Z ω ≤
      ∫ p, (p.exit.2 : ℝ) ∂D.diniPathMeasure hD (-ε) ε ω m n := fun ω =>
    mul_quenchedPathMeasure_gt_le_integral_exit_snd _ m n L
  have hint_le : ((L : ℝ) + 1) * (∫ ω, Z ω ∂uniformInputMeasure) ≤
      C_tilt * ϑ * N ^ (2 / 3 : ℝ) := by
    have hmono := integral_mono (hZ_int.const_mul ((L : ℝ) + 1))
      (D.integrable_quenched_exit_snd hD (-ε) ε m n) hpt
    rw [integral_const_mul] at hmono
    exact hmono.trans hexit
  have hEZ_le : ∫ ω, Z ω ∂uniformInputMeasure ≤ C_tilt / R := by
    have hRϑN_pos : 0 < R * ϑ * N ^ (2 / 3 : ℝ) := by positivity
    have hRϑN_le : R * ϑ * N ^ (2 / 3 : ℝ) ≤ (L : ℝ) + 1 := by linarith
    have h1 : (R * ϑ * N ^ (2 / 3 : ℝ)) * (∫ ω, Z ω ∂uniformInputMeasure) ≤
        C_tilt * ϑ * N ^ (2 / 3 : ℝ) := by
      have hEZ_nn : 0 ≤ ∫ ω, Z ω ∂uniformInputMeasure := integral_nonneg hZ_nn
      exact (mul_le_mul_of_nonneg_right hRϑN_le hEZ_nn).trans hint_le
    have hdiv := (le_div_iff₀' hRϑN_pos).mpr h1
    have hcancel : (C_tilt * ϑ * N ^ (2 / 3 : ℝ)) / (R * ϑ * N ^ (2 / 3 : ℝ)) = C_tilt / R := by
      field_simp [hR_pos.ne', hϑ.ne', hN23_pos.ne']
    rwa [hcancel] at hdiv
  have hE₁_meas : MeasurableSet E₁ :=
    measurableSet_le measurable_const
      (D.measurable_diniPathMeasure_real hD (-ε) ε m n {p : UpRightPath m n | p.exit.2 ≤ L})
  have hsub : E₁ᶜ ⊆ {ω | (1 / 2 : ℝ) ≤ Z ω} := by
    intro ω hω
    have hlt : (D.diniPathMeasure hD (-ε) ε ω m n).real {p : UpRightPath m n | p.exit.2 ≤ L} <
        1 / 2 := not_le.mp hω
    have hpart := quenchedPathMeasure_exit_snd_partition
      (D.diniTransitionField hD (-ε) ε ω) m n L
    change (D.diniPathMeasure hD (-ε) ε ω m n).real {p : UpRightPath m n | p.exit.2 ≤ L} +
      Z ω = 1 at hpart
    change (1 / 2 : ℝ) ≤ Z ω
    linarith
  have hmarkov : (1 / 2 : ℝ) * uniformInputMeasure.real {ω | (1 / 2 : ℝ) ≤ Z ω} ≤
      ∫ ω, Z ω ∂uniformInputMeasure :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hZ_nn) hZ_int (1 / 2 : ℝ)
  have hcompl_le : uniformInputMeasure.real (E₁ᶜ) ≤ 1 / 8 := by
    have hm : uniformInputMeasure.real (E₁ᶜ) ≤
        uniformInputMeasure.real {ω | (1 / 2 : ℝ) ≤ Z ω} :=
      measureReal_mono hsub (measure_ne_top _ _)
    have h2CR : 2 * (C_tilt / R) ≤ 1 / 8 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
      have hdiv : C_tilt / R ≤ 1 / 16 := by
        rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 16)]
        linarith
      linarith
    linarith
  have hprob_ge : (7 / 8 : ℝ) ≤ uniformInputMeasure.real E₁ := by
    have hsum := probReal_compl_add uniformInputMeasure hE₁_meas
    linarith
  exact ⟨hcompl_le, hprob_ge⟩

/-! ### 2. Deterministic boundary comparison and localized `APC` loss (`eq:variance-mixed-loss`) -/

omit [IsProbabilityMeasure μ] in
/-- At any sample `ω` with all coordinates in `(0, 1)`, `mixedEnvironment μ ν ε L ω` takes values
in `inputDomain μ ν` whenever `ε` is an admissible exponential tilt for `ν`. -/
theorem mixedEnvironment_mem_inputDomain [IsProbabilityMeasure μ]
    {ε : ℝ} (hν_pos : Integrable (fun y => Real.exp (ε * y)) ν) (L : ℕ)
    {ω : InputSite → ℝ} (hω : ∀ s, ω s ∈ Ioo (0 : ℝ) 1) :
    ∀ s, mixedEnvironment μ ν ε L ω s ∈ inputDomain μ ν s := by
  let _ := isProbabilityMeasure_tilted hν_pos
  intro s
  cases s with
  | bottom i =>
    exact lowerQuantile_mem_support μ (hω (.bottom i))
  | left j =>
    dsimp [mixedEnvironment, mixedBoundaryQuantile, inputDomain]
    split_ifs
    · exact (tilted_absolutelyContinuous ν (fun y => ε * y)).support_mono
        (lowerQuantile_mem_support _ (hω (.left j)))
    · exact lowerQuantile_mem_support ν (hω (.left j))
  | bulk i j =>
    exact hω (.bulk i j)

private theorem tilted_inputDomain_of_Ioo' {ω : InputSite → ℝ} (hω : ∀ s, ω s ∈ Ioo (0 : ℝ) 1)
    {a b : ℝ} (ha : Integrable (fun x => Real.exp (a * x)) μ)
    (hb : Integrable (fun y => Real.exp (b * y)) ν) :
    ∀ s, boundaryQuantileEnvironment
      (μ.tilted (fun x => a * x)) (ν.tilted (fun y => b * y)) ω s ∈ inputDomain μ ν s := by
  let _ := isProbabilityMeasure_tilted ha
  let _ := isProbabilityMeasure_tilted hb
  intro s
  cases s with
  | bottom i =>
    exact (tilted_absolutelyContinuous μ (fun x => a * x)).support_mono
      (lowerQuantile_mem_support _ (hω (.bottom i)))
  | left j =>
    exact (tilted_absolutelyContinuous ν (fun y => b * y)).support_mono
      (lowerQuantile_mem_support _ (hω (.left j)))
  | bulk i j =>
    exact hω (.bulk i j)

private theorem lowerQuantile_tilted_neg_le_self {η : Measure ℝ} [IsProbabilityMeasure η]
    {ε u : ℝ} (hε : 0 ≤ ε) (hint : Integrable (fun x => Real.exp (-ε * x)) η)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    lowerQuantile (η.tilted (fun x => -ε * x)) u ≤ lowerQuantile η u := by
  have hint0 : Integrable (fun x => Real.exp ((0 : ℝ) * x)) η := by simp
  have hmono := lowerQuantile_tilted_mono η (by linarith : -ε ≤ (0 : ℝ)) hint hint0 hu
  have hz : (fun x : ℝ => (0 : ℝ) * x) = 0 := by funext x; simp
  simpa only [hz, tilted_zero] using hmono

private theorem lowerQuantile_self_le_tilted_pos {η : Measure ℝ} [IsProbabilityMeasure η]
    {ε u : ℝ} (hε : 0 ≤ ε) (hint : Integrable (fun y => Real.exp (ε * y)) η)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    lowerQuantile η u ≤ lowerQuantile (η.tilted (fun y => ε * y)) u := by
  have hint0 : Integrable (fun y => Real.exp ((0 : ℝ) * y)) η := by simp
  have hmono := lowerQuantile_tilted_mono η hε hint0 hint hu
  have hz : (fun y : ℝ => (0 : ℝ) * y) = 0 := by funext y; simp
  simpa only [hz, tilted_zero] using hmono

/-- Deterministic edge ordering `EdgeOrdered (Ĥ) (H^{mix})` between the opposite-tilted field
`D.coupledHeight (-ε) ε ω` (`0 ≤ ε`) and the finite-prefix mixed field `D.mixedHeight ε L ω` at any
sample `ω` with coordinates in `(0, 1)` (`lem:monotone`). -/
theorem edgeOrdered_coupledHeight_mixedHeight
    (hD : D.MonotoneOnGaps) {ε : ℝ} (hε : 0 ≤ ε)
    (hμ_neg : Integrable (fun x => Real.exp (-ε * x)) μ)
    (hν_pos : Integrable (fun y => Real.exp (ε * y)) ν)
    (L : ℕ) {ω : InputSite → ℝ} (hω : ∀ s, ω s ∈ Ioo (0 : ℝ) 1) :
    EdgeOrdered (D.coupledHeight (-ε) ε ω) (D.mixedHeight ε L ω) := by
  have hdom_hat := tilted_inputDomain_of_Ioo' (μ := μ) (ν := ν) hω hμ_neg hν_pos
  have hdom_mix := mixedEnvironment_mem_inputDomain (μ := μ) (ν := ν) hν_pos L hω
  refine edgeOrdered_of_boundaries hD
    (fun i => boundaryQuantileEnvironment
      (μ.tilted (fun x => -ε * x)) (ν.tilted (fun y => ε * y)) ω (.bottom i))
    (fun j => boundaryQuantileEnvironment
      (μ.tilted (fun x => -ε * x)) (ν.tilted (fun y => ε * y)) ω (.left j))
    (fun i => mixedEnvironment μ ν ε L ω (.bottom i))
    (fun j => mixedEnvironment μ ν ε L ω (.left j))
    (fun i j => ω (.bulk i j))
    (fun i j => hω (.bulk i j))
    (fun i => hdom_hat (.bottom i))
    (fun j => hdom_hat (.left j))
    (fun i => hdom_mix (.bottom i))
    (fun j => hdom_mix (.left j))
    (fun i => ?_) (fun j => ?_)
  · dsimp [boundaryQuantileEnvironment, boundaryQuantile, mixedEnvironment, mixedBoundaryQuantile]
    exact lowerQuantile_tilted_neg_le_self hε hμ_neg (hω (.bottom i))
  · dsimp [boundaryQuantileEnvironment, boundaryQuantile, mixedEnvironment, mixedBoundaryQuantile]
    split_ifs
    · exact le_rfl
    · exact lowerQuantile_self_le_tilted_pos hε hν_pos (hω (.left j))

/-- Pointwise incoming gap comparison `V̂_{i,j} ≤ V^{mix}_{i,j}` for `0 ≤ ε` (`lem:monotone`). -/
theorem coupledGap_le_mixedGap
    (hD : D.MonotoneOnGaps) {ε : ℝ} (hε : 0 ≤ ε)
    (hμ_neg : Integrable (fun x => Real.exp (-ε * x)) μ)
    (hν_pos : Integrable (fun y => Real.exp (ε * y)) ν)
    (L : ℕ) {ω : InputSite → ℝ} (hω : ∀ s, ω s ∈ Ioo (0 : ℝ) 1) (i j : ℕ) :
    D.coupledGap (-ε) ε ω i j ≤ D.mixedGap ε L ω i j :=
  (D.edgeOrdered_coupledHeight_mixedHeight hD hε hμ_neg hν_pos L hω).gap_le i j

omit [IsProbabilityMeasure ν] in
/-- Along the south boundary `(i, 0)`, `Ĥ_{i,0} ≤ H^{mix}_{i,0}` for `0 ≤ ε`. -/
theorem coupledHeight_le_mixedHeight_bottom
    {ε : ℝ} (hε : 0 ≤ ε) (hμ_neg : Integrable (fun x => Real.exp (-ε * x)) μ)
    (L : ℕ) {ω : InputSite → ℝ} (hω : ∀ s, ω s ∈ Ioo (0 : ℝ) 1) (i : ℕ) :
    D.coupledHeight (-ε) ε ω i 0 ≤ D.mixedHeight ε L ω i 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep :
        lowerQuantile (μ.tilted (fun x => -ε * x)) (ω (.bottom i)) ≤
          lowerQuantile μ (ω (.bottom i)) :=
      lowerQuantile_tilted_neg_le_self hε hμ_neg (hω (.bottom i))
    simpa only [coupledHeight, mixedHeight, inputHeight, heightField, height_bottom_succ,
      boundaryQuantileEnvironment, boundaryQuantile, mixedEnvironment,
      mixedBoundaryQuantile] using add_le_add ih hstep

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Along the first `L` vertical boundary sites `(0, j)` (`j ≤ L`), `Ĥ_{0,j} = H^{mix}_{0,j}`. -/
theorem coupledHeight_eq_mixedHeight_left_of_le
    (ε : ℝ) {L j : ℕ} (hj : j ≤ L) (ω : InputSite → ℝ) :
    D.coupledHeight (-ε) ε ω 0 j = D.mixedHeight ε L ω 0 j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_lt : j < L := Nat.lt_of_succ_le hj
    have ih' := ih (Nat.le_of_succ_le hj)
    simpa only [coupledHeight, mixedHeight, inputHeight, heightField, height_left_succ,
      boundaryQuantileEnvironment, boundaryQuantile, mixedEnvironment, mixedBoundaryQuantile,
      hj_lt, ↓reduceIte] using
      congrArg (· + lowerQuantile (ν.tilted (fun y => ε * y)) (ω (.left j))) ih'

/-- Localized `APC` height comparison between `H^{mix}` and `Ĥ = H^{(-ε,ε)}` at scale
`r = N^{-1/3}` (`eq:variance-mixed-loss`): on the intersection of the full-measure uniform-level
event, the quenched exit-mass event `{Q̂_{m,n}(τ_Y ≤ L) ≥ 1/2}`, and `𝒢^{-ε}_{m,n}(N^{-1/3})`,
`H^{mix}_{m,n} ≥ Ĥ_{m,n} - (log 2 + 2 C₀ C_APC) N^{1/3}`, with loss constant independent of `ϑ`
and `R`. -/
theorem mixedHeight_ge_coupledHeight_sub_loss
    {r₀ C_APC : ℝ} (hAPC : D.ApproxPolymerConvexWith r₀ C_APC)
    {ε N C₀ : ℝ} {m n L : ℕ}
    (hε : 0 ≤ ε)
    (hμ_neg : Integrable (fun x => Real.exp (-ε * x)) μ)
    (hν_pos : Integrable (fun y => Real.exp (ε * y)) ν)
    (hN : (1 : ℝ) ≤ N)
    (hr_le : N ^ (-1 / 3 : ℝ) ≤ r₀)
    (hmax : max (m : ℝ) (n : ℝ) ≤ C₀ * N)
    {ω : InputSite → ℝ}
    (hω : ∀ s, ω s ∈ Ioo (0 : ℝ) 1)
    (hE₁ : (1 / 2 : ℝ) ≤
      (D.diniPathMeasure hAPC.monotoneOnGaps (-ε) ε ω m n).real
        {p : UpRightPath m n | p.exit.2 ≤ L})
    (hE₂ : ω ∈ D.gapGoodEvent (-ε) m n (N ^ (-1 / 3 : ℝ))) :
    D.coupledHeight (-ε) ε ω m n - (Real.log 2 + 2 * C₀ * C_APC) * N ^ (1 / 3 : ℝ) ≤
      D.mixedHeight ε L ω m n := by
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  let r : ℝ := N ^ (-1 / 3 : ℝ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hN_pos _
  let ωhat : InputSite → ℝ :=
    boundaryQuantileEnvironment (μ.tilted (fun x => -ε * x)) (ν.tilted (fun y => ε * y)) ω
  let ωmix : InputSite → ℝ := mixedEnvironment μ ν ε L ω
  have hdom_hat : ∀ s, ωhat s ∈ inputDomain μ ν s :=
    tilted_inputDomain_of_Ioo' (μ := μ) (ν := ν) hω hμ_neg hν_pos
  have hdom_mix : ∀ s, ωmix s ∈ inputDomain μ ν s :=
    mixedEnvironment_mem_inputDomain (μ := μ) (ν := ν) hν_pos L hω
  let J : Set (ℕ × ℕ) := {q : ℕ × ℕ | q.2 = 0 ∨ (q.1 = 0 ∧ q.2 ≤ L)}
  have hexit_J :
      {p : UpRightPath m n | p.exit ∈ J} = {p : UpRightPath m n | p.exit.2 ≤ L} := by
    ext p
    change (p.exit.2 = 0 ∨ p.exit.1 = 0 ∧ p.exit.2 ≤ L) ↔ p.exit.2 ≤ L
    constructor
    · rintro (h0 | ⟨_, hle⟩)
      · omega
      · exact hle
    · intro hle
      rcases UpRightPath.exit_on_axes p with ⟨_, h0⟩ | ⟨h1, _⟩
      · exact Or.inl h0
      · exact Or.inr ⟨h1, hle⟩
  have hJ_dom : ∀ q ∈ J, ((q.1 ≤ m ∧ q.2 = 0) ∨ (q.1 = 0 ∧ q.2 ≤ n)) →
      D.inputHeight ωhat q.1 q.2 ≤ D.inputHeight ωmix q.1 q.2 := by
    rintro ⟨a, b⟩ hq _
    rcases hq with hb0 | ⟨ha0, hbL⟩
    · dsimp only at hb0
      subst hb0
      exact D.coupledHeight_le_mixedHeight_bottom hε hμ_neg L hω a
    · dsimp only at ha0 hbL
      subst ha0
      exact (D.coupledHeight_eq_mixedHeight_left_of_le ε hbL ω).le
  have hG : D.BarrierGapGood ωhat ωmix m n r := by
    intro i hi j hj
    have hlow := hE₂ i hi j hj
    rw [neg_neg] at hlow
    have hle := D.coupledGap_le_mixedGap hAPC.monotoneOnGaps hε hμ_neg hν_pos L hω i j
    exact ⟨hlow, hle⟩
  have hbar := D.variance_barrier_of_good_rect hAPC hdom_hat hdom_mix m n
    (fun _ _ _ _ => rfl) ⟨hr_pos, hr_le⟩ J hJ_dom hG
  change (D.diniPathMeasure hAPC.monotoneOnGaps (-ε) ε ω m n).real {p | p.exit ∈ J} ≤
    Real.exp (r * (D.mixedHeight ε L ω m n - D.coupledHeight (-ε) ε ω m n) +
      C_APC * ((m : ℝ) + (n : ℝ)) * r ^ 3) at hbar
  rw [hexit_J] at hbar
  have hhalf_le : (1 / 2 : ℝ) ≤
      Real.exp (r * (D.mixedHeight ε L ω m n - D.coupledHeight (-ε) ε ω m n) +
        C_APC * ((m : ℝ) + (n : ℝ)) * r ^ 3) := hE₁.trans hbar
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hhalf_le
  rw [Real.log_exp, one_div, Real.log_inv] at hlog
  -- Bound `C_APC * (m + n) * r^3 ≤ 2 * C₀ * C_APC`.
  have hmn_le : (m : ℝ) + (n : ℝ) ≤ 2 * C₀ * N := by
    have hm_le : (m : ℝ) ≤ C₀ * N := (le_max_left (m : ℝ) (n : ℝ)).trans hmax
    have hn_le : (n : ℝ) ≤ C₀ * N := (le_max_right (m : ℝ) (n : ℝ)).trans hmax
    linarith
  have hNr3 : N * r ^ 3 = 1 := by
    have hN1 : N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
    calc
      N * r ^ 3 = N ^ (1 : ℝ) * (N ^ (-1 / 3 : ℝ) * (N ^ (-1 / 3 : ℝ) * N ^ (-1 / 3 : ℝ))) := by
        dsimp [r]; rw [← hN1]; ring
      _ = 1 := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
        norm_num
  have hcubic_le : C_APC * ((m : ℝ) + (n : ℝ)) * r ^ 3 ≤ 2 * C₀ * C_APC := by
    calc
      C_APC * ((m : ℝ) + (n : ℝ)) * r ^ 3
        ≤ C_APC * (2 * C₀ * N) * r ^ 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmn_le hAPC.nonneg) (pow_nonneg hr_pos.le 3)
      _ = 2 * C₀ * C_APC * (N * r ^ 3) := by ring
      _ = 2 * C₀ * C_APC := by rw [hNr3, mul_one]
  have hr_diff : -(Real.log 2 + 2 * C₀ * C_APC) ≤
      r * (D.mixedHeight ε L ω m n - D.coupledHeight (-ε) ε ω m n) := by
    linarith
  have hN13_pos : 0 < N ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hN_pos _
  have hmul := mul_le_mul_of_nonneg_right hr_diff hN13_pos.le
  have hr_N13 : r * N ^ (1 / 3 : ℝ) = 1 := by
    dsimp [r]
    rw [← Real.rpow_add hN_pos]
    norm_num
  have hrhs : r * (D.mixedHeight ε L ω m n - D.coupledHeight (-ε) ε ω m n) * N ^ (1 / 3 : ℝ) =
      D.mixedHeight ε L ω m n - D.coupledHeight (-ε) ε ω m n := by
    calc
      r * (D.mixedHeight ε L ω m n - D.coupledHeight (-ε) ε ω m n) * N ^ (1 / 3 : ℝ)
        = (D.mixedHeight ε L ω m n - D.coupledHeight (-ε) ε ω m n) * (r * N ^ (1 / 3 : ℝ)) := by
          ring
      _ = D.mixedHeight ε L ω m n - D.coupledHeight (-ε) ε ω m n := by rw [hr_N13, mul_one]
  linarith

/-! ### 3. Chebyshev control and the mixed-field high-deviation event (`eq:variance-mixed-high`) -/

/-- Chebyshev lower-tail complement bound for `D.coupledHeight (-ε) ε · m n`: if `-ε ∈ 𝒥`,
`Var(Ĥ_{m,n}) ≤ C_tilt * ϑ * N^{2/3}`, `1 ≤ ϑ`, and `128 * C_tilt / a^2 ≤ ϑ`, then
`ℙ(Ĥ_{m,n} < 𝔼[Ĥ_{m,n}] - (a/4) ϑ^2 N^{1/3}) ≤ 1/8`. -/
theorem coupledHeight_chebyshev_lower_compl_le
    {ε a C_tilt ϑ N : ℝ} (m n : ℕ)
    (hneg_mem : -ε ∈ stationaryTiltDomain μ ν)
    (ha : 0 < a) (hϑ₁ : (1 : ℝ) ≤ ϑ) (hN : 0 < N)
    (hϑ_cheb : 128 * C_tilt / a ^ 2 ≤ ϑ)
    (hV : D.coupledHeightVariance (-ε) ε m n ≤ C_tilt * ϑ * N ^ (2 / 3 : ℝ)) :
    let μ_hat : ℝ := ∫ ω, D.coupledHeight (-ε) ε ω m n ∂uniformInputMeasure
    let E₃ : Set (InputSite → ℝ) :=
      {ω | μ_hat - (a / 4) * ϑ ^ 2 * N ^ (1 / 3 : ℝ) ≤ D.coupledHeight (-ε) ε ω m n}
    uniformInputMeasure.real (E₃ᶜ) ≤ 1 / 8 := by
  intro μ_hat E₃
  obtain ⟨hsμ, hsν_neg⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hneg_mem
  have hsν : ε ∈ interior (integrableExpSet id ν) := by simpa only [neg_neg] using hsν_neg
  have hintμ : Integrable (fun x => Real.exp (-ε * x)) μ :=
    interior_subset (s := integrableExpSet id μ) hsμ
  have hintν_neg : Integrable (fun y => Real.exp (-(-ε) * y)) ν :=
    interior_subset (s := integrableExpSet id ν) hsν_neg
  have hintν : Integrable (fun y => Real.exp (ε * y)) ν :=
    interior_subset (s := integrableExpSet id ν) hsν
  let μs := μ.tilted (fun x => -ε * x)
  let νs := ν.tilted (fun y => ε * y)
  let _ : IsProbabilityMeasure μs := isProbabilityMeasure_tilted hintμ
  let _ : IsProbabilityMeasure νs := isProbabilityMeasure_tilted hintν
  let _ : IsProbabilityMeasure (ν.tilted (fun y => -(-ε) * y)) :=
    isProbabilityMeasure_tilted hintν_neg
  have hμs₂ : MemLp id 2 μs := memLp_tilted_mul hsμ 2
  have hνs₂_neg : MemLp id 2 (ν.tilted (fun y => -(-ε) * y)) := memLp_tilted_mul hsν_neg 2
  have hH_lp : MemLp (fun ω => D.inputHeight ω m n) 2 (inputMeasure μs νs) := by
    have h := ((D.oppositeTilt (-ε) hintμ hintν_neg).height_covariance hμs₂ hνs₂_neg m n).1
    have hνs_eq : ν.tilted (fun y => -(-ε) * y) = νs := by
      dsimp [νs]; congr 1; funext y; rw [neg_neg]
    have him_eq : inputMeasure μs (ν.tilted (fun y => -(-ε) * y)) = inputMeasure μs νs := by
      simp only [inputMeasure, hνs_eq]
    have hsame : (D.oppositeTilt (-ε) hintμ hintν_neg).inputHeight = D.inputHeight := rfl
    rwa [hsame, him_eq] at h
  have hmp := measurePreserving_boundaryQuantileEnvironment μs νs
  have hsq_prod : Integrable (fun ω => (D.inputHeight ω m n - μ_hat) ^ 2) (inputMeasure μs νs) :=
    (hH_lp.sub (memLp_const μ_hat)).integrable_sq
  have hsq_int : Integrable
      (fun ω => (D.coupledHeight (-ε) ε ω m n - μ_hat) ^ 2) uniformInputMeasure :=
    hmp.integrable_comp_of_integrable hsq_prod
  have hvar_eq :
      (∫ ω, (D.coupledHeight (-ε) ε ω m n - μ_hat) ^ 2 ∂uniformInputMeasure) =
        D.coupledHeightVariance (-ε) ε m n :=
    (variance_eq_integral (D.measurable_coupledHeight (-ε) ε m n).aemeasurable).symm
  let t : ℝ := (a / 4) * ϑ ^ 2 * N ^ (1 / 3 : ℝ)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hsub : E₃ᶜ ⊆ {ω | t ^ 2 ≤ (D.coupledHeight (-ε) ε ω m n - μ_hat) ^ 2} := by
    intro ω hω
    have hlt : D.coupledHeight (-ε) ε ω m n < μ_hat - t := not_le.mp hω
    change t ^ 2 ≤ (D.coupledHeight (-ε) ε ω m n - μ_hat) ^ 2
    nlinarith
  have hmarkov :
      t ^ 2 * uniformInputMeasure.real
          {ω | t ^ 2 ≤ (D.coupledHeight (-ε) ε ω m n - μ_hat) ^ 2} ≤
        D.coupledHeightVariance (-ε) ε m n := by
    rw [← hvar_eq]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hsq_int (t ^ 2)
  have hm : uniformInputMeasure.real (E₃ᶜ) ≤
      uniformInputMeasure.real {ω | t ^ 2 ≤ (D.coupledHeight (-ε) ε ω m n - μ_hat) ^ 2} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hmul_le : t ^ 2 * uniformInputMeasure.real (E₃ᶜ) ≤ C_tilt * ϑ * N ^ (2 / 3 : ℝ) :=
    ((mul_le_mul_of_nonneg_left hm (sq_nonneg t)).trans hmarkov).trans hV
  have hN13_sq : (N ^ (1 / 3 : ℝ)) ^ 2 = N ^ (2 / 3 : ℝ) := by
    rw [sq, ← Real.rpow_add hN]
    norm_num
  have ht_sq : t ^ 2 = (a ^ 2 / 16) * ϑ ^ 4 * N ^ (2 / 3 : ℝ) := by
    calc
      t ^ 2 = (a ^ 2 / 16) * ϑ ^ 4 * (N ^ (1 / 3 : ℝ)) ^ 2 := by dsimp [t]; ring
      _ = (a ^ 2 / 16) * ϑ ^ 4 * N ^ (2 / 3 : ℝ) := by rw [hN13_sq]
  have h128 : 128 * C_tilt ≤ a ^ 2 * ϑ := by
    have := (div_le_iff₀ (sq_pos_of_pos ha)).mp hϑ_cheb
    linarith
  have hϑ_cube : ϑ ≤ ϑ ^ 3 := by
    have hϑ2 : (1 : ℝ) ≤ ϑ ^ 2 := by nlinarith
    nlinarith
  have hcoeff : C_tilt * ϑ ≤ (1 / 8 : ℝ) * ((a ^ 2 / 16) * ϑ ^ 4) := by
    have haϑ : a ^ 2 * ϑ ≤ a ^ 2 * ϑ ^ 3 :=
      mul_le_mul_of_nonneg_left hϑ_cube (sq_nonneg a)
    have h128' : 128 * C_tilt ≤ a ^ 2 * ϑ ^ 3 := h128.trans haϑ
    nlinarith
  have hN23_pos : 0 < N ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hN _
  have hrhs_le : C_tilt * ϑ * N ^ (2 / 3 : ℝ) ≤ (1 / 8 : ℝ) * t ^ 2 := by
    rw [ht_sq]
    have := mul_le_mul_of_nonneg_right hcoeff hN23_pos.le
    linarith
  have hfinal : t ^ 2 * uniformInputMeasure.real (E₃ᶜ) ≤ t ^ 2 * (1 / 8 : ℝ) := by
    linarith
  exact le_of_mul_le_mul_left hfinal (sq_pos_of_pos ht_pos)

/-- Uniform mixed-field high-deviation event (`eq:variance-mixed-high`): under nondegeneracy,
`APC` (`ApproxPolymerConvexWith r₀ C_APC`), `0 ∈ int(𝒟(μ) ∩ 𝒟(ν))`, and
`[-4 sstar, 4 sstar] ⊆ 𝒥`, there exist `a > 0`, `R ≥ 1`, and `ϑ₁ ≥ 1` such that for any fixed
`ϑ ≥ ϑ₁`, there exists `N₀ ≥ 1` such that for all `N ≥ N₀` and all `(m, n)` in the zero-tilt
characteristic window, with `ε = ϑ N^{-1/3}` and `L = ⌈R ϑ N^{2/3}⌉`, we have `L ≤ n`,
`ε ≤ sstar`, and
`ℙ(H^{mix}_{m,n} - 𝔼[H_{m,n}] ≥ (a / 2) ϑ^2 N^{1/3}) ≥ 1 / 2`. -/
theorem exists_mixedHeight_high_event
    {r₀ C_APC : ℝ}
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC_w : D.ApproxPolymerConvexWith r₀ C_APC)
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν))
    {c₀ C₀ A sstar : ℝ} (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀) (hA : 0 ≤ A) (hsstar : 0 < sstar)
    (hJ : Icc (-4 * sstar) (4 * sstar) ⊆ stationaryTiltDomain μ ν) :
    ∃ a > 0, ∃ R ≥ (1 : ℝ), ∃ ϑ₁ ≥ (1 : ℝ),
      ∀ {ϑ : ℝ}, ϑ₁ ≤ ϑ →
        ∃ N₀ ≥ (1 : ℝ),
          ∀ {N : ℝ}, N₀ ≤ N →
            ∀ {m n : ℕ},
              c₀ * N ≤ max (m : ℝ) (n : ℝ) →
              max (m : ℝ) (n : ℝ) ≤ C₀ * N →
              |(m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]| ≤ A * N ^ (2 / 3 : ℝ) →
              let ε := ϑ * N ^ (-1 / 3 : ℝ)
              let L := Nat.ceil (R * ϑ * N ^ (2 / 3 : ℝ))
              L ≤ n ∧
                ε ≤ sstar ∧
                (1 / 2 : ℝ) ≤
                  uniformInputMeasure.real
                    {ω | (a / 2) * ϑ ^ 2 * N ^ (1 / 3 : ℝ) ≤
                      D.mixedHeight ε L ω m n -
                        ∫ ω', D.inputHeight ω' m n ∂inputMeasure μ ν} := by
  have hC₀ : 0 < C₀ := hc₀.trans_le hcC
  have hAPC : D.ApproxPolymerConvexOnGaps := hAPC_w.approxPolymerConvexOnGaps
  obtain ⟨s₀, ⟨hs₀_pos, hs₀_le⟩, a, ha_pos, ϑ₀, hϑ₀_ge, C_tilt, hC_tilt_pos,
    c_coord, hc_coord_pos, N₁, hN₁_ge, htilt⟩ :=
    D.exists_tilt_separation_and_controls hnμ hnν hAPC hdom hc₀ hcC hA hsstar hJ
  obtain ⟨C_loc, hC_loc_pos, hloc⟩ := D.variance_localization hsstar r₀ hJ
  let R : ℝ := max 1 (16 * C_tilt)
  have hR_ge : (1 : ℝ) ≤ R := le_max_left _ _
  let C_loss : ℝ := Real.log 2 + 2 * C₀ * C_APC
  let ϑ₁ : ℝ := max ϑ₀ (max (128 * C_tilt / a ^ 2) (4 * max C_loss 0 / a))
  have hϑ₁_ge : (1 : ℝ) ≤ ϑ₁ := hϑ₀_ge.trans (le_max_left _ _)
  refine ⟨a, ha_pos, R, hR_ge, ϑ₁, hϑ₁_ge, ?_⟩
  intro ϑ hϑ
  have hϑ_ge_one : (1 : ℝ) ≤ ϑ := hϑ₁_ge.trans hϑ
  have hϑ_pos : 0 < ϑ := zero_lt_one.trans_le hϑ_ge_one
  have hϑ_ge_ϑ₀ : ϑ₀ ≤ ϑ := (le_max_left _ _).trans hϑ
  have hϑ_cheb : 128 * C_tilt / a ^ 2 ≤ ϑ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hϑ
  have hϑ_loss_lin : 4 * max C_loss 0 / a ≤ ϑ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hϑ
  have hloss_le : C_loss ≤ (a / 4) * ϑ ^ 2 := by
    have h1 : max C_loss 0 ≤ (a / 4) * ϑ := by
      have := mul_le_mul_of_nonneg_left hϑ_loss_lin (by positivity : 0 ≤ a / 4)
      have hc : (a / 4) * (4 * max C_loss 0 / a) = max C_loss 0 := by
        field_simp [ha_pos.ne']
      linarith
    have h2 : C_loss ≤ max C_loss 0 := le_max_left _ _
    have hϑ_sq : ϑ ≤ ϑ ^ 2 := by nlinarith
    have h3 : (a / 4) * ϑ ≤ (a / 4) * ϑ ^ 2 :=
      mul_le_mul_of_nonneg_left hϑ_sq (by positivity)
    linarith
  -- Choose `N₀` for fixed `(R, ϑ)` so all five large-`N` thresholds hold simultaneously.
  let K_loc : ℝ := Real.exp (9 / (4 * (sstar / 9)))
  let B_r₀ : ℝ := 1 / r₀
  let B_s₀ : ℝ := ϑ / s₀
  let B_L : ℝ := (R * ϑ + 1) / c_coord
  let N_loc : ℝ := 8 * C_loc * C₀ ^ 2 * K_loc
  let N₀ : ℝ := max N₁ (max (max (B_r₀ ^ 3) (B_s₀ ^ 3)) (max (B_L ^ 3) N_loc))
  have hN₀_ge : (1 : ℝ) ≤ N₀ := hN₁_ge.trans (le_max_left _ _)
  refine ⟨N₀, hN₀_ge, ?_⟩
  intro N hN m n hmin hmax hwin ε L
  have hN_N₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN_ge_one : (1 : ℝ) ≤ N := hN₁_ge.trans hN_N₁
  have hN_pos : 0 < N := zero_lt_one.trans_le hN_ge_one
  have hcuberoot : ∀ {B : ℝ}, 0 ≤ B → B ^ 3 ≤ N → B ≤ N ^ (1 / 3 : ℝ) := by
    intro B hB hB3
    have hr := Real.rpow_le_rpow (pow_nonneg hB 3) hB3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hc : (B ^ 3) ^ (1 / 3 : ℝ) = B := by
      rw [← Real.rpow_natCast B 3, ← Real.rpow_mul hB]
      norm_num
    rwa [hc] at hr
  have hr_N13_inv : N ^ (-1 / 3 : ℝ) * N ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hN_pos]
    norm_num
  have hN13_pos : 0 < N ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hN_pos _
  -- Threshold 1: `r = N^{-1/3} ≤ r₀`.
  have hr_le_r₀ : N ^ (-1 / 3 : ℝ) ≤ r₀ := by
    have hr₀_pos : 0 < r₀ := hAPC_w.r0_pos
    have hB3 : B_r₀ ^ 3 ≤ N :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
    have hB : 1 / r₀ ≤ N ^ (1 / 3 : ℝ) := hcuberoot (by positivity) hB3
    have hmul := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ r₀ * N ^ (-1 / 3 : ℝ))
    have h1 : r₀ * N ^ (-1 / 3 : ℝ) * (1 / r₀) = N ^ (-1 / 3 : ℝ) := by
      field_simp [hr₀_pos.ne']
    have h2 : r₀ * N ^ (-1 / 3 : ℝ) * N ^ (1 / 3 : ℝ) = r₀ := by
      rw [mul_assoc, hr_N13_inv, mul_one]
    linarith
  -- Threshold 2: `ε = ϑ * N^{-1/3} ≤ s₀ ≤ sstar`.
  have hε_le_s₀ : ε ≤ s₀ := by
    have hB3 : B_s₀ ^ 3 ≤ N :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hN
    have hB : ϑ / s₀ ≤ N ^ (1 / 3 : ℝ) := hcuberoot (by positivity) hB3
    have hmul := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ s₀ * N ^ (-1 / 3 : ℝ))
    have h1 : s₀ * N ^ (-1 / 3 : ℝ) * (ϑ / s₀) = ε := by
      dsimp [ε]; field_simp [hs₀_pos.ne']
    have h2 : s₀ * N ^ (-1 / 3 : ℝ) * N ^ (1 / 3 : ℝ) = s₀ := by
      rw [mul_assoc, hr_N13_inv, mul_one]
    linarith
  have hε_le_sstar : ε ≤ sstar := hε_le_s₀.trans hs₀_le
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  -- Apply Package C (`htilt`).
  obtain ⟨⟨_, hn_low⟩, hmean_sep, hV_ctrl, heY_ctrl⟩ :=
    htilt hϑ_ge_ϑ₀ hN_N₁ hε_le_s₀ hmin hmax hwin
  -- Threshold 3: `L ≤ n`.
  have hL_le_n : L ≤ n := by
    have hB3 : B_L ^ 3 ≤ N :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
    have hB : (R * ϑ + 1) / c_coord ≤ N ^ (1 / 3 : ℝ) := hcuberoot (by positivity) hB3
    have hmul := mul_le_mul_of_nonneg_left hB hc_coord_pos.le
    have hc : c_coord * ((R * ϑ + 1) / c_coord) = R * ϑ + 1 := by
      field_simp [hc_coord_pos.ne']
    rw [hc] at hmul
    have hN23_ge : (1 : ℝ) ≤ N ^ (2 / 3 : ℝ) := Real.one_le_rpow hN_ge_one (by norm_num)
    have hceil : (L : ℝ) ≤ (R * ϑ + 1) * N ^ (2 / 3 : ℝ) := by
      have h1 : (L : ℝ) ≤ R * ϑ * N ^ (2 / 3 : ℝ) + 1 := by
        dsimp [L]
        exact (Nat.ceil_lt_add_one (by positivity)).le
      nlinarith
    have hsplit : N ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) = N := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have hL_le_coord : (L : ℝ) ≤ c_coord * N := by
      calc
        (L : ℝ) ≤ (R * ϑ + 1) * N ^ (2 / 3 : ℝ) := hceil
        _ ≤ (c_coord * N ^ (1 / 3 : ℝ)) * N ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = c_coord * (N ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ)) := by ring
        _ = c_coord * N := by rw [hsplit]
    exact Nat.cast_le.mp (hL_le_coord.trans hn_low)
  -- Admissibility of `-ε` for `μ` and `+ε` for `ν`.
  have hneg_mem : -ε ∈ stationaryTiltDomain μ ν :=
    hJ ⟨by linarith, by linarith⟩
  obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hneg_mem
  rw [neg_neg] at hsν
  have hμ_neg : Integrable (fun x => Real.exp (-ε * x)) μ :=
    interior_subset (s := integrableExpSet id μ) hsμ
  have hν_pos : Integrable (fun y => Real.exp (ε * y)) ν :=
    interior_subset (s := integrableExpSet id ν) hsν
  -- Define `E₀, E₁, E₂, E₃` and target event `H`.
  let E₀ : Set (InputSite → ℝ) := {ω | ∀ s, ω s ∈ Ioo (0 : ℝ) 1}
  let E₁ : Set (InputSite → ℝ) :=
    {ω | (1 / 2 : ℝ) ≤
      (D.diniPathMeasure hAPC.monotoneOnGaps (-ε) ε ω m n).real
        {p : UpRightPath m n | p.exit.2 ≤ L}}
  let E₂ : Set (InputSite → ℝ) := D.gapGoodEvent (-ε) m n (N ^ (-1 / 3 : ℝ))
  let μ_hat : ℝ := ∫ ω, D.coupledHeight (-ε) ε ω m n ∂uniformInputMeasure
  let μ_zero : ℝ := ∫ ω, D.inputHeight ω m n ∂inputMeasure μ ν
  let E₃ : Set (InputSite → ℝ) :=
    {ω | μ_hat - (a / 4) * ϑ ^ 2 * N ^ (1 / 3 : ℝ) ≤ D.coupledHeight (-ε) ε ω m n}
  let H : Set (InputSite → ℝ) :=
    {ω | (a / 2) * ϑ ^ 2 * N ^ (1 / 3 : ℝ) ≤ D.mixedHeight ε L ω m n - μ_zero}
  -- Complement bounds: `P(E₀ᶜ) = 0`, `P(E₁ᶜ) ≤ 1/8`, `P(E₂ᶜ) ≤ 1/8`, `P(E₃ᶜ) ≤ 1/8`.
  have hE₀_compl : uniformInputMeasure.real (E₀ᶜ) = 0 := by
    have h0 : uniformInputMeasure (E₀ᶜ) = 0 := ae_iff.mp ae_inputLevels
    simp [measureReal_def, h0]
  have hE₁_compl : uniformInputMeasure.real (E₁ᶜ) ≤ 1 / 8 :=
    (D.window_exit_mass_ge_seven_eighths hAPC.monotoneOnGaps hC_tilt_pos hϑ_pos hN_pos
      le_rfl heY_ctrl).1
  have hE₂_compl : uniformInputMeasure.real (E₂ᶜ) ≤ 1 / 8 := by
    have hN_loc_le : N_loc ≤ N :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
    have habs_ε : |-ε| ≤ 2 * sstar := by
      rw [abs_neg, abs_of_pos hε_pos]; linarith
    have hr_pos : 0 < N ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos hN_pos _
    have hloc_bd := hloc (-ε) habs_ε hr_pos hr_le_r₀ m n
    have hinv_r : 1 / (N ^ (-1 / 3 : ℝ)) = N ^ (1 / 3 : ℝ) := by
      rw [div_eq_iff hr_pos.ne']
      linarith [hr_N13_inv]
    have hlog_r : (Real.log (1 / (N ^ (-1 / 3 : ℝ)))) ^ 2 = (1 / 9 : ℝ) * (Real.log N) ^ 2 := by
      rw [hinv_r, Real.log_rpow hN_pos]
      ring
    have hexp_eq :
        Real.exp (-sstar * (Real.log (1 / (N ^ (-1 / 3 : ℝ)))) ^ 2) =
          Real.exp (-(sstar / 9) * (Real.log N) ^ 2) := by
      rw [hlog_r]; congr 1; ring
    have hm_le : (m : ℝ) ≤ C₀ * N := (le_max_left (m : ℝ) (n : ℝ)).trans hmax
    have hn_le : (n : ℝ) ≤ C₀ * N := (le_max_right (m : ℝ) (n : ℝ)).trans hmax
    have hmn_le : (m : ℝ) * (n : ℝ) ≤ C₀ ^ 2 * N ^ 2 := by
      have := mul_le_mul hm_le hn_le (Nat.cast_nonneg n) (by positivity)
      linarith [show (C₀ * N) * (C₀ * N) = C₀ ^ 2 * N ^ 2 by ring]
    have hN3_exp :
        N ^ 3 * Real.exp (-(sstar / 9) * (Real.log N) ^ 2) ≤ K_loc :=
      pow_three_mul_exp_neg_sq_log_le (by positivity : 0 < sstar / 9) hN_ge_one
    have hN2_exp :
        N ^ 2 * Real.exp (-(sstar / 9) * (Real.log N) ^ 2) ≤ K_loc / N := by
      rw [le_div_iff₀ hN_pos]
      calc
        N ^ 2 * Real.exp (-(sstar / 9) * (Real.log N) ^ 2) * N
          = N ^ 3 * Real.exp (-(sstar / 9) * (Real.log N) ^ 2) := by ring
        _ ≤ K_loc := hN3_exp
    calc
      uniformInputMeasure.real (E₂ᶜ)
        ≤ C_loc * (m : ℝ) * (n : ℝ) *
            Real.exp (-sstar * (Real.log (1 / (N ^ (-1 / 3 : ℝ)))) ^ 2) := hloc_bd
      _ = C_loc * ((m : ℝ) * (n : ℝ)) * Real.exp (-(sstar / 9) * (Real.log N) ^ 2) := by
          rw [hexp_eq]; ring
      _ ≤ C_loc * (C₀ ^ 2 * N ^ 2) * Real.exp (-(sstar / 9) * (Real.log N) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmn_le hC_loc_pos.le) (Real.exp_pos _).le
      _ = C_loc * C₀ ^ 2 * (N ^ 2 * Real.exp (-(sstar / 9) * (Real.log N) ^ 2)) := by ring
      _ ≤ C_loc * C₀ ^ 2 * (K_loc / N) :=
          mul_le_mul_of_nonneg_left hN2_exp (by positivity)
      _ = (C_loc * C₀ ^ 2 * K_loc) / N := by ring
      _ ≤ 1 / 8 := by
          rw [div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 8)]
          dsimp [N_loc] at hN_loc_le
          linarith
  have hE₃_compl : uniformInputMeasure.real (E₃ᶜ) ≤ 1 / 8 :=
    D.coupledHeight_chebyshev_lower_compl_le m n hneg_mem ha_pos
      hϑ_ge_one hN_pos hϑ_cheb hV_ctrl
  -- Pointwise inclusion `E₀ ∩ E₁ ∩ E₂ ∩ E₃ ⊆ H`.
  have hincl : E₀ ∩ E₁ ∩ E₂ ∩ E₃ ⊆ H := by
    rintro ω ⟨⟨⟨hω₀, hω₁⟩, hω₂⟩, hω₃⟩
    have hloss := D.mixedHeight_ge_coupledHeight_sub_loss hAPC_w hε_pos.le hμ_neg hν_pos
      hN_ge_one hr_le_r₀ hmax hω₀ hω₁ hω₂
    change (a / 2) * ϑ ^ 2 * N ^ (1 / 3 : ℝ) ≤ D.mixedHeight ε L ω m n - μ_zero
    have hC_loss_N :
        C_loss * N ^ (1 / 3 : ℝ) ≤ ((a / 4) * ϑ ^ 2) * N ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hloss_le hN13_pos.le
    dsimp [C_loss] at hC_loss_N
    change μ_hat - (a / 4) * ϑ ^ 2 * N ^ (1 / 3 : ℝ) ≤ D.coupledHeight (-ε) ε ω m n at hω₃
    change a * ϑ ^ 2 * N ^ (1 / 3 : ℝ) ≤ μ_hat - μ_zero at hmean_sep
    linarith
  have hcompl_sub : Hᶜ ⊆ E₀ᶜ ∪ (E₁ᶜ ∪ (E₂ᶜ ∪ E₃ᶜ)) := by
    intro ω hω
    by_contra hnot
    apply hω
    apply hincl
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · by_contra h0; exact hnot (Or.inl h0)
    · by_contra h1; exact hnot (Or.inr (Or.inl h1))
    · by_contra h2; exact hnot (Or.inr (Or.inr (Or.inl h2)))
    · by_contra h3; exact hnot (Or.inr (Or.inr (Or.inr h3)))
  have hH_meas : MeasurableSet H :=
    measurableSet_le measurable_const ((D.measurable_mixedHeight ε L m n).sub measurable_const)
  have hH_compl_le : uniformInputMeasure.real (Hᶜ) ≤ 3 / 8 := by
    have hm : uniformInputMeasure.real (Hᶜ) ≤
        uniformInputMeasure.real (E₀ᶜ ∪ (E₁ᶜ ∪ (E₂ᶜ ∪ E₃ᶜ))) :=
      measureReal_mono hcompl_sub (measure_ne_top _ _)
    have hu1 := measureReal_union_le (E₀ᶜ) (E₁ᶜ ∪ (E₂ᶜ ∪ E₃ᶜ)) (μ := uniformInputMeasure)
    have hu2 := measureReal_union_le (E₁ᶜ) (E₂ᶜ ∪ E₃ᶜ) (μ := uniformInputMeasure)
    have hu3 := measureReal_union_le (E₂ᶜ) (E₃ᶜ) (μ := uniformInputMeasure)
    linarith
  have hH_prob : (1 / 2 : ℝ) ≤ uniformInputMeasure.real H := by
    have hsum := probReal_compl_add uniformInputMeasure hH_meas
    linarith
  exact ⟨hL_le_n, hε_le_sstar, hH_prob⟩

end ConditionalUpdate

end LatticeGrowth
