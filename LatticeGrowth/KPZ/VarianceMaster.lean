module

public import LatticeGrowth.Analysis.ExitCGFExpansion
public import LatticeGrowth.KPZ.Localization
public import LatticeGrowth.Path.ExponentialComparison
public import LatticeGrowth.Stationary.DiniPaths
public import LatticeGrowth.Stationary.PathTiltComparison
public import LatticeGrowth.Stationary.RainsEJS
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The localized master exit-point tail estimate

This module proves Proposition `prop:variance-master` (`eq:variance-master`) on the common-uniform
coupled height field. It combines the `APC` boundary comparison `lem:variance-barrier`, path tilt
monotonicity `prop:path-tilt-monotonicity`, gap-cutoff localization `prop:variance-localization`,
the common-uniform Rains–EJS identity `prop:rains-ejs`, the uniform cubic cumulant expansion
`eq:tails-exit-expansion`, and horizontal exit translation in distribution `eq:Qtranslation`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace LatticeGrowth

/-- At any interior point of the exponential-moment domain of a nondegenerate probability law `η`,
the cumulant curvature `K_η''(t) = Var(X^{(t)})` is strictly positive (`eq:Delta_s`,
`thm:variance`). -/
theorem iteratedDeriv_two_cgf_pos_of_nonDirac {η : Measure ℝ} [IsProbabilityMeasure η]
    (hnη : ∀ x : ℝ, η ≠ Measure.dirac x)
    {t : ℝ} (ht : t ∈ interior (integrableExpSet id η)) :
    0 < iteratedDeriv 2 (cgf id η) t := by
  rw [← variance_tilted_mul ht]
  have hint : Integrable (fun x => Real.exp (t * x)) η :=
    interior_subset (s := integrableExpSet id η) ht
  let := isProbabilityMeasure_tilted hint
  have hlp : MemLp id 2 (η.tilted (fun x => t * x)) := memLp_tilted_mul ht 2
  apply lt_of_le_of_ne (variance_nonneg ..)
  intro h0
  have he := ae_eq_integral_of_variance_eq_zero hlp h0.symm
  have he_η : id =ᵐ[η] fun _ => ∫ x, id x ∂η.tilted (fun x => t * x) :=
    ae_iff.mpr ((absolutelyContinuous_tilted hint) (ae_iff.mp he))
  have hm := Measure.map_congr (mβ := (inferInstance : MeasurableSpace ℝ)) he_η
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at hm
  exact hnη _ hm

/-- Elementary Cauchy–Schwarz / normalized AM–GM bound for two nonnegative measurable functions
whose squares are integrable with positive integrals (`eq:expHbound`). -/
private theorem integrable_and_integral_mul_le_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nonneg : ∀ ω, 0 ≤ f ω) (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hf2 : Integrable (fun ω => (f ω) ^ 2) P)
    (hg2 : Integrable (fun ω => (g ω) ^ 2) P)
    (hA : 0 < ∫ ω, (f ω) ^ 2 ∂P) (hB : 0 < ∫ ω, (g ω) ^ 2 ∂P) :
    Integrable (fun ω => f ω * g ω) P ∧
      (∫ ω, f ω * g ω ∂P) ≤ Real.sqrt ((∫ ω, (f ω) ^ 2 ∂P) * (∫ ω, (g ω) ^ 2 ∂P)) := by
  have hint : Integrable (fun ω => f ω * g ω) P := by
    refine ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono'
      (hf_meas.mul hg_meas).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_nonneg ω) (hg_nonneg ω))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (f ω - g ω)]
  refine ⟨hint, ?_⟩
  let A := ∫ ω, (f ω) ^ 2 ∂P
  let B := ∫ ω, (g ω) ^ 2 ∂P
  let a := Real.sqrt A
  let b := Real.sqrt B
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hA
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hB
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have ha2 : a ^ 2 = A := Real.sq_sqrt hA.le
  have hb2 : b ^ 2 = B := Real.sq_sqrt hB.le
  have hpt (ω : Ω) :
      f ω * g ω / (a * b) ≤ (1 / 2 : ℝ) * ((f ω) ^ 2 / A + (g ω) ^ 2 / B) := by
    have hsq : 0 ≤ (f ω / a - g ω / b) ^ 2 := sq_nonneg _
    have hexpand :
        (f ω / a - g ω / b) ^ 2 =
          (f ω) ^ 2 / A + (g ω) ^ 2 / B - 2 * (f ω * g ω / (a * b)) := by
      rw [← ha2, ← hb2]
      field_simp [ha_pos.ne', hb_pos.ne']
      ring
    linarith
  have hint_rhs : Integrable (fun ω => (1 / 2 : ℝ) * ((f ω) ^ 2 / A + (g ω) ^ 2 / B)) P :=
    ((hf2.div_const A).add (hg2.div_const B)).const_mul (1 / 2 : ℝ)
  have hint_lhs : Integrable (fun ω => f ω * g ω / (a * b)) P := hint.div_const (a * b)
  have hle := integral_mono hint_lhs hint_rhs hpt
  have hrhs_eq :
      (∫ ω, (1 / 2 : ℝ) * ((f ω) ^ 2 / A + (g ω) ^ 2 / B) ∂P) = 1 := by
    rw [integral_const_mul, integral_add (hf2.div_const A) (hg2.div_const B),
      integral_div, integral_div]
    change (1 / 2 : ℝ) * (A / A + B / B) = 1
    rw [div_self hA.ne', div_self hB.ne']
    norm_num
  rw [integral_div, hrhs_eq] at hle
  have hmul : ∫ ω, f ω * g ω ∂P ≤ a * b := (div_le_one hab_pos).mp hle
  simpa only [a, b, A, B, ← Real.sqrt_mul hA.le] using hmul

private theorem quenchedPathMeasure_exit_fst_compl (q : TransitionField) (M n t : ℕ) :
    (quenchedPathMeasure q M n).real {π | t + 1 ≤ π.exit.1} =
      1 - (quenchedPathMeasure q M n).real {π | (π.exit.1 : ℝ) ≤ (t : ℝ)} := by
  let S₁ : Set (UpRightPath M n) := {π | (π.exit.1 : ℝ) ≤ (t : ℝ)}
  let S₂ : Set (UpRightPath M n) := {π | t + 1 ≤ π.exit.1}
  have hpart (π : UpRightPath M n) :
      S₁.indicator (1 : UpRightPath M n → ℝ) π +
        S₂.indicator (1 : UpRightPath M n → ℝ) π = 1 := by
    by_cases hle : π.exit.1 ≤ t
    · have h1 : π ∈ S₁ := by simpa [S₁] using hle
      have h2 : π ∉ S₂ := by simp [S₂]; omega
      simp [h1, h2]
    · have h1 : π ∉ S₁ := by simpa [S₁] using hle
      have h2 : π ∈ S₂ := by simp [S₂]; omega
      simp [h1, h2]
  have hsum :
      (∫ π, (S₁.indicator (1 : UpRightPath M n → ℝ) π +
        S₂.indicator (1 : UpRightPath M n → ℝ) π) ∂quenchedPathMeasure q M n) = 1 := by
    simp_rw [hpart]
    simp
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_indicator_one MeasurableSet.of_discrete,
    integral_indicator_one MeasurableSet.of_discrete] at hsum
  linarith

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ConditionalUpdate μ ν}

private theorem boundaryQuantileEnvironment_bulk (α β : Measure ℝ) (ω : InputSite → ℝ) (i j : ℕ) :
    boundaryQuantileEnvironment α β ω (.bulk i j) = ω (.bulk i j) := rfl

private theorem measurable_boundaryQuantileEnvironment_any (α β : Measure ℝ) :
    Measurable (boundaryQuantileEnvironment α β) := by
  refine Measurable.of_eval fun s => ?_
  cases s with
  | bottom i => exact (measurable_lowerQuantile α).comp (measurable_pi_apply (InputSite.bottom i))
  | left j => exact (measurable_lowerQuantile β).comp (measurable_pi_apply (InputSite.left j))
  | bulk i j => exact measurable_pi_apply (InputSite.bulk i j)

private theorem tilted_inputDomain_of_Ioo {ω : InputSite → ℝ} (hω : ∀ p, ω p ∈ Ioo (0 : ℝ) 1)
    {a b : ℝ} (ha : Integrable (fun x => Real.exp (a * x)) μ)
    (hb : Integrable (fun y => Real.exp (b * y)) ν) :
    ∀ p, boundaryQuantileEnvironment
      (μ.tilted (fun x => a * x)) (ν.tilted (fun y => b * y)) ω p ∈ inputDomain μ ν p := by
  let := isProbabilityMeasure_tilted ha
  let := isProbabilityMeasure_tilted hb
  intro p
  cases p with
  | bottom i =>
    exact (tilted_absolutelyContinuous μ (fun x => a * x)).support_mono
      (lowerQuantile_mem_support _ (hω (.bottom i)))
  | left j =>
    exact (tilted_absolutelyContinuous ν (fun y => b * y)).support_mono
      (lowerQuantile_mem_support _ (hω (.left j)))
  | bulk i j => exact hω (.bulk i j)

/-- Measurability of any quenched path event probability on the common-uniform environment
(`eq:quenched-path-measure`). -/
theorem measurable_diniPathMeasure_real (hD : D.MonotoneOnGaps) (a b : ℝ) (m n : ℕ)
    (S : Set (UpRightPath m n)) :
    Measurable (fun ω => (D.diniPathMeasure hD a b ω m n).real S) :=
  (measurable_real_quenchedPathMeasure S).comp
    ((D.measurable_transitionField (measurable_diniRoute hD)).comp
      (measurable_boundaryQuantileEnvironment_any _ _))

/-- Integrability of any quenched path event probability on the common-uniform probability space
(`eq:quenched-path-measure`). -/
theorem integrable_diniPathMeasure_real (hD : D.MonotoneOnGaps) (a b : ℝ) (m n : ℕ)
    (S : Set (UpRightPath m n)) :
    Integrable (fun ω => (D.diniPathMeasure hD a b ω m n).real S) uniformInputMeasure := by
  refine Integrable.of_bound (D.measurable_diniPathMeasure_real hD a b m n S).aestronglyMeasurable
    1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

/-- Annealed horizontal exit tail shift identity `𝔼[Q^{(s,-s)}_{m,n}(τ_X ≥ h + 1)] =
𝔼[Q^{(s,-s)}_{m-h,n}(τ_X ≥ 1)]` obtained from `dini_exit_translation` (`eq:Qtranslation`). -/
private theorem integral_diniPathMeasure_exit_shift (hD : D.MonotoneOnGaps) (s : ℝ)
    (hsμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hsν : Integrable (fun y => Real.exp (-s * y)) ν)
    {m h : ℕ} (n : ℕ) (hh : h ≤ m) :
    (∫ ω, (D.diniPathMeasure hD s (-s) ω m n).real {π | h + 1 ≤ π.exit.1}
      ∂uniformInputMeasure) =
    (∫ ω, (D.diniPathMeasure hD s (-s) ω (m - h) n).real {π | 1 ≤ π.exit.1}
      ∂uniformInputMeasure) := by
  let k := m - h
  have htr := (dini_exit_translation (D := D) hD s hsμ hsν h 0 k n (le_rfl : (0 : ℝ) ≤ 0)).1
  have hint_eq := htr.integral_eq
  have hhk : h + k = m := Nat.add_sub_of_le hh
  simp only [add_zero] at hint_eq
  rw [hhk] at hint_eq
  have hl :
      (∫ ω, (D.diniPathMeasure hD s (-s) ω m n).real {π | h + 1 ≤ π.exit.1}
        ∂uniformInputMeasure) =
      1 - ∫ ω, (D.diniPathMeasure hD s (-s) ω m n).real {π | (π.exit.1 : ℝ) ≤ (h : ℝ)}
        ∂uniformInputMeasure := by
    simp_rw [quenchedPathMeasure_exit_fst_compl _ m n h]
    rw [integral_sub (integrable_const 1)
      (D.integrable_diniPathMeasure_real hD s (-s) m n _)]
    simp
  have hr :
      (∫ ω, (D.diniPathMeasure hD s (-s) ω k n).real {π | 1 ≤ π.exit.1}
        ∂uniformInputMeasure) =
      1 - ∫ ω, (D.diniPathMeasure hD s (-s) ω k n).real {π | (π.exit.1 : ℝ) ≤ 0}
        ∂uniformInputMeasure := by
    have hc : ∀ ω, (D.diniPathMeasure hD s (-s) ω k n).real {π | 1 ≤ π.exit.1} =
        1 - (D.diniPathMeasure hD s (-s) ω k n).real {π | (π.exit.1 : ℝ) ≤ 0} := fun ω => by
      simpa using quenchedPathMeasure_exit_fst_compl (D.diniTransitionField hD s (-s) ω) k n 0
    simp_rw [hc]
    rw [integral_sub (integrable_const 1)
      (D.integrable_diniPathMeasure_real hD s (-s) k n _)]
    simp
  rw [hl, hr, hint_eq]

private theorem exit_ge_one_eq_mem_J (k n : ℕ) :
    ({π : UpRightPath k n | 1 ≤ π.exit.1} : Set (UpRightPath k n)) =
      {π | π.exit ∈ ({p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 ≤ k ∧ p.2 = 0} : Set (ℕ × ℕ))} := by
  ext π
  simp only [mem_ofPred_eq]
  constructor
  · intro h1
    rcases π.exit_on_axes with ⟨hle, h2⟩ | ⟨h0, _⟩
    · exact ⟨h1, hle, h2⟩
    · omega
  · exact fun h => h.1

private theorem diniPathMeasure_tilt_step (hD : D.MonotoneOnGaps) (hC : D.ConvexOnGaps)
    {ω : InputSite → ℝ} (hω : ∀ p, ω p ∈ Ioo (0 : ℝ) 1)
    {s ε : ℝ} (k n : ℕ) (hε_nn : 0 ≤ ε)
    (hsμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hsν : Integrable (fun y => Real.exp (-s * y)) ν)
    (hseμ : Integrable (fun x => Real.exp ((s + ε) * x)) μ) :
    (D.diniPathMeasure hD s (-s) ω k n).real {π | 1 ≤ π.exit.1} ≤
      (D.diniPathMeasure hD (s + ε) (-s) ω k n).real {π | 1 ≤ π.exit.1} := by
  have hm_eq : hC.monotoneOnGaps = hD := Subsingleton.elim _ _
  cases hm_eq
  have hp := diniTransitionField_le_of_tilts hC hω
    (by linarith : s ≤ s + ε) (le_rfl : -s ≤ -s) hsμ hsν hseμ hsν
  have hord := (quenched_exit_tail_order hp k n 1).1
  have hcast_set :
      ({π : UpRightPath k n | (1 : ℝ) ≤ (π.exit.1 : ℝ)} : Set (UpRightPath k n)) =
        {π | 1 ≤ π.exit.1} := by
    ext π
    simp only [mem_ofPred_eq]
    exact_mod_cast Iff.rfl
  simpa only [hcast_set] using hord

private theorem diniPathMeasure_barrier_step {r₀ C_APC : ℝ}
    (hAPC' : D.ApproxPolymerConvexWith r₀ C_APC)
    {ω : InputSite → ℝ} (hω : ∀ p, ω p ∈ Ioo (0 : ℝ) 1)
    {s ε : ℝ} (k n : ℕ)
    (hr_mem : ε / 2 ∈ Ioc 0 r₀)
    (hsν : Integrable (fun y => Real.exp (-s * y)) ν)
    (hseμ : Integrable (fun x => Real.exp ((s + ε) * x)) μ)
    (hns2eν : Integrable (fun y => Real.exp ((-s - 2 * ε) * y)) ν)
    (hgood : D.BarrierGapGood
      (boundaryQuantileEnvironment
        (μ.tilted (fun x => (s + ε) * x)) (ν.tilted (fun y => -s * y)) ω)
      (boundaryQuantileEnvironment
        (μ.tilted (fun x => (s + ε) * x)) (ν.tilted (fun y => (-s - 2 * ε) * y)) ω)
      k n (ε / 2)) :
    (D.diniPathMeasure hAPC'.monotoneOnGaps (s + ε) (-s) ω k n).real {π | 1 ≤ π.exit.1} ≤
      Real.exp ((ε / 2) *
        (D.coupledHeight (s + ε) (-s - 2 * ε) ω k n - D.coupledHeight (s + ε) (-s) ω k n) +
        C_APC * ((k : ℝ) + (n : ℝ)) * (ε / 2) ^ 3) := by
  have hbar := variance_barrier_of_good hAPC'
    (tilted_inputDomain_of_Ioo hω hseμ hsν)
    (tilted_inputDomain_of_Ioo hω hseμ hns2eν)
    (fun i j => (boundaryQuantileEnvironment_bulk _ _ ω i j).trans
      (boundaryQuantileEnvironment_bulk _ _ ω i j).symm)
    k n hr_mem
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 ≤ k ∧ p.2 = 0}
    (fun p hp => by
      rw [hp.2.2]
      exact (D.coupledHeight_zero_right (s + ε) (-s) (-s - 2 * ε) ω p.1).le)
    hgood
  have htf :
      D.diniTransitionField hAPC'.monotoneOnGaps (s + ε) (-s) ω =
        D.transitionField (D.diniRoute hAPC'.monotoneOnGaps)
          (boundaryQuantileEnvironment
            (μ.tilted (fun x => (s + ε) * x)) (ν.tilted (fun y => -s * y)) ω) := rfl
  have hlhs :
      (D.diniPathMeasure hAPC'.monotoneOnGaps (s + ε) (-s) ω k n).real {π | 1 ≤ π.exit.1} =
        (quenchedPathMeasure
          (D.transitionField (D.diniRoute hAPC'.monotoneOnGaps)
            (boundaryQuantileEnvironment
              (μ.tilted (fun x => (s + ε) * x)) (ν.tilted (fun y => -s * y)) ω)) k n).real
          {π | π.exit ∈ ({p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 ≤ k ∧ p.2 = 0} : Set (ℕ × ℕ))} :=
    (congrArg (fun S => (D.diniPathMeasure hAPC'.monotoneOnGaps (s + ε) (-s) ω k n).real S)
      (exit_ge_one_eq_mem_J k n)).trans
      (congrArg (fun q => (quenchedPathMeasure q k n).real _) htf)
  exact hlhs.trans_le hbar

/-- Deterministic one-sample comparison on `(k, n)` for valid uniforms `∀ p, ω p ∈ (0, 1)`:
combines `diniTransitionField_le_of_tilts` (`quenched_exit_tail_order`) with
`variance_barrier_of_good` on the good event and `prob ≤ 1` on its complement (`eq:hatQbound`). -/
private theorem diniPathMeasure_le_exp_add_bad_of_inputLevels {r₀ C_APC : ℝ}
    (hAPC' : D.ApproxPolymerConvexWith r₀ C_APC)
    {ω : InputSite → ℝ} (hω : ∀ p, ω p ∈ Ioo (0 : ℝ) 1)
    {s ε : ℝ} (k n : ℕ)
    (hr_mem : ε / 2 ∈ Ioc 0 r₀) (hε_nn : 0 ≤ ε)
    (hsμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hsν : Integrable (fun y => Real.exp (-s * y)) ν)
    (hseμ : Integrable (fun x => Real.exp ((s + ε) * x)) μ)
    (hns2eν : Integrable (fun y => Real.exp ((-s - 2 * ε) * y)) ν)
    (hcut : ω ∈ D.gapGoodEvent s k n (ε / 2) →
      D.BarrierGapGood
        (boundaryQuantileEnvironment
          (μ.tilted (fun x => (s + ε) * x)) (ν.tilted (fun y => -s * y)) ω)
        (boundaryQuantileEnvironment
          (μ.tilted (fun x => (s + ε) * x)) (ν.tilted (fun y => (-s - 2 * ε) * y)) ω)
        k n (ε / 2)) :
    (D.diniPathMeasure hAPC'.monotoneOnGaps s (-s) ω k n).real {π | 1 ≤ π.exit.1} ≤
      Real.exp ((ε / 2) *
        (D.coupledHeight (s + ε) (-s - 2 * ε) ω k n - D.coupledHeight (s + ε) (-s) ω k n) +
        C_APC * ((k : ℝ) + (n : ℝ)) * (ε / 2) ^ 3) +
      (D.gapGoodEvent s k n (ε / 2))ᶜ.indicator (1 : (InputSite → ℝ) → ℝ) ω := by
  by_cases hG : ω ∈ D.gapGoodEvent s k n (ε / 2)
  · have hnotG : ω ∉ (D.gapGoodEvent s k n (ε / 2))ᶜ := fun h => h hG
    rw [indicator_of_notMem hnotG, add_zero]
    exact (diniPathMeasure_tilt_step hAPC'.monotoneOnGaps hAPC'.convexOnGaps hω k n hε_nn
      hsμ hsν hseμ).trans
      (diniPathMeasure_barrier_step hAPC' hω k n hr_mem hsν hseμ hns2eν (hcut hG))
  · have hmem : ω ∈ (D.gapGoodEvent s k n (ε / 2))ᶜ := hG
    rw [indicator_of_mem hmem]
    have hprob :
        (D.diniPathMeasure hAPC'.monotoneOnGaps s (-s) ω k n).real {π | 1 ≤ π.exit.1} ≤ 1 :=
      (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    have hexp : 0 ≤ Real.exp ((ε / 2) *
        (D.coupledHeight (s + ε) (-s - 2 * ε) ω k n - D.coupledHeight (s + ε) (-s) ω k n) +
        C_APC * ((k : ℝ) + (n : ℝ)) * (ε / 2) ^ 3) := (Real.exp_pos _).le
    simp only [Pi.one_apply]
    linarith

/-- Almost-sure pointwise comparison at `(m - h, n)` combining `path_tilt_monotonicity`,
`variance_barrier`, and `ae_all_variance_master_gap_cutoff` (`eq:hatQbound`). -/
private theorem ae_diniPathMeasure_le_exp_add_bad {r₀ C_APC a : ℝ}
    (hAPC' : D.ApproxPolymerConvexWith r₀ C_APC)
    (hJ : Icc (-4 * a) (4 * a) ⊆ stationaryTiltDomain μ ν)
    {s ε : ℝ} {m h : ℕ} (n : ℕ)
    (hhm : h < m) (hs : |s| ≤ a) (hε_pos : 0 < ε) (hε_le : ε ≤ min (a / 2) (2 * r₀)) :
    ∀ᵐ ω ∂uniformInputMeasure,
      (D.diniPathMeasure hAPC'.monotoneOnGaps s (-s) ω (m - h) n).real {π | 1 ≤ π.exit.1} ≤
        Real.exp ((ε / 2) *
          (D.coupledHeight (s + ε) (-s - 2 * ε) ω (m - h) n -
            D.coupledHeight (s + ε) (-s) ω (m - h) n) +
          C_APC * (((m - h : ℕ) : ℝ) + (n : ℝ)) * (ε / 2) ^ 3) +
        (D.gapGoodEvent s (m - h) n (ε / 2))ᶜ.indicator (1 : (InputSite → ℝ) → ℝ) ω := by
  obtain ⟨hμI, hνI⟩ :=
    Icc_subset_interior_integrableExpSet_of_stationaryTiltDomain (by ring) hJ
  have hsI : s ∈ Icc (-a) a := abs_le.mp hs
  have hε_a : ε ≤ a / 2 := hε_le.trans (min_le_left _ _)
  have hε_r₀ : ε ≤ 2 * r₀ := hε_le.trans (min_le_right _ _)
  have hr_mem : ε / 2 ∈ Ioc 0 r₀ := ⟨by positivity, by linarith⟩
  have hsμ : Integrable (fun x => Real.exp (s * x)) μ :=
    interior_subset (s := integrableExpSet id μ)
      (hμI ⟨by linarith [hsI.1], by linarith [hsI.2]⟩)
  have hsν : Integrable (fun y => Real.exp (-s * y)) ν :=
    interior_subset (s := integrableExpSet id ν)
      (hνI ⟨by linarith [hsI.2], by linarith [hsI.1]⟩)
  have hseμ : Integrable (fun x => Real.exp ((s + ε) * x)) μ :=
    interior_subset (s := integrableExpSet id μ)
      (hμI ⟨by linarith [hsI.1], by linarith [hsI.2]⟩)
  have hns2eν : Integrable (fun y => Real.exp ((-s - 2 * ε) * y)) ν :=
    interior_subset (s := integrableExpSet id ν)
      (hνI ⟨by linarith [hsI.2], by linarith [hsI.1]⟩)
  have hdiv : 1 / (ε / 2) = 2 / ε := by ring
  filter_upwards [ae_inputLevels,
    D.ae_all_variance_master_gap_cutoff hAPC'.monotoneOnGaps r₀ hJ] with ω hω hcut
  refine diniPathMeasure_le_exp_add_bad_of_inputLevels hAPC' hω (m - h) n hr_mem hε_pos.le
    hsμ hsν hseμ hns2eν fun hG i hi j hj => ?_
  rw [hdiv]
  have hc := hcut n hhm hs hε_pos hε_le hG i hi j hj
  exact ⟨hc.1, hc.2.1⟩

/-- Cauchy–Schwarz and common-uniform Rains–EJS bound (`eq:expHbound`) for the coupled tilt pair
`(s + ε, -s - 2ε)` and `(s + ε, -s)`. -/
private theorem integrable_and_exp_diff_le_exitCGFLambda
    {a : ℝ} (hJ : Icc (-4 * a) (4 * a) ⊆ stationaryTiltDomain μ ν)
    {s ε : ℝ} (hs : |s| ≤ a) (hε0 : 0 ≤ ε) (hεa : ε ≤ a / 2) (k n : ℕ) :
    let Htilde := fun ω => D.coupledHeight (s + ε) (-s - 2 * ε) ω k n
    let Hhat := fun ω => D.coupledHeight (s + ε) (-s) ω k n
    Integrable (fun ω => Real.exp ((ε / 2) * (Htilde ω - Hhat ω))) uniformInputMeasure ∧
      (∫ ω, Real.exp ((ε / 2) * (Htilde ω - Hhat ω)) ∂uniformInputMeasure) ≤
        Real.exp (exitCGFLambda μ ν k n s ε) := by
  intro Htilde Hhat
  obtain ⟨hμI, hνI⟩ :=
    Icc_subset_interior_integrableExpSet_of_stationaryTiltDomain (by ring) hJ
  have hsI : s ∈ Icc (-a) a := abs_le.mp hs
  have hint_μ (t : ℝ) (ht : t ∈ Icc (-4 * a) (4 * a)) :
      Integrable (fun x => Real.exp (t * x)) μ :=
    interior_subset (s := integrableExpSet id μ) (hμI ht)
  have hint_ν (t : ℝ) (ht : t ∈ Icc (-4 * a) (4 * a)) :
      Integrable (fun y => Real.exp (t * y)) ν :=
    interior_subset (s := integrableExpSet id ν) (hνI ht)
  have hμ_s : Integrable (fun x => Real.exp (s * x)) μ :=
    hint_μ s ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
  have hμ_se : Integrable (fun x => Real.exp ((s + ε) * x)) μ :=
    hint_μ (s + ε) ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
  have hμ_s2e : Integrable (fun x => Real.exp ((-(-s - 2 * ε)) * x)) μ :=
    hint_μ (-(-s - 2 * ε)) ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
  have hμ_ns : Integrable (fun x => Real.exp ((-(-s)) * x)) μ := by
    simpa only [neg_neg] using hμ_s
  have hν_ns : Integrable (fun y => Real.exp ((-s) * y)) ν :=
    hint_ν (-s) ⟨by linarith [hsI.2], by linarith [hsI.1]⟩
  have hν_nse : Integrable (fun y => Real.exp ((-(s + ε)) * y)) ν :=
    hint_ν (-(s + ε)) ⟨by linarith [hsI.2], by linarith [hsI.1]⟩
  have hν_ns2e : Integrable (fun y => Real.exp ((-s - 2 * ε) * y)) ν :=
    hint_ν (-s - 2 * ε) ⟨by linarith [hsI.2], by linarith [hsI.1]⟩
  have hrains₁ := D.rains_ejs_commonUniform k n (s + ε) (-s - 2 * ε)
    hμ_se hν_ns2e hμ_s2e hν_nse
  have hrains₂ := D.rains_ejs_commonUniform k n (s + ε) (-s)
    hμ_se hν_ns hμ_ns hν_nse
  have hcoef₁ : -((s + ε) + (-s - 2 * ε)) = ε := by ring
  have hcoef₂ : -((s + ε) + (-s)) = -ε := by ring
  rw [hcoef₁] at hrains₁
  rw [hcoef₂] at hrains₂
  change (∫ ω, Real.exp (ε * Htilde ω) ∂uniformInputMeasure) = _ at hrains₁
  change (∫ ω, Real.exp (-ε * Hhat ω) ∂uniformInputMeasure) = _ at hrains₂
  let f : (InputSite → ℝ) → ℝ := fun ω => Real.exp ((ε / 2) * Htilde ω)
  let g : (InputSite → ℝ) → ℝ := fun ω => Real.exp (-(ε / 2) * Hhat ω)
  have hf_sq : (fun ω => (f ω) ^ 2) = fun ω => Real.exp (ε * Htilde ω) := by
    funext ω
    dsimp [f]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hg_sq : (fun ω => (g ω) ^ 2) = fun ω => Real.exp (-ε * Hhat ω) := by
    funext ω
    dsimp [g]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hf2_int : Integrable (fun ω => (f ω) ^ 2) uniformInputMeasure := by
    rw [hf_sq]
    by_contra hn
    rw [integral_undef hn] at hrains₁
    exact (Real.exp_ne_zero _) hrains₁.symm
  have hg2_int : Integrable (fun ω => (g ω) ^ 2) uniformInputMeasure := by
    rw [hg_sq]
    by_contra hn
    rw [integral_undef hn] at hrains₂
    exact (Real.exp_ne_zero _) hrains₂.symm
  have hf_meas : Measurable f :=
    Real.measurable_exp.comp (measurable_const.mul (D.measurable_coupledHeight _ _ k n))
  have hg_meas : Measurable g :=
    Real.measurable_exp.comp (measurable_const.mul (D.measurable_coupledHeight _ _ k n))
  have hA_pos : 0 < ∫ ω, (f ω) ^ 2 ∂uniformInputMeasure := by
    rw [hf_sq, hrains₁]
    exact Real.exp_pos _
  have hB_pos : 0 < ∫ ω, (g ω) ^ 2 ∂uniformInputMeasure := by
    rw [hg_sq, hrains₂]
    exact Real.exp_pos _
  obtain ⟨hint_fg, hcs⟩ := integrable_and_integral_mul_le_sqrt hf_meas hg_meas
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    hf2_int hg2_int hA_pos hB_pos
  have hfg : (fun ω => f ω * g ω) = fun ω => Real.exp ((ε / 2) * (Htilde ω - Hhat ω)) := by
    funext ω
    dsimp [f, g]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfg] at hint_fg hcs
  refine ⟨hint_fg, hcs.trans_eq ?_⟩
  rw [hf_sq, hg_sq, hrains₁, hrains₂, ← Real.exp_add]
  have hexp_eq :
      (k : ℝ) * (cgf id μ (-(-s - 2 * ε)) - cgf id μ (s + ε)) +
        (n : ℝ) * (cgf id ν (-(s + ε)) - cgf id ν (-s - 2 * ε)) +
      ((k : ℝ) * (cgf id μ (- -s) - cgf id μ (s + ε)) +
        (n : ℝ) * (cgf id ν (-(s + ε)) - cgf id ν (-s))) =
      2 * exitCGFLambda μ ν k n s ε := by
    rw [exitCGFLambda_eq]
    rw [show -(-s - 2 * ε) = s + 2 * ε by ring, show -(s + ε) = -s - ε by ring,
      show - -s = s by ring]
    ring
  rw [hexp_eq, show (2 : ℝ) * exitCGFLambda μ ν k n s ε =
    exitCGFLambda μ ν k n s ε + exitCGFLambda μ ν k n s ε by ring,
    Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]

/-- Imbalance form of Proposition `prop:variance-master` (`eq:variance-master`), writing the
quadratic term directly as `(1 / 2) * Δ_s(m - h, n) * ε ^ 2` without dividing by `K_μ''(s)`. -/
theorem variance_master_imbalance
    (hAPC : D.ApproxPolymerConvexOnGaps)
    {a C₀ : ℝ} (ha : 0 < a) (hC₀ : 0 < C₀)
    (hJ : Icc (-4 * a) (4 * a) ⊆ stationaryTiltDomain μ ν) :
    ∃ ε₀ > 0, ∃ c > 0, ∃ C > 0,
      ∀ {N : ℝ}, 1 ≤ N →
      ∀ {m n h : ℕ}, h < m → max (m : ℝ) (n : ℝ) ≤ C₀ * N →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ {s : ℝ}, |s| ≤ a →
        (∫ ω, (D.diniPathMeasure hAPC.monotoneOnGaps s (-s) ω m n).real
          {π | h + 1 ≤ π.exit.1} ∂uniformInputMeasure) ≤
          Real.exp ((1 / 2) * cgfImbalance μ ν s (m - h) n * ε ^ 2 + C * N * ε ^ 3) +
            C * N ^ 2 * Real.exp (-c * (Real.log (2 / ε)) ^ 2) := by
  have hAPC_copy := hAPC
  obtain ⟨r₀, C_APC, hAPC'⟩ := hAPC_copy
  have hM_eq : hAPC.monotoneOnGaps = hAPC'.monotoneOnGaps := Subsingleton.elim _ _
  let ε₀ : ℝ := min (a / 2) (2 * r₀)
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (mul_pos (by norm_num) hAPC'.r0_pos)
  have hJ2 : Icc (-2 * a) (2 * a) ⊆ stationaryTiltDomain μ ν := fun t ht =>
    hJ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨C_bad, hC_bad_pos, hbad⟩ := D.variance_master_badEvent_bound ha hC₀ r₀ hJ
  obtain ⟨C_lam, _, hlam⟩ :=
    exists_exitCGFLambda_upper_bound (μ := μ) (ν := ν) (a := a) hC₀ hJ2
  let C : ℝ := max (C_lam + C_APC * C₀ / 4) C_bad
  have hC_pos : 0 < C := hC_bad_pos.trans_le (le_max_right _ _)
  obtain ⟨hμI, hνI⟩ :=
    Icc_subset_interior_integrableExpSet_of_stationaryTiltDomain (by ring) hJ
  refine ⟨ε₀, hε₀_pos, a, ha, C, hC_pos, ?_⟩
  intro N _hN m n h hhm hmax ε hε_pos hε_le s hs
  have hsI : s ∈ Icc (-a) a := abs_le.mp hs
  have hsμ : Integrable (fun x => Real.exp (s * x)) μ :=
    interior_subset (s := integrableExpSet id μ)
      (hμI ⟨by linarith [hsI.1], by linarith [hsI.2]⟩)
  have hsν : Integrable (fun y => Real.exp (-s * y)) ν :=
    interior_subset (s := integrableExpSet id ν)
      (hνI ⟨by linarith [hsI.2], by linarith [hsI.1]⟩)
  have hQ_m :
      (fun ω => (D.diniPathMeasure hAPC.monotoneOnGaps s (-s) ω m n).real
        {π | h + 1 ≤ π.exit.1}) =
      (fun ω => (D.diniPathMeasure hAPC'.monotoneOnGaps s (-s) ω m n).real
        {π | h + 1 ≤ π.exit.1}) := by
    funext ω
    exact congrArg (fun hD => (D.diniPathMeasure hD s (-s) ω m n).real _) hM_eq
  rw [hQ_m, D.integral_diniPathMeasure_exit_shift hAPC'.monotoneOnGaps s hsμ hsν n hhm.le]
  let k : ℕ := m - h
  have hε_a : ε ≤ a / 2 := hε_le.trans (min_le_left _ _)
  have hae_pt := ae_diniPathMeasure_le_exp_add_bad hAPC' hJ n hhm hs hε_pos hε_le
  obtain ⟨hint_exp, hexp_le⟩ :=
    D.integrable_and_exp_diff_le_exitCGFLambda hJ hs hε_pos.le hε_a k n
  let Hdiff : (InputSite → ℝ) → ℝ := fun ω =>
    D.coupledHeight (s + ε) (-s - 2 * ε) ω k n - D.coupledHeight (s + ε) (-s) ω k n
  have hfactor_eq :
      (fun ω => Real.exp ((ε / 2) * Hdiff ω + C_APC * ((k : ℝ) + (n : ℝ)) * (ε / 2) ^ 3)) =
      fun ω => Real.exp (C_APC * ((k : ℝ) + (n : ℝ)) * (ε / 2) ^ 3) *
        Real.exp ((ε / 2) * Hdiff ω) := by
    funext ω
    rw [← Real.exp_add]
    congr 1
    ring
  have hint_term1 :
      Integrable (fun ω => Real.exp ((ε / 2) * Hdiff ω +
        C_APC * ((k : ℝ) + (n : ℝ)) * (ε / 2) ^ 3)) uniformInputMeasure := by
    rw [hfactor_eq]
    exact hint_exp.const_mul _
  have hint_term2 :
      Integrable ((D.gapGoodEvent s k n (ε / 2))ᶜ.indicator (1 : (InputSite → ℝ) → ℝ))
        uniformInputMeasure :=
    (integrable_const (1 : ℝ)).indicator (D.measurableSet_gapGoodEvent s k n (ε / 2)).compl
  have hint_le := integral_mono_ae
    (D.integrable_diniPathMeasure_real hAPC'.monotoneOnGaps s (-s) k n {π | 1 ≤ π.exit.1})
    (hint_term1.add hint_term2) hae_pt
  dsimp only [Pi.add_apply] at hint_le
  rw [integral_add hint_term1 hint_term2,
    integral_indicator_one (D.measurableSet_gapGoodEvent s k n (ε / 2)).compl,
    hfactor_eq, integral_const_mul] at hint_le
  have hmN : (m : ℝ) ≤ C₀ * N := (le_max_left (m : ℝ) (n : ℝ)).trans hmax
  have hnN : (n : ℝ) ≤ C₀ * N := (le_max_right (m : ℝ) (n : ℝ)).trans hmax
  have hkN : (k : ℝ) ≤ C₀ * N := (Nat.cast_le.mpr (Nat.sub_le m h)).trans hmN
  have hlam_bd := hlam hs hε_pos.le hε_a hkN hnN
  have hapc_cubic :
      C_APC * ((k : ℝ) + (n : ℝ)) * (ε / 2) ^ 3 ≤ (C_APC * C₀ / 4) * N * ε ^ 3 := by
    have hkn : (k : ℝ) + (n : ℝ) ≤ 2 * C₀ * N := by linarith
    calc
      C_APC * ((k : ℝ) + (n : ℝ)) * (ε / 2) ^ 3
        = C_APC * ((k : ℝ) + (n : ℝ)) * (ε ^ 3 / 8) := by ring
      _ ≤ C_APC * (2 * C₀ * N) * (ε ^ 3 / 8) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hkn hAPC'.nonneg) (by positivity)
      _ = (C_APC * C₀ / 4) * N * ε ^ 3 := by ring
  have hN_pos : 0 < N := by linarith
  have hterm1_bd :
      Real.exp (C_APC * ((k : ℝ) + (n : ℝ)) * (ε / 2) ^ 3) *
        (∫ ω, Real.exp ((ε / 2) * Hdiff ω) ∂uniformInputMeasure) ≤
      Real.exp ((1 / 2) * cgfImbalance μ ν s k n * ε ^ 2 + C * N * ε ^ 3) := by
    calc
      Real.exp (C_APC * ((k : ℝ) + (n : ℝ)) * (ε / 2) ^ 3) *
          (∫ ω, Real.exp ((ε / 2) * Hdiff ω) ∂uniformInputMeasure)
        ≤ Real.exp (C_APC * ((k : ℝ) + (n : ℝ)) * (ε / 2) ^ 3) *
            Real.exp (exitCGFLambda μ ν k n s ε) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
      _ = Real.exp (C_APC * ((k : ℝ) + (n : ℝ)) * (ε / 2) ^ 3 + exitCGFLambda μ ν k n s ε) := by
          rw [← Real.exp_add]
      _ ≤ Real.exp ((1 / 2) * cgfImbalance μ ν s k n * ε ^ 2 + C * N * ε ^ 3) := by
          apply Real.exp_le_exp.mpr
          have hNε : (C_lam + C_APC * C₀ / 4) * (N * ε ^ 3) ≤ C * (N * ε ^ 3) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          linarith
  have hbad_bd :
      uniformInputMeasure.real (D.gapGoodEvent s k n (ε / 2))ᶜ ≤
        C * N ^ 2 * Real.exp (-a * (Real.log (2 / ε)) ^ 2) := by
    calc
      uniformInputMeasure.real (D.gapGoodEvent s k n (ε / 2))ᶜ
        ≤ C_bad * N ^ 2 * Real.exp (-a * (Real.log (2 / ε)) ^ 2) :=
          hbad hhm hs hε_pos hε_le hmax
      _ ≤ C * N ^ 2 * Real.exp (-a * (Real.log (2 / ε)) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
            (Real.exp_pos _).le
  exact hint_le.trans (add_le_add hterm1_bd hbad_bd)

/-- Localized exit-point tail estimate (`prop:variance-master`, `eq:variance-master`) on the
common-uniform coupled height field: with `v_x = K_μ''(s)` and `d_s = Δ_s(m, n) / v_x`, one triple
of constants `ε₀, c, C > 0` chosen before endpoints and tilt bounds
`𝔼[Q^{(s,-s)}_{m,n}(τ_X ≥ h + 1)]`. -/
theorem variance_master
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hAPC : D.ApproxPolymerConvexOnGaps)
    {a C₀ : ℝ} (ha : 0 < a) (hC₀ : 0 < C₀)
    (hJ : Icc (-4 * a) (4 * a) ⊆ stationaryTiltDomain μ ν) :
    ∃ ε₀ > 0, ∃ c > 0, ∃ C > 0,
      ∀ {N : ℝ}, 1 ≤ N →
      ∀ {m n h : ℕ}, h < m → max (m : ℝ) (n : ℝ) ≤ C₀ * N →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ {s : ℝ}, |s| ≤ a →
        let vx := iteratedDeriv 2 (cgf id μ) s
        let ds := cgfImbalance μ ν s m n / vx
        (∫ ω, (D.diniPathMeasure hAPC.monotoneOnGaps s (-s) ω m n).real
          {π | h + 1 ≤ π.exit.1} ∂uniformInputMeasure) ≤
          Real.exp (-(1 / 2) * vx * ((h : ℝ) - ds) * ε ^ 2 + C * N * ε ^ 3) +
            C * N ^ 2 * Real.exp (-c * (Real.log (2 / ε)) ^ 2) := by
  obtain ⟨hμI, _⟩ :=
    Icc_subset_interior_integrableExpSet_of_stationaryTiltDomain (by ring) hJ
  obtain ⟨ε₀, hε₀, c, hc, C, hC, hmaster⟩ := D.variance_master_imbalance hAPC ha hC₀ hJ
  refine ⟨ε₀, hε₀, c, hc, C, hC, ?_⟩
  intro N hN m n h hhm hmax ε hε0 hεle s hs
  dsimp only
  have hsI : s ∈ Icc (-a) a := abs_le.mp hs
  have hs_int : s ∈ interior (integrableExpSet id μ) :=
    hμI ⟨by linarith [hsI.1], by linarith [hsI.2]⟩
  have hvx_pos : 0 < iteratedDeriv 2 (cgf id μ) s :=
    iteratedDeriv_two_cgf_pos_of_nonDirac hnμ hs_int
  have hshift :
      (1 / 2) * cgfImbalance μ ν s (m - h) n * ε ^ 2 =
        -(1 / 2) * iteratedDeriv 2 (cgf id μ) s *
          ((h : ℝ) - cgfImbalance μ ν s m n / iteratedDeriv 2 (cgf id μ) s) * ε ^ 2 := by
    rw [cgfImbalance_sub_left μ ν s n hhm.le]
    field_simp [hvx_pos.ne']
    ring
  simpa only [hshift] using hmaster hN hhm hmax hε0 hεle hs

end ConditionalUpdate

end LatticeGrowth
