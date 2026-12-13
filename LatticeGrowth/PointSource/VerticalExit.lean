module

public import LatticeGrowth.KPZ.ExactExit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact-uniform `PC` vertical exit fourth-moment bound

This module proves the vertical companion to `exact_exit_fourth_moment_le_of_Icc`
(`KPZ/ExactExit.lean`) directly on the original update `D` via a mirrored tilt comparison:
1. Monotonicity (`diniTransitionField_le_of_tilts` + `quenched_exit_tail_order`) gives
   `Q^{(s,-s)}_{m,l}(τ_Y ≥ 1) ≤ Q^{(s,-s+ε)}_{m,l}(τ_Y ≥ 1)` for `ε ≥ 0`.
2. Vertical exact polymer convexity (`exponential_boundary_comparison_vertical`) comparing
   `(s, -s+ε)` against `(s-2ε, -s+ε)` (which share the identical left boundary `-s+ε`) gives
   `Q^{(s,-s+ε)}_{m,l}(τ_Y ≥ 1) ≤ exp((ε/2) (H^{(s-2ε,-s+ε)}_{m,l} - H^{(s,-s+ε)}_{m,l}))`.
3. Cauchy–Schwarz and `rains_ejs_commonUniform` yield the exact mirrored one-point bound
   `𝔼[Q^{(s,-s)}_{m,l}(τ_Y ≥ 1)] ≤ exp(exitCGFLambda ν μ l m (-s) ε)`.
4. Vertical exit translation (`dini_exit_translation`), reflection of the compact interval
   `[s_lo, s_hi]` to `[-s_hi, -s_lo] ⊆ stationaryTiltDomain ν μ`, and the scalar cubic-tail
   summation give the compact-uniform vertical exit MGF and fourth moment
   `𝔼[𝔼_{Q^{(s,-s)}_{m,n}}[τ_Y^4]] ≤ C (m + n)^{8/3}` (`bf:lem:stationary-input`), without
   requiring `0 ∈ 𝒥` or introducing a swapped update.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (D : ConditionalUpdate μ ν)

private theorem exit_snd_le {m n : ℕ} (p : UpRightPath m n) : p.exit.2 ≤ n := by
  rcases p.exit_on_axes with ⟨_, h0⟩ | ⟨_, hle⟩
  · omega
  · exact hle

private theorem quenchedPathMeasure_exit_snd_compl (q : TransitionField) (m N t : ℕ) :
    (quenchedPathMeasure q m N).real {p | t + 1 ≤ p.exit.2} =
      1 - (quenchedPathMeasure q m N).real {p | (p.exit.2 : ℝ) ≤ (t : ℝ)} := by
  have hcompl :
      ({p : UpRightPath m N | (p.exit.2 : ℝ) ≤ (t : ℝ)})ᶜ =
        {p : UpRightPath m N | t + 1 ≤ p.exit.2} := by
    ext p
    change ¬ ((p.exit.2 : ℝ) ≤ (t : ℝ)) ↔ t + 1 ≤ p.exit.2
    rw [Nat.cast_le]
    omega
  have hsum := probReal_compl_add (quenchedPathMeasure q m N)
    (MeasurableSet.of_discrete (s := {p : UpRightPath m N | (p.exit.2 : ℝ) ≤ (t : ℝ)}))
  rw [hcompl] at hsum
  linarith

private theorem integral_diniPathMeasure_exit_snd_shift (hD : D.MonotoneOnGaps) (s : ℝ)
    (hsμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hsν : Integrable (fun y => Real.exp (-s * y)) ν)
    (m : ℕ) {n h : ℕ} (hh : h ≤ n) :
    (∫ ω, (D.diniPathMeasure hD s (-s) ω m n).real {p | h + 1 ≤ p.exit.2}
      ∂uniformInputMeasure) =
    (∫ ω, (D.diniPathMeasure hD s (-s) ω m (n - h)).real {p | 1 ≤ p.exit.2}
      ∂uniformInputMeasure) := by
  let l := n - h
  have htr := (dini_exit_translation (D := D) hD s hsμ hsν 0 h m l (le_rfl : (0 : ℝ) ≤ 0)).2
  have hint_eq := htr.integral_eq
  have hhl : h + l = n := Nat.add_sub_of_le hh
  simp only [add_zero] at hint_eq
  rw [hhl] at hint_eq
  have hl :
      (∫ ω, (D.diniPathMeasure hD s (-s) ω m n).real {p | h + 1 ≤ p.exit.2}
        ∂uniformInputMeasure) =
      1 - ∫ ω, (D.diniPathMeasure hD s (-s) ω m n).real {p | (p.exit.2 : ℝ) ≤ (h : ℝ)}
        ∂uniformInputMeasure := by
    simp_rw [quenchedPathMeasure_exit_snd_compl _ m n h]
    rw [integral_sub (integrable_const 1)
      (D.integrable_diniPathMeasure_real hD s (-s) m n _)]
    simp
  have hr :
      (∫ ω, (D.diniPathMeasure hD s (-s) ω m l).real {p | 1 ≤ p.exit.2}
        ∂uniformInputMeasure) =
      1 - ∫ ω, (D.diniPathMeasure hD s (-s) ω m l).real {p | (p.exit.2 : ℝ) ≤ 0}
        ∂uniformInputMeasure := by
    have hc : ∀ ω, (D.diniPathMeasure hD s (-s) ω m l).real {p | 1 ≤ p.exit.2} =
        1 - (D.diniPathMeasure hD s (-s) ω m l).real {p | (p.exit.2 : ℝ) ≤ 0} := fun ω => by
      simpa using quenchedPathMeasure_exit_snd_compl (D.diniTransitionField hD s (-s) ω) m l 0
    simp_rw [hc]
    rw [integral_sub (integrable_const 1)
      (D.integrable_diniPathMeasure_real hD s (-s) m l _)]
    simp
  rw [hl, hr, hint_eq]

private theorem tilted_inputDomain_of_Ioo_vert {ω : InputSite → ℝ}
    (hω : ∀ p, ω p ∈ Ioo (0 : ℝ) 1) {a b : ℝ}
    (ha : Integrable (fun x => Real.exp (a * x)) μ)
    (hb : Integrable (fun y => Real.exp (b * y)) ν) :
    ∀ p, boundaryQuantileEnvironment
      (μ.tilted (fun x => a * x)) (ν.tilted (fun y => b * y)) ω p ∈ inputDomain μ ν p := by
  let _ := isProbabilityMeasure_tilted ha
  let _ := isProbabilityMeasure_tilted hb
  intro p
  cases p with
  | bottom i =>
    exact (tilted_absolutelyContinuous μ (fun x => a * x)).support_mono
      (lowerQuantile_mem_support _ (hω (.bottom i)))
  | left j =>
    exact (tilted_absolutelyContinuous ν (fun y => b * y)).support_mono
      (lowerQuantile_mem_support _ (hω (.left j)))
  | bulk i j => exact hω (.bulk i j)

private theorem diniPathMeasure_tilt_step_vert {γ : ℝ} (hPC : D.PolymerConvexWith γ)
    {ω : InputSite → ℝ} (hω : ∀ p, ω p ∈ Ioo (0 : ℝ) 1)
    {s ε : ℝ} (m l : ℕ) (hε_nn : 0 ≤ ε)
    (hsμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hsν : Integrable (fun y => Real.exp (-s * y)) ν)
    (hnseν : Integrable (fun y => Real.exp ((-s + ε) * y)) ν) :
    (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m l).real {p | 1 ≤ p.exit.2} ≤
      (D.diniPathMeasure hPC.monotoneOnGaps s (-s + ε) ω m l).real {p | 1 ≤ p.exit.2} := by
  have hC : D.ConvexOnGaps := hPC.polymerConvexOnGaps.convexOnGaps
  have hm_eq : hC.monotoneOnGaps = hPC.monotoneOnGaps := Subsingleton.elim _ _
  cases hm_eq
  have hp := diniTransitionField_le_of_tilts (D := D) hC hω
    (le_rfl : s ≤ s) (by linarith : -s ≤ -s + ε) hsμ hnseν hsμ hsν
  have hord := (quenched_exit_tail_order hp m l 1).2
  have hcast_set :
      ({p : UpRightPath m l | (1 : ℝ) ≤ (p.exit.2 : ℝ)} : Set (UpRightPath m l)) =
        {p | 1 ≤ p.exit.2} := by
    ext p
    simp only [mem_ofPred_eq]
    exact_mod_cast Iff.rfl
  simpa only [hcast_set] using hord

private theorem boundaryQuantileEnv_bulk_vert (α β : Measure ℝ) (ω : InputSite → ℝ) (i j : ℕ) :
    boundaryQuantileEnvironment α β ω (.bulk i j) = ω (.bulk i j) := rfl

private theorem diniPathMeasure_exact_barrier_step_vert {γ : ℝ} (hPC : D.PolymerConvexWith γ)
    {ω : InputSite → ℝ} (hω : ∀ p, ω p ∈ Ioo (0 : ℝ) 1)
    {s ε : ℝ} (m l : ℕ)
    (hr_mem : ε / 2 ∈ Ioc 0 γ)
    (hsμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hnseν : Integrable (fun y => Real.exp ((-s + ε) * y)) ν)
    (hs2eμ : Integrable (fun x => Real.exp ((s - 2 * ε) * x)) μ) :
    (D.diniPathMeasure hPC.monotoneOnGaps s (-s + ε) ω m l).real {p | 1 ≤ p.exit.2} ≤
      Real.exp ((ε / 2) *
        (D.coupledHeight (s - 2 * ε) (-s + ε) ω m l - D.coupledHeight s (-s + ε) ω m l)) := by
  have hbar := D.exponential_boundary_comparison_vertical hPC
    (tilted_inputDomain_of_Ioo_vert hω hsμ hnseν)
    (tilted_inputDomain_of_Ioo_vert hω hs2eμ hnseν)
    (fun i j => (boundaryQuantileEnv_bulk_vert _ _ ω i j).trans
      (boundaryQuantileEnv_bulk_vert _ _ ω i j).symm) m l hr_mem
    (fun j _ _ => by
      have hz := (D.coupledHeight_zero_left s (s - 2 * ε) (-s + ε) ω j).le
      have h1 : D.coupledHeight s (-s + ε) ω 0 j =
        D.inputHeight (boundaryQuantileEnvironment
          (μ.tilted (fun x => s * x)) (ν.tilted (fun y => (-s + ε) * y)) ω) 0 j := rfl
      have h2 : D.coupledHeight (s - 2 * ε) (-s + ε) ω 0 j =
        D.inputHeight (boundaryQuantileEnvironment
          (μ.tilted (fun x => (s - 2 * ε) * x)) (ν.tilted (fun y => (-s + ε) * y)) ω) 0 j := rfl
      rwa [h1, h2] at hz)
  have htf :
      D.diniTransitionField hPC.monotoneOnGaps s (-s + ε) ω =
        D.transitionField (D.diniRoute hPC.monotoneOnGaps)
          (boundaryQuantileEnvironment
            (μ.tilted (fun x => s * x)) (ν.tilted (fun y => (-s + ε) * y)) ω) := rfl
  have hlhs :
      (D.diniPathMeasure hPC.monotoneOnGaps s (-s + ε) ω m l).real {p | 1 ≤ p.exit.2} =
        (quenchedPathMeasure
          (D.transitionField (D.diniRoute hPC.monotoneOnGaps)
            (boundaryQuantileEnvironment
              (μ.tilted (fun x => s * x)) (ν.tilted (fun y => (-s + ε) * y)) ω)) m l).real
          {p | 1 ≤ p.exit.2} :=
    congrArg (fun q => (quenchedPathMeasure q m l).real _) htf
  have hH1 :
      D.inputHeight
        (boundaryQuantileEnvironment
          (μ.tilted (fun x => (s - 2 * ε) * x)) (ν.tilted (fun y => (-s + ε) * y)) ω) m l =
      D.coupledHeight (s - 2 * ε) (-s + ε) ω m l := rfl
  have hH2 :
      D.inputHeight
        (boundaryQuantileEnvironment
          (μ.tilted (fun x => s * x)) (ν.tilted (fun y => (-s + ε) * y)) ω) m l =
      D.coupledHeight s (-s + ε) ω m l := rfl
  rw [hH1, hH2] at hbar
  exact hlhs.trans_le hbar

private theorem integrable_and_integral_mul_le_sqrt_nonneg_vert {Ω : Type*} [MeasurableSpace Ω]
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
  have hpt (ω : Ω) :
      f ω * g ω / (a * b) ≤ (1 / 2 : ℝ) * ((f ω) ^ 2 / A + (g ω) ^ 2 / B) := by
    have ha2 : a ^ 2 = A := Real.sq_sqrt hA.le
    have hb2 : b ^ 2 = B := Real.sq_sqrt hB.le
    have hexpand :
        (f ω / a - g ω / b) ^ 2 =
          (f ω) ^ 2 / A + (g ω) ^ 2 / B - 2 * (f ω * g ω / (a * b)) := by
      rw [← ha2, ← hb2]
      field_simp [ha_pos.ne', hb_pos.ne']
      ring
    linarith [sq_nonneg (f ω / a - g ω / b)]
  have hle := integral_mono (hint.div_const (a * b))
    (((hf2.div_const A).add (hg2.div_const B)).const_mul (1 / 2 : ℝ)) hpt
  rw [integral_div, integral_const_mul] at hle
  have hrhs_eq :
      (∫ ω, ((f ω) ^ 2 / A + (g ω) ^ 2 / B) ∂P) = 2 := by
    rw [integral_add (hf2.div_const A) (hg2.div_const B), integral_div, integral_div]
    change A / A + B / B = 2
    rw [div_self hA.ne', div_self hB.ne']
    norm_num
  change (∫ ω, f ω * g ω ∂P) / (a * b) ≤ (1 / 2 : ℝ) * (∫ ω, ((f ω) ^ 2 / A + (g ω) ^ 2 / B) ∂P) at hle
  rw [hrhs_eq] at hle
  have hmul : ∫ ω, f ω * g ω ∂P ≤ a * b := (div_le_one (mul_pos ha_pos hb_pos)).mp (by linarith)
  simpa only [a, b, A, B, ← Real.sqrt_mul hA.le] using hmul

/-- Exact `PC` one-point annealed vertical exit tail bound on the original update `D`:
for `[u, v] ⊆ stationaryTiltDomain μ ν`, `0 < ε ≤ 2 γ`, `u ≤ s - 2ε`, and `s ≤ v`,
`𝔼[Q^{(s,-s)}_{m,l}(τ_Y ≥ 1)] ≤ exp(exitCGFLambda ν μ l m (-s) ε)`. -/
theorem exact_vertical_exit_one_point_le
    {γ : ℝ} (hPC : D.PolymerConvexWith γ)
    {u v s ε : ℝ} (hJ : Icc u v ⊆ stationaryTiltDomain μ ν)
    (hε_pos : 0 < ε) (hε_γ : ε ≤ 2 * γ)
    (hus : u ≤ s - 2 * ε) (hsv : s ≤ v) (m l : ℕ) :
    (∫ ω, (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m l).real {p | 1 ≤ p.exit.2}
      ∂uniformInputMeasure) ≤
      Real.exp (exitCGFLambda ν μ l m (-s) ε) := by
  have hmem (t : ℝ) (ht : t ∈ Icc u v) :
      Integrable (fun x => Real.exp (t * x)) μ ∧
        Integrable (fun y => Real.exp (-t * y)) ν := by
    obtain ⟨h1, h2⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ ht)
    exact ⟨interior_subset (s := integrableExpSet id μ) h1,
      interior_subset (s := integrableExpSet id ν) h2⟩
  obtain ⟨hμ_s, hν_ns⟩ := hmem s ⟨by linarith, hsv⟩
  obtain ⟨hμ_se_raw, hν_nse_raw⟩ := hmem (s - ε) ⟨by linarith, by linarith⟩
  obtain ⟨hμ_s2e, hν_ns2e_raw⟩ := hmem (s - 2 * ε) ⟨hus, by linarith⟩
  have hν_nse : Integrable (fun y => Real.exp ((-s + ε) * y)) ν := by
    simpa only [show -(s - ε) = -s + ε by ring] using hν_nse_raw
  have hμ_neg_nse : Integrable (fun x => Real.exp ((-(-s + ε)) * x)) μ := by
    simpa only [show -(-s + ε) = s - ε by ring] using hμ_se_raw
  have hν_neg_s2e : Integrable (fun y => Real.exp ((-(s - 2 * ε)) * y)) ν := hν_ns2e_raw
  have hae : ∀ᵐ ω ∂uniformInputMeasure,
      (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m l).real {p | 1 ≤ p.exit.2} ≤
        Real.exp ((ε / 2) *
          (D.coupledHeight (s - 2 * ε) (-s + ε) ω m l - D.coupledHeight s (-s + ε) ω m l)) := by
    filter_upwards [ae_inputLevels] with ω hω
    exact (D.diniPathMeasure_tilt_step_vert hPC hω m l hε_pos.le hμ_s hν_ns hν_nse).trans
      (D.diniPathMeasure_exact_barrier_step_vert hPC hω m l ⟨by positivity, by linarith⟩
        hμ_s hν_nse hμ_s2e)
  have hrains₁ := D.rains_ejs_commonUniform m l (s - 2 * ε) (-s + ε)
    hμ_s2e hν_nse hμ_neg_nse hν_neg_s2e
  have hrains₂ := D.rains_ejs_commonUniform m l s (-s + ε)
    hμ_s hν_nse hμ_neg_nse hν_ns
  rw [show -((s - 2 * ε) + (-s + ε)) = ε by ring] at hrains₁
  rw [show -(s + (-s + ε)) = -ε by ring] at hrains₂
  let f : (InputSite → ℝ) → ℝ :=
    fun ω => Real.exp ((ε / 2) * D.coupledHeight (s - 2 * ε) (-s + ε) ω m l)
  let g : (InputSite → ℝ) → ℝ :=
    fun ω => Real.exp (-(ε / 2) * D.coupledHeight s (-s + ε) ω m l)
  have hf_sq : (fun ω => (f ω) ^ 2) =
      fun ω => Real.exp (ε * D.coupledHeight (s - 2 * ε) (-s + ε) ω m l) := by
    funext ω; dsimp [f]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hg_sq : (fun ω => (g ω) ^ 2) =
      fun ω => Real.exp (-ε * D.coupledHeight s (-s + ε) ω m l) := by
    funext ω; dsimp [g]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hf2_int : Integrable (fun ω => (f ω) ^ 2) uniformInputMeasure := by
    rw [hf_sq]; by_contra hn; rw [integral_undef hn] at hrains₁; exact (Real.exp_ne_zero _) hrains₁.symm
  have hg2_int : Integrable (fun ω => (g ω) ^ 2) uniformInputMeasure := by
    rw [hg_sq]; by_contra hn; rw [integral_undef hn] at hrains₂; exact (Real.exp_ne_zero _) hrains₂.symm
  have hf_meas : Measurable f :=
    Real.measurable_exp.comp (measurable_const.mul (D.measurable_coupledHeight _ _ m l))
  have hg_meas : Measurable g :=
    Real.measurable_exp.comp (measurable_const.mul (D.measurable_coupledHeight _ _ m l))
  have hA_pos : 0 < ∫ ω, (f ω) ^ 2 ∂uniformInputMeasure := by rw [hf_sq, hrains₁]; exact Real.exp_pos _
  have hB_pos : 0 < ∫ ω, (g ω) ^ 2 ∂uniformInputMeasure := by rw [hg_sq, hrains₂]; exact Real.exp_pos _
  obtain ⟨hint_fg, hcs⟩ := integrable_and_integral_mul_le_sqrt_nonneg_vert hf_meas hg_meas
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    hf2_int hg2_int hA_pos hB_pos
  have hfg : (fun ω => f ω * g ω) =
      fun ω => Real.exp ((ε / 2) *
        (D.coupledHeight (s - 2 * ε) (-s + ε) ω m l - D.coupledHeight s (-s + ε) ω m l)) := by
    funext ω; dsimp [f, g]; rw [← Real.exp_add]; congr 1; ring
  rw [hfg] at hint_fg hcs
  have hmono := integral_mono_ae
    (D.integrable_diniPathMeasure_real hPC.monotoneOnGaps s (-s) m l _) hint_fg hae
  refine (hmono.trans hcs).trans_eq ?_
  rw [hf_sq, hg_sq, hrains₁, hrains₂, ← Real.exp_add]
  have hexp_eq :
      (m : ℝ) * (cgf id μ (-(-s + ε)) - cgf id μ (s - 2 * ε)) +
        (l : ℝ) * (cgf id ν (-(s - 2 * ε)) - cgf id ν (-s + ε)) +
      ((m : ℝ) * (cgf id μ (-(-s + ε)) - cgf id μ s) +
        (l : ℝ) * (cgf id ν (-s) - cgf id ν (-s + ε))) =
      2 * exitCGFLambda ν μ l m (-s) ε := by
    rw [exitCGFLambda_eq, show -(-s + ε) = s - ε by ring, show -(s - 2 * ε) = -s + 2 * ε by ring,
      show -(-s) - 2 * ε = s - 2 * ε by ring, show -(-s) - ε = s - ε by ring,
      show -(-s) = s by ring]
    ring
  rw [hexp_eq, show (2 : ℝ) * exitCGFLambda ν μ l m (-s) ε =
    exitCGFLambda ν μ l m (-s) ε + exitCGFLambda ν μ l m (-s) ε by ring,
    Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem stationaryTiltDomain_swap_mem {t : ℝ} :
    t ∈ stationaryTiltDomain ν μ ↔ -t ∈ stationaryTiltDomain μ ν := by
  constructor
  · intro ht
    obtain ⟨h1, h2⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain ht
    rw [stationaryTiltDomain, interior_inter]
    refine ⟨h2, ?_⟩
    rw [mem_interior]
    refine ⟨(fun r : ℝ => -r) ⁻¹' interior (integrableExpSet id ν),
      fun r hr => interior_subset (s := integrableExpSet id ν) hr,
      isOpen_interior.preimage continuous_neg, by simpa using h1⟩
  · intro ht
    obtain ⟨h1, h2⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain ht
    rw [stationaryTiltDomain, interior_inter]
    refine ⟨by simpa using h2, ?_⟩
    rw [mem_interior]
    refine ⟨(fun r : ℝ => -r) ⁻¹' interior (integrableExpSet id μ),
      fun r hr => interior_subset (s := integrableExpSet id μ) hr,
      isOpen_interior.preimage continuous_neg, h1⟩

/-- Uniform cubic annealed vertical exit tail estimate under `PC` on any compact base-tilt interval
`[s_lo, s_hi]` with interior margin `δ > 0` inside `stationaryTiltDomain μ ν`. -/
theorem exact_vertical_exit_cubic_tail_le_of_Icc
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hPC : D.PolymerConvexOnGaps)
    {s_lo s_hi δ C₀ : ℝ} (hslo_hi : s_lo ≤ s_hi) (hδ : 0 < δ) (hC₀ : 0 < C₀)
    (hJ : Icc (s_lo - 2 * δ) (s_hi + 2 * δ) ⊆ stationaryTiltDomain μ ν) :
    ∃ c_tail > 0,
      ∀ {s : ℝ}, s ∈ Icc s_lo s_hi →
      ∀ {N : ℝ}, 1 ≤ N →
      ∀ {m n : ℕ}, max (m : ℝ) (n : ℝ) ≤ C₀ * N →
      ∀ (l : ℕ),
        let vy := iteratedDeriv 2 (cgf id ν) (-s)
        let ds := (-cgfImbalance μ ν s m n) / vy
        let h₀ := Nat.floor (max ds 0) + 1
        (∫ ω, (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n).real
          {p | (h₀ + l) + 1 ≤ p.exit.2} ∂uniformInputMeasure) ≤
          Real.exp (-c_tail * ((l : ℝ) / N ^ (2 / 3 : ℝ)) ^ 3) := by
  have hPC_copy := hPC
  rcases hPC_copy with ⟨γ, hPC'⟩
  have hM_eq : hPC.monotoneOnGaps = hPC'.monotoneOnGaps := Subsingleton.elim _ _
  have hsub_base : Icc s_lo s_hi ⊆ Icc (s_lo - 2 * δ) (s_hi + 2 * δ) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hJ_swap : Icc (-s_hi - 2 * δ) (-s_lo + 2 * δ) ⊆ stationaryTiltDomain ν μ := by
    intro t ht
    rw [stationaryTiltDomain_swap_mem]
    exact hJ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcont_ν2 : ContinuousOn (fun s => iteratedDeriv 2 (cgf id ν) (-s)) (Icc s_lo s_hi) := by
    intro s hs
    have hc := (analyticOnNhd_iteratedDeriv_cgf id ν 2 (-s)
      ((mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ (hsub_base hs))).2)).continuousAt
    exact (hc.comp continuous_neg.continuousAt).continuousWithinAt
  have hcont_μ2 : ContinuousOn (iteratedDeriv 2 (cgf id μ)) (Icc s_lo s_hi) := fun s hs =>
    (analyticOnNhd_iteratedDeriv_cgf id μ 2 s
      ((mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ (hsub_base hs))).1)).continuousAt.continuousWithinAt
  obtain ⟨s_min, hs_min_mem, hs_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨s_lo, le_rfl, hslo_hi⟩ hcont_ν2
  let vmin : ℝ := iteratedDeriv 2 (cgf id ν) (-s_min)
  have hvmin_pos : 0 < vmin := iteratedDeriv_two_cgf_pos_of_nonDirac hnν
    ((mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ (hsub_base hs_min_mem))).2)
  have hvmin_le : ∀ s ∈ Icc s_lo s_hi, vmin ≤ iteratedDeriv 2 (cgf id ν) (-s) :=
    fun s hs => isMinOn_iff.mp hs_min s hs
  obtain ⟨s_max, _, hs_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨s_lo, le_rfl, hslo_hi⟩ hcont_μ2
  let vmax_μ : ℝ := max 1 (iteratedDeriv 2 (cgf id μ) s_max)
  have hvmax_pos : 0 < vmax_μ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hvmax_ge : ∀ s ∈ Icc s_lo s_hi, iteratedDeriv 2 (cgf id μ) s ≤ vmax_μ :=
    fun s hs => (isMaxOn_iff.mp hs_max s hs).trans (le_max_right _ _)
  obtain ⟨C_lam, hC_lam_pos, hlam⟩ := exists_exitCGFLambda_upper_bound_of_subset hC₀ hJ_swap
  let ε₀ : ℝ := min δ (2 * γ)
  have hε₀_pos : 0 < ε₀ := lt_min hδ (mul_pos (by norm_num) hPC'.pos)
  let C₁ : ℝ := C₀ * vmax_μ / vmin
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  let η : ℝ := min (ε₀ / C₁) (vmin / (4 * C_lam))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  let c_tail : ℝ := (vmin / 4) * η ^ 2
  have hc_tail_pos : 0 < c_tail := by dsimp [c_tail]; positivity
  refine ⟨c_tail, hc_tail_pos, ?_⟩
  intro s hs N hN m n hmax l vy ds h₀
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  have hvy_ge : vmin ≤ vy := hvmin_le s hs
  have hvy_pos : 0 < vy := hvmin_pos.trans_le hvy_ge
  have hm_le : (m : ℝ) ≤ C₀ * N := (le_max_left (m : ℝ) (n : ℝ)).trans hmax
  have hn_le : (n : ℝ) ≤ C₀ * N := (le_max_right (m : ℝ) (n : ℝ)).trans hmax
  let h : ℕ := h₀ + l
  by_cases hhn : h < n
  · obtain ⟨hsμ_i, hsν_i⟩ :=
      mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ (hsub_base hs))
    have hsμ : Integrable (fun x => Real.exp (s * x)) μ :=
      interior_subset (s := integrableExpSet id μ) hsμ_i
    have hsν : Integrable (fun y => Real.exp (-s * y)) ν :=
      interior_subset (s := integrableExpSet id ν) hsν_i
    have hQ_eq :
        (fun ω => (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n).real
          {p | h + 1 ≤ p.exit.2}) =
        (fun ω => (D.diniPathMeasure hPC'.monotoneOnGaps s (-s) ω m n).real
          {p | h + 1 ≤ p.exit.2}) := by
      funext ω
      exact congrArg (fun hD => (D.diniPathMeasure hD s (-s) ω m n).real _) hM_eq
    rw [hQ_eq, D.integral_diniPathMeasure_exit_snd_shift hPC'.monotoneOnGaps s hsμ hsν m hhn.le]
    let w : ℝ := (h : ℝ) - ds
    have hh₀_gt : max ds 0 < (h₀ : ℝ) := by
      dsimp [h₀]; push_cast; exact Nat.lt_floor_add_one (max ds 0)
    have hds_le_max : ds ≤ max ds 0 := le_max_left _ _
    have hw_gt_l : (l : ℝ) < w := by
      dsimp [w, h]; push_cast; linarith
    have hw_pos : 0 < w := (Nat.cast_nonneg l).trans_lt hw_gt_l
    have hw_le_C₁N : w ≤ C₁ * N := by
      have hds_eq : ds = (n : ℝ) - (m : ℝ) * (iteratedDeriv 2 (cgf id μ) s / vy) := by
        change (-((m : ℝ) * iteratedDeriv 2 (cgf id μ) s - (n : ℝ) * vy)) / vy = _
        have hnum : -((m : ℝ) * iteratedDeriv 2 (cgf id μ) s - (n : ℝ) * vy) =
            (n : ℝ) * vy - (m : ℝ) * iteratedDeriv 2 (cgf id μ) s := by ring
        rw [hnum, sub_div, mul_div_cancel_right₀ _ hvy_pos.ne', mul_div_assoc]
      have hhn_cast : (h : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hhn
      have hvx_nn : 0 ≤ iteratedDeriv 2 (cgf id μ) s := by
        rw [← variance_tilted_mul hsμ_i]
        exact variance_nonneg _ _
      have hquot_le : iteratedDeriv 2 (cgf id μ) s / vy ≤ vmax_μ / vmin := by
        calc
          iteratedDeriv 2 (cgf id μ) s / vy
            ≤ vmax_μ / vy := div_le_div_of_nonneg_right (hvmax_ge s hs) hvy_pos.le
          _ ≤ vmax_μ / vmin := div_le_div_of_nonneg_left hvmax_pos.le hvmin_pos hvy_ge
      calc
        w = (h : ℝ) - (n : ℝ) + (m : ℝ) * (iteratedDeriv 2 (cgf id μ) s / vy) := by
            dsimp [w]; rw [hds_eq]; ring
        _ ≤ (m : ℝ) * (iteratedDeriv 2 (cgf id μ) s / vy) := by linarith
        _ ≤ (C₀ * N) * (vmax_μ / vmin) :=
            mul_le_mul hm_le hquot_le (div_nonneg hvx_nn hvy_pos.le) (by positivity)
        _ = C₁ * N := by dsimp [C₁]; ring
    let ε : ℝ := η * w / N
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hε_le_ε₀ : ε ≤ ε₀ := by
      have hη_le : η ≤ ε₀ / C₁ := min_le_left _ _
      calc
        ε ≤ (ε₀ / C₁) * (C₁ * N) / N := by
            dsimp [ε]
            apply div_le_div_of_nonneg_right _ hN_pos.le
            exact mul_le_mul hη_le hw_le_C₁N hw_pos.le (by positivity)
        _ = ε₀ := by field_simp [hC₁_pos.ne', hN_pos.ne']
    have hε_δ : ε ≤ δ := hε_le_ε₀.trans (min_le_left _ _)
    have hε_γ : ε ≤ 2 * γ := hε_le_ε₀.trans (min_le_right _ _)
    have hus : s_lo - 2 * δ ≤ s - 2 * ε := by linarith [hs.1]
    have hsv : s ≤ s_hi + 2 * δ := by linarith [hs.2]
    have hone := D.exact_vertical_exit_one_point_le hPC' hJ hε_pos hε_γ hus hsv m (n - h)
    have hln_le : ((n - h : ℕ) : ℝ) ≤ C₀ * N :=
      (Nat.cast_le.mpr (Nat.sub_le n h)).trans hn_le
    have hcub := hlam (N := N) (s := -s) (ε := ε) (k := n - h) (n := m)
      hε_pos.le (by linarith [hs.2]) (by linarith [hs.1]) hln_le hm_le
    refine (hone.trans (Real.exp_le_exp.mpr hcub)).trans (Real.exp_le_exp.mpr ?_)
    have hΔ_swap : cgfImbalance ν μ (-s) (n - h) m = -vy * w := by
      unfold cgfImbalance
      rw [neg_neg, Nat.cast_sub hhn.le]
      have hvy_ds : vy * ds = -cgfImbalance μ ν s m n := mul_div_cancel₀ _ hvy_pos.ne'
      unfold cgfImbalance at hvy_ds
      dsimp [w, vy] at hvy_ds ⊢
      linarith
    have hwε2_nn : 0 ≤ w * ε ^ 2 := mul_nonneg hw_pos.le (sq_nonneg ε)
    have hquad_le : (1 / 2) * cgfImbalance ν μ (-s) (n - h) m * ε ^ 2 ≤ -(vmin / 2) * w * ε ^ 2 := by
      rw [hΔ_swap]
      have : vmin * (w * ε ^ 2) ≤ vy * (w * ε ^ 2) :=
        mul_le_mul_of_nonneg_right hvy_ge hwε2_nn
      linarith
    have hcub_le : C_lam * N * ε ^ 3 ≤ (vmin / 4) * w * ε ^ 2 := by
      have hNε : C_lam * N * ε ^ 3 = (C_lam * η) * (w * ε ^ 2) := by
        dsimp [ε]; field_simp [hN_pos.ne']
      rw [hNε]
      have hη_le : η ≤ vmin / (4 * C_lam) := min_le_right _ _
      have hCη : C_lam * η ≤ vmin / 4 := by
        have := mul_le_mul_of_nonneg_left hη_le hC_lam_pos.le
        have hc : C_lam * (vmin / (4 * C_lam)) = vmin / 4 := by
          field_simp [hC_lam_pos.ne']
        linarith
      linarith [mul_le_mul_of_nonneg_right hCη hwε2_nn]
    have hN_pow : (N ^ (2 / 3 : ℝ)) ^ 3 = N ^ 2 := by
      calc
        (N ^ (2 / 3 : ℝ)) ^ 3 = N ^ (2 / 3 : ℝ) * (N ^ (2 / 3 : ℝ) * N ^ (2 / 3 : ℝ)) := by ring
        _ = N ^ (2 : ℝ) := by rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
        _ = N ^ 2 := Real.rpow_natCast N 2
    have hw_alg : -(vmin / 4) * w * ε ^ 2 = -c_tail * (w ^ 3 / N ^ 2) := by
      dsimp [ε, c_tail]; field_simp [hN_pos.ne']
    have hl_alg : -c_tail * ((l : ℝ) / N ^ (2 / 3 : ℝ)) ^ 3 = -c_tail * ((l : ℝ) ^ 3 / N ^ 2) := by
      rw [div_pow, hN_pow]
    have hl3_le : (l : ℝ) ^ 3 / N ^ 2 ≤ w ^ 3 / N ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg N)
      exact pow_le_pow_left₀ (Nat.cast_nonneg l) hw_gt_l.le 3
    have hneg_le : -c_tail * (w ^ 3 / N ^ 2) ≤ -c_tail * ((l : ℝ) ^ 3 / N ^ 2) := by
      nlinarith
    linarith
  · have hn_le_h : n ≤ h := not_lt.mp hhn
    have hempty : ({p : UpRightPath m n | h + 1 ≤ p.exit.2} : Set (UpRightPath m n)) = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hge
      have hle := exit_snd_le p
      omega
    simp only [h, hempty, measureReal_empty, integral_zero]
    exact (Real.exp_pos _).le

private theorem pow_four_le_const_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    x ^ 4 ≤ 256 * Real.exp x := by
  have h1 : x / 4 ≤ Real.exp (x / 4) := by linarith [Real.add_one_le_exp (x / 4)]
  have h4 : (x / 4) ^ 4 ≤ (Real.exp (x / 4)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h1 4
  have hexp : (Real.exp (x / 4)) ^ 4 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [hexp] at h4
  linarith [show (x / 4) ^ 4 = x ^ 4 / 256 by ring]

private theorem exp_nat_eq_one_add_sum_vert (t : ℝ) (r : ℕ) :
    Real.exp (t * (r : ℝ)) =
      1 + ∑ j ∈ Finset.range r, (Real.exp (t * ((j : ℝ) + 1)) - Real.exp (t * (j : ℝ))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, Nat.cast_add, Nat.cast_one]
    ring

private theorem sum_exp_neg_cubic_le_vert {c N : ℝ} (hc : 0 < c) (hN : 1 ≤ N) (K : ℕ) :
    (∑ l ∈ Finset.range K, Real.exp (-(c / 2) * ((l : ℝ) / N ^ (2 / 3 : ℝ)) ^ 3)) ≤
      (4 / c + 3) * N ^ (2 / 3 : ℝ) := by
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  have hN23_ge : (1 : ℝ) ≤ N ^ (2 / 3 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have hN23_pos : 0 < N ^ (2 / 3 : ℝ) := zero_lt_one.trans_le hN23_ge
  let L₀ : ℕ := Nat.ceil (N ^ (2 / 3 : ℝ))
  let x : ℝ := (c / 2) * N ^ (-2 / 3 : ℝ)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hpt (l : ℕ) :
      Real.exp (-(c / 2) * ((l : ℝ) / N ^ (2 / 3 : ℝ)) ^ 3) ≤
        (if l < L₀ then (1 : ℝ) else 0) + Real.exp (-x * (l : ℝ)) := by
    by_cases hlt : l < L₀
    · simp only [hlt, ↓reduceIte]
      have h1 : Real.exp (-(c / 2) * ((l : ℝ) / N ^ (2 / 3 : ℝ)) ^ 3) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have : 0 ≤ (c / 2) * ((l : ℝ) / N ^ (2 / 3 : ℝ)) ^ 3 := by positivity
          linarith)
      linarith [Real.exp_pos (-x * (l : ℝ))]
    · simp only [hlt, ↓reduceIte, zero_add]
      have hge : L₀ ≤ l := not_lt.mp hlt
      have hl_ge : N ^ (2 / 3 : ℝ) ≤ (l : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hge)
      have hu_ge : (1 : ℝ) ≤ (l : ℝ) / N ^ (2 / 3 : ℝ) := (one_le_div hN23_pos).mpr hl_ge
      let u : ℝ := (l : ℝ) / N ^ (2 / 3 : ℝ)
      have hu_cube : u ≤ u ^ 3 := by
        have hu2 : (1 : ℝ) ≤ u ^ 2 := by nlinarith [hu_ge]
        nlinarith [hu_ge, hu2]
      apply Real.exp_le_exp.mpr
      have hinv : (N ^ (2 / 3 : ℝ))⁻¹ = N ^ (-2 / 3 : ℝ) := by
        rw [← Real.rpow_neg hN_pos.le]; norm_num
      have hxu : x * (l : ℝ) = (c / 2) * u := by
        dsimp [x, u]
        rw [← hinv, div_eq_mul_inv (l : ℝ) (N ^ (2 / 3 : ℝ))]; ring
      nlinarith
  calc
    (∑ l ∈ Finset.range K, Real.exp (-(c / 2) * ((l : ℝ) / N ^ (2 / 3 : ℝ)) ^ 3))
      ≤ ∑ l ∈ Finset.range K, ((if l < L₀ then (1 : ℝ) else 0) + Real.exp (-x * (l : ℝ))) :=
        Finset.sum_le_sum fun l _ => hpt l
    _ = (∑ l ∈ Finset.range K, (if l < L₀ then (1 : ℝ) else 0)) +
          ∑ l ∈ Finset.range K, Real.exp (-x * (l : ℝ)) := Finset.sum_add_distrib
    _ ≤ (L₀ : ℝ) + (1 / x + 1) := by
        refine add_le_add ?_ (geom_sum_exp_neg_le hx_pos K)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsub : (Finset.range K).filter (· < L₀) ⊆ Finset.range L₀ := by
          intro l hl
          simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢
          exact hl.2
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range L₀)
    _ ≤ (2 * N ^ (2 / 3 : ℝ)) + ((2 / c) * N ^ (2 / 3 : ℝ) + N ^ (2 / 3 : ℝ)) := by
        have hL₀_le : (L₀ : ℝ) ≤ 2 * N ^ (2 / 3 : ℝ) := by
          have hceil : (L₀ : ℝ) ≤ N ^ (2 / 3 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
          linarith
        have h1x : 1 / x = (2 / c) * N ^ (2 / 3 : ℝ) := by
          have hprod : N ^ (-2 / 3 : ℝ) * N ^ (2 / 3 : ℝ) = 1 := by
            rw [← Real.rpow_add hN_pos]; norm_num
          rw [div_eq_iff hx_pos.ne']
          symm
          calc
            (2 / c) * N ^ (2 / 3 : ℝ) * x
              = ((2 / c) * (c / 2)) * (N ^ (-2 / 3 : ℝ) * N ^ (2 / 3 : ℝ)) := by dsimp [x]; ring
            _ = 1 := by rw [hprod]; field_simp [hc.ne']
        rw [h1x]
        linarith
    _ ≤ (4 / c + 3) * N ^ (2 / 3 : ℝ) := by
        have : 2 / c ≤ 4 / c := div_le_div_of_nonneg_right (by norm_num) hc.le
        nlinarith

private theorem young_cubic_exponent_vert {c s_t u : ℝ} (hc : 0 < c) (hs : 0 ≤ s_t) (hu : 0 ≤ u) :
    s_t * u - c * u ^ 3 ≤
      -(c / 2) * u ^ 3 + Real.sqrt (2 / c) * s_t ^ (3 / 2 : ℝ) := by
  let M : ℝ := Real.sqrt ((2 / c) * s_t)
  have hrpow_32 : s_t * Real.sqrt s_t = s_t ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    rcases hs.eq_or_lt with rfl | hs_pos
    · simp
    · calc
        s_t * s_t ^ (1 / 2 : ℝ) = s_t ^ (1 : ℝ) * s_t ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = s_t ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hs_pos]; norm_num
  have hM_mul : s_t * M = Real.sqrt (2 / c) * s_t ^ (3 / 2 : ℝ) := by
    dsimp [M]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 / c)]
    calc
      s_t * (Real.sqrt (2 / c) * Real.sqrt s_t)
        = Real.sqrt (2 / c) * (s_t * Real.sqrt s_t) := by ring
      _ = Real.sqrt (2 / c) * s_t ^ (3 / 2 : ℝ) := by rw [hrpow_32]
  suffices h : s_t * u - (c / 2) * u ^ 3 ≤ Real.sqrt (2 / c) * s_t ^ (3 / 2 : ℝ) by linarith
  rcases le_or_gt u M with hle | hgt
  · have h1 : s_t * u ≤ s_t * M := mul_le_mul_of_nonneg_left hle hs
    have h2 : 0 ≤ (c / 2) * u ^ 3 := by positivity
    linarith
  · have hM2 : M ^ 2 = (2 / c) * s_t := Real.sq_sqrt (by positivity)
    have hu2 : (2 / c) * s_t ≤ u ^ 2 := by rw [← hM2]; nlinarith [Real.sqrt_nonneg ((2 / c) * s_t)]
    have hcu2 : s_t ≤ (c / 2) * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left hu2 (by positivity : 0 ≤ c / 2)
      have hcancel : (c / 2) * ((2 / c) * s_t) = s_t := by field_simp [hc.ne']
      linarith
    have hneg : u * (s_t - (c / 2) * u ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hu (by linarith)
    have heq : s_t * u - (c / 2) * u ^ 3 = u * (s_t - (c / 2) * u ^ 2) := by ring
    have hterm_nn : 0 ≤ Real.sqrt (2 / c) * s_t ^ (3 / 2 : ℝ) := by positivity
    linarith

private theorem measurable_boundaryQuantileEnv_vert (α β : Measure ℝ) :
    Measurable (boundaryQuantileEnvironment α β) := by
  refine Measurable.of_eval fun s => ?_
  cases s with
  | bottom i => exact (measurable_lowerQuantile α).comp (measurable_pi_apply (InputSite.bottom i))
  | left j => exact (measurable_lowerQuantile β).comp (measurable_pi_apply (InputSite.left j))
  | bulk i j => exact measurable_pi_apply (InputSite.bulk i j)

/-- Uniform annealed exponential-moment estimate for the vertical exit `τ_Y` under `PC` on any
compact base-tilt interval `[s_lo, s_hi]` with interior margin `δ > 0` inside
`stationaryTiltDomain μ ν`. Notice `[s_lo, s_hi]` need not contain `0`. -/
theorem exact_vertical_exit_mgf_le_of_Icc
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hPC : D.PolymerConvexOnGaps)
    {s_lo s_hi δ C₀ : ℝ} (hslo_hi : s_lo ≤ s_hi) (hδ : 0 < δ) (hC₀ : 0 < C₀)
    (hJ : Icc (s_lo - 2 * δ) (s_hi + 2 * δ) ⊆ stationaryTiltDomain μ ν) :
    ∃ C > 0,
      ∀ {s : ℝ}, s ∈ Icc s_lo s_hi →
      ∀ {N : ℝ}, 1 ≤ N →
      ∀ {m n : ℕ}, max (m : ℝ) (n : ℝ) ≤ C₀ * N →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
        let vy := iteratedDeriv 2 (cgf id ν) (-s)
        let ds := (-cgfImbalance μ ν s m n) / vy
        Integrable
            (fun ω => ∫ p, Real.exp (t * (p.exit.2 : ℝ))
              ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
            uniformInputMeasure ∧
          (∫ ω, ∫ p, Real.exp (t * (p.exit.2 : ℝ))
              ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure) ≤
            C * Real.exp (C * N * t ^ (3 / 2 : ℝ) + t * max ds 0) := by
  obtain ⟨c_tail, hc_tail_pos, htail⟩ :=
    D.exact_vertical_exit_cubic_tail_le_of_Icc hnν hPC hslo_hi hδ hC₀ hJ
  let K_sum : ℝ := 4 / c_tail + 3
  have hK_sum_pos : 0 < K_sum := by dsimp [K_sum]; positivity
  let C_Y : ℝ := Real.sqrt (2 / c_tail)
  let C_out : ℝ := max (Real.exp 2 * (1 + 2 * K_sum)) (C_Y + 1)
  have hC_out_pos : 0 < C_out :=
    lt_of_lt_of_le (by positivity : 0 < Real.exp 2 * (1 + 2 * K_sum)) (le_max_left _ _)
  refine ⟨C_out, hC_out_pos, ?_⟩
  intro s hs N hN m n hmax t ht0 ht1 vy ds
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  have hN23_pos : 0 < N ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hN_pos _
  have hmeas_q : Measurable
      (fun ω => ∫ p, Real.exp (t * (p.exit.2 : ℝ))
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n) :=
    (measurable_integral_quenchedPathMeasure
      (fun p : UpRightPath m n => Real.exp (t * (p.exit.2 : ℝ)))).comp
      ((D.measurable_transitionField (measurable_diniRoute hPC.monotoneOnGaps)).comp
        (measurable_boundaryQuantileEnv_vert _ _))
  have hint_q : Integrable
      (fun ω => ∫ p, Real.exp (t * (p.exit.2 : ℝ))
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
      uniformInputMeasure := by
    refine (integrable_const (Real.exp (t * (n : ℝ)))).mono'
      hmeas_q.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have hnn : 0 ≤ ∫ p, Real.exp (t * (p.exit.2 : ℝ))
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n :=
      integral_nonneg fun p => (Real.exp_pos _).le
    have hbd : ∫ p, Real.exp (t * (p.exit.2 : ℝ))
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ≤ Real.exp (t * (n : ℝ)) := by
      have hm := integral_mono (μ := D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
        Integrable.of_finite Integrable.of_finite
        (fun p : UpRightPath m n => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (exit_snd_le p)) ht0))
      simpa only [integral_const, probReal_univ, one_smul] using hm
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hbd
  refine ⟨hint_q, ?_⟩
  let h₀ : ℕ := Nat.floor (max ds 0) + 1
  have hh₀_le : (h₀ : ℝ) ≤ max ds 0 + 1 := by
    dsimp [h₀]; push_cast
    linarith [Nat.floor_le (le_max_right ds (0 : ℝ))]
  have hstep_le (j : ℕ) :
      Real.exp (t * ((j : ℝ) + 1)) - Real.exp (t * (j : ℝ)) ≤
        t * Real.exp (t * ((j : ℝ) + 1)) := by
    have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (t * ((j : ℝ) + 1))).le
    have hprod : Real.exp (t * ((j : ℝ) + 1)) * Real.exp (-t) = Real.exp (t * (j : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hprod] at hmul
    linarith
  have hstep_nn (j : ℕ) :
      0 ≤ Real.exp (t * ((j : ℝ) + 1)) - Real.exp (t * (j : ℝ)) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  -- Pointwise decomposition of `𝔼_Q[exp(t τ_Y)]` into `≤ h₀` and tail `j ≥ h₀`.
  have hquenched_le (ω : InputSite → ℝ) :
      (∫ p, Real.exp (t * (p.exit.2 : ℝ)) ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n) ≤
        Real.exp (t * (h₀ : ℝ)) +
          ∑ l ∈ Finset.range n,
            (Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ)) - Real.exp (t * (h₀ + l : ℕ))) *
              (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n).real
                {p | (h₀ + l) + 1 ≤ p.exit.2} := by
    let Q := D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n
    have hpt (p : UpRightPath m n) :
        Real.exp (t * (p.exit.2 : ℝ)) ≤
          Real.exp (t * (h₀ : ℝ)) +
            ∑ l ∈ Finset.range n,
              (Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ)) - Real.exp (t * (h₀ + l : ℕ))) *
                ({q : UpRightPath m n | (h₀ + l) + 1 ≤ q.exit.2}.indicator (1 : UpRightPath m n → ℝ) p) := by
      by_cases hle : p.exit.2 ≤ h₀
      · have h1 : Real.exp (t * (p.exit.2 : ℝ)) ≤ Real.exp (t * (h₀ : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) ht0)
        have h2 : 0 ≤ ∑ l ∈ Finset.range n,
            (Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ)) - Real.exp (t * (h₀ + l : ℕ))) *
              ({q : UpRightPath m n | (h₀ + l) + 1 ≤ q.exit.2}.indicator (1 : UpRightPath m n → ℝ) p) := by
          refine Finset.sum_nonneg fun l _ => mul_nonneg ?_ ?_
          · exact_mod_cast hstep_nn (h₀ + l)
          · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
        linarith
      · have hgt : h₀ < p.exit.2 := not_le.mp hle
        let d : ℕ := p.exit.2 - h₀
        have hd_le_n : d ≤ n := by have := exit_snd_le p; omega
        have heq_exp :
            Real.exp (t * (p.exit.2 : ℝ)) =
              Real.exp (t * (h₀ : ℝ)) +
                ∑ l ∈ Finset.range d,
                  (Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ)) - Real.exp (t * (h₀ + l : ℕ))) := by
          have hsum_d :
              (∑ l ∈ Finset.range d,
                (Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ)) - Real.exp (t * (h₀ + l : ℕ)))) =
              Real.exp (t * ((h₀ + d : ℕ) : ℝ)) - Real.exp (t * (h₀ : ℝ)) := by
            induction d with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, ih]
              push_cast
              have harg : t * ((h₀ : ℝ) + ((k : ℝ) + 1)) = t * (((h₀ : ℝ) + (k : ℝ)) + 1) := by ring
              rw [harg]; ring
          rw [hsum_d, show h₀ + d = p.exit.2 by omega]
          ring
        rw [heq_exp]
        refine add_le_add le_rfl ?_
        have hsub : Finset.range d ⊆ Finset.range n := Finset.range_mono hd_le_n
        calc
          (∑ l ∈ Finset.range d,
            (Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ)) - Real.exp (t * (h₀ + l : ℕ))))
            = ∑ l ∈ Finset.range d,
                (Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ)) - Real.exp (t * (h₀ + l : ℕ))) *
                  ({q : UpRightPath m n | (h₀ + l) + 1 ≤ q.exit.2}.indicator (1 : UpRightPath m n → ℝ) p) := by
                refine Finset.sum_congr rfl fun l hl => ?_
                have hl_lt : l < d := Finset.mem_range.mp hl
                have hmem : p ∈ {q : UpRightPath m n | (h₀ + l) + 1 ≤ q.exit.2} := by
                  simp only [mem_ofPred_eq]; omega
                rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          _ ≤ ∑ l ∈ Finset.range n,
                (Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ)) - Real.exp (t * (h₀ + l : ℕ))) *
                  ({q : UpRightPath m n | (h₀ + l) + 1 ≤ q.exit.2}.indicator (1 : UpRightPath m n → ℝ) p) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ =>
                  mul_nonneg (by exact_mod_cast hstep_nn (h₀ + l))
                    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    have hm := integral_mono (μ := Q) Integrable.of_finite Integrable.of_finite hpt
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ, one_smul,
      integral_finsetSum _ fun _ _ => Integrable.of_finite] at hm
    refine hm.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, integral_indicator_one MeasurableSet.of_discrete]
  have hrhs_int : Integrable (fun ω =>
      Real.exp (t * (h₀ : ℝ)) +
        ∑ l ∈ Finset.range n,
          (Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ)) - Real.exp (t * (h₀ + l : ℕ))) *
            (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n).real
              {p | (h₀ + l) + 1 ≤ p.exit.2}) uniformInputMeasure :=
    (integrable_const _).add (integrable_finsetSum _ fun l _ =>
      (D.integrable_diniPathMeasure_real hPC.monotoneOnGaps s (-s) m n _).const_mul _)
  have hint_mono := integral_mono hint_q hrhs_int hquenched_le
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun l _ =>
      (D.integrable_diniPathMeasure_real hPC.monotoneOnGaps s (-s) m n _).const_mul _),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun l _ =>
      (D.integrable_diniPathMeasure_real hPC.monotoneOnGaps s (-s) m n _).const_mul _] at hint_mono
  -- Bound each tail summand using `htail` and `young_cubic_exponent_vert`.
  let s_t : ℝ := t * N ^ (2 / 3 : ℝ)
  have hs_t_nn : 0 ≤ s_t := mul_nonneg ht0 hN23_pos.le
  have hs_t_32 : s_t ^ (3 / 2 : ℝ) = N * t ^ (3 / 2 : ℝ) := by
    dsimp [s_t]
    rw [Real.mul_rpow ht0 hN23_pos.le, ← Real.rpow_mul hN_pos.le]
    have hpow : (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 := by norm_num
    rw [hpow, Real.rpow_one]
    ring
  have htail_sum_le :
      (∑ l ∈ Finset.range n,
        ∫ ω, (Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ)) - Real.exp (t * (h₀ + l : ℕ))) *
          (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n).real
            {p | (h₀ + l) + 1 ≤ p.exit.2} ∂uniformInputMeasure) ≤
        Real.exp (t * ((h₀ : ℝ) + 1)) * (s_t * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ))) * K_sum := by
    calc
      (∑ l ∈ Finset.range n,
        ∫ ω, (Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ)) - Real.exp (t * (h₀ + l : ℕ))) *
          (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n).real
            {p | (h₀ + l) + 1 ≤ p.exit.2} ∂uniformInputMeasure)
        = ∑ l ∈ Finset.range n,
            (Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ)) - Real.exp (t * (h₀ + l : ℕ))) *
              (∫ ω, (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n).real
                {p | (h₀ + l) + 1 ≤ p.exit.2} ∂uniformInputMeasure) := by
            refine Finset.sum_congr rfl fun l _ => integral_const_mul _ _
      _ ≤ ∑ l ∈ Finset.range n,
            (t * Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ))) *
              Real.exp (-c_tail * ((l : ℝ) / N ^ (2 / 3 : ℝ)) ^ 3) := by
            refine Finset.sum_le_sum fun l _ => ?_
            have h1 : Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ)) - Real.exp (t * (h₀ + l : ℕ)) ≤
                t * Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ)) := by exact_mod_cast hstep_le (h₀ + l)
            have h2 := htail hs hN hmax l
            exact mul_le_mul h1 h2 (integral_nonneg fun _ => measureReal_nonneg) (by positivity)
      _ ≤ ∑ l ∈ Finset.range n,
            t * Real.exp (t * ((h₀ : ℝ) + 1)) * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) *
              Real.exp (-(c_tail / 2) * ((l : ℝ) / N ^ (2 / 3 : ℝ)) ^ 3) := by
            refine Finset.sum_le_sum fun l _ => ?_
            let u : ℝ := (l : ℝ) / N ^ (2 / 3 : ℝ)
            have hu_nn : 0 ≤ u := div_nonneg (Nat.cast_nonneg l) hN23_pos.le
            have hy := young_cubic_exponent_vert hc_tail_pos hs_t_nn hu_nn
            rw [hs_t_32] at hy
            have htu : s_t * u = t * (l : ℝ) := by
              dsimp [s_t, u]; field_simp [hN23_pos.ne']
            rw [htu] at hy
            have hexp_split :
                t * Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ)) *
                  Real.exp (-c_tail * u ^ 3) =
                t * Real.exp (t * ((h₀ : ℝ) + 1)) * Real.exp (t * (l : ℝ) - c_tail * u ^ 3) := by
              rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
              congr 1; congr 1; push_cast; ring
            have hexp_rhs :
                t * Real.exp (t * ((h₀ : ℝ) + 1)) * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) *
                  Real.exp (-(c_tail / 2) * u ^ 3) =
                t * Real.exp (t * ((h₀ : ℝ) + 1)) *
                  Real.exp (-(c_tail / 2) * u ^ 3 + C_Y * N * t ^ (3 / 2 : ℝ)) := by
              rw [mul_assoc (t * Real.exp (t * ((h₀ : ℝ) + 1))), ← Real.exp_add]
              congr 1; congr 1; ring
            change t * Real.exp (t * ((h₀ + l : ℕ) + 1 : ℝ)) * Real.exp (-c_tail * u ^ 3) ≤ _
            rw [hexp_split, hexp_rhs]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [C_Y]; linarith))
              (by positivity)
      _ = t * Real.exp (t * ((h₀ : ℝ) + 1)) * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) *
            ∑ l ∈ Finset.range n, Real.exp (-(c_tail / 2) * ((l : ℝ) / N ^ (2 / 3 : ℝ)) ^ 3) := by
            rw [Finset.mul_sum]
      _ ≤ t * Real.exp (t * ((h₀ : ℝ) + 1)) * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) *
            (K_sum * N ^ (2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_exp_neg_cubic_le_vert hc_tail_pos hN n) (by positivity)
      _ = Real.exp (t * ((h₀ : ℝ) + 1)) * (s_t * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ))) * K_sum := by
            dsimp [s_t]; ring
  -- Absorb `s_t ≤ 2 exp(s_t^{3/2}) = 2 exp(N t^{3/2})` and `t (h₀ + 1) ≤ 2 + t max ds 0`.
  have hst_le : s_t ≤ 2 * Real.exp (N * t ^ (3 / 2 : ℝ)) := by
    rw [← hs_t_32]
    rcases le_total s_t 1 with hle1 | hge1
    · linarith [Real.one_le_exp (by positivity : 0 ≤ s_t ^ (3 / 2 : ℝ))]
    · have hpow : s_t ≤ s_t ^ (3 / 2 : ℝ) := by
        calc
          s_t = s_t ^ (1 : ℝ) := (Real.rpow_one s_t).symm
          _ ≤ s_t ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
      linarith [Real.add_one_le_exp (s_t ^ (3 / 2 : ℝ))]
  have hexp_h0_le : Real.exp (t * ((h₀ : ℝ) + 1)) ≤ Real.exp 2 * Real.exp (t * max ds 0) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hh₀_le, ht0, ht1])
  have hexp_h0_le' : Real.exp (t * (h₀ : ℝ)) ≤ Real.exp 2 * Real.exp (t * max ds 0) := by
    exact (Real.exp_le_exp.mpr (by nlinarith [ht0])).trans hexp_h0_le
  have hC_Y1 : C_Y + 1 ≤ C_out := le_max_right _ _
  have hC_pre : Real.exp 2 * (1 + 2 * K_sum) ≤ C_out := le_max_left _ _
  have hexp_C : Real.exp ((C_Y + 1) * N * t ^ (3 / 2 : ℝ)) ≤ Real.exp (C_out * N * t ^ (3 / 2 : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ N * t ^ (3 / 2 : ℝ) by positivity])
  have hexp_1 : (1 : ℝ) ≤ Real.exp (C_out * N * t ^ (3 / 2 : ℝ)) :=
    Real.one_le_exp (by positivity)
  have hcomb :
      Real.exp (t * (h₀ : ℝ)) +
        Real.exp (t * ((h₀ : ℝ) + 1)) * (s_t * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ))) * K_sum ≤
        C_out * Real.exp (C_out * N * t ^ (3 / 2 : ℝ) + t * max ds 0) := by
    have hprod :
        s_t * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) ≤ 2 * Real.exp (C_out * N * t ^ (3 / 2 : ℝ)) := by
      calc
        s_t * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ))
          ≤ (2 * Real.exp (N * t ^ (3 / 2 : ℝ))) * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hst_le (Real.exp_pos _).le
        _ = 2 * Real.exp ((C_Y + 1) * N * t ^ (3 / 2 : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ 2 * Real.exp (C_out * N * t ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_C (by norm_num)
    have hterm1 :
        Real.exp (t * (h₀ : ℝ)) ≤
          Real.exp 2 * Real.exp (C_out * N * t ^ (3 / 2 : ℝ)) * Real.exp (t * max ds 0) := by
      calc
        Real.exp (t * (h₀ : ℝ)) ≤ Real.exp 2 * Real.exp (t * max ds 0) := hexp_h0_le'
        _ = Real.exp 2 * 1 * Real.exp (t * max ds 0) := by ring
        _ ≤ Real.exp 2 * Real.exp (C_out * N * t ^ (3 / 2 : ℝ)) * Real.exp (t * max ds 0) := by
            gcongr
    have hterm2 :
        Real.exp (t * ((h₀ : ℝ) + 1)) * (s_t * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ))) * K_sum ≤
          (Real.exp 2 * (2 * K_sum)) * Real.exp (C_out * N * t ^ (3 / 2 : ℝ)) * Real.exp (t * max ds 0) := by
      calc
        Real.exp (t * ((h₀ : ℝ) + 1)) * (s_t * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ))) * K_sum
          ≤ (Real.exp 2 * Real.exp (t * max ds 0)) *
              (2 * Real.exp (C_out * N * t ^ (3 / 2 : ℝ))) * K_sum := by
            gcongr
        _ = (Real.exp 2 * (2 * K_sum)) * Real.exp (C_out * N * t ^ (3 / 2 : ℝ)) * Real.exp (t * max ds 0) := by
            ring
    calc
      Real.exp (t * (h₀ : ℝ)) +
          Real.exp (t * ((h₀ : ℝ) + 1)) * (s_t * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ))) * K_sum
        ≤ Real.exp 2 * (1 + 2 * K_sum) *
            (Real.exp (C_out * N * t ^ (3 / 2 : ℝ)) * Real.exp (t * max ds 0)) := by linarith
      _ ≤ C_out * (Real.exp (C_out * N * t ^ (3 / 2 : ℝ)) * Real.exp (t * max ds 0)) :=
          mul_le_mul_of_nonneg_right hC_pre (by positivity)
      _ = C_out * Real.exp (C_out * N * t ^ (3 / 2 : ℝ) + t * max ds 0) := by rw [Real.exp_add]
  exact hint_mono.trans ((add_le_add le_rfl htail_sum_le).trans hcomb)

/-- Uniform annealed fourth vertical exit-moment estimate on any compact base-tilt interval
`[s_lo, s_hi]` with interior margin `δ > 0` inside `stationaryTiltDomain μ ν`
(`bf:lem:stationary-input`): whenever `|Δ_s(m, n)| ≤ A (m + n)^{2/3}`, we have
`𝔼[𝔼_{Q^{(s,-s)}_{m,n}}[τ_Y^4]] ≤ C (m + n)^{8/3}` for all `m, n : ℕ`. Notice `[s_lo, s_hi]` need
not contain `0`. -/
theorem exact_vertical_exit_fourth_moment_le_of_Icc
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hPC : D.PolymerConvexOnGaps)
    {s_lo s_hi δ A : ℝ} (hslo_hi : s_lo ≤ s_hi) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hJ : Icc (s_lo - 2 * δ) (s_hi + 2 * δ) ⊆ stationaryTiltDomain μ ν) :
    ∃ C > 0,
      ∀ {s : ℝ}, s ∈ Icc s_lo s_hi →
      ∀ (m n : ℕ),
        |cgfImbalance μ ν s m n| ≤ A * ((m : ℝ) + (n : ℝ)) ^ (2 / 3 : ℝ) →
        Integrable
            (fun ω => ∫ p, ((p.exit.2 : ℝ) ^ 4)
              ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
            uniformInputMeasure ∧
          (∫ ω, ∫ p, ((p.exit.2 : ℝ) ^ 4)
              ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure) ≤
            C * ((m : ℝ) + (n : ℝ)) ^ (8 / 3 : ℝ) := by
  have hsub_base : Icc s_lo s_hi ⊆ Icc (s_lo - 2 * δ) (s_hi + 2 * δ) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcont_ν2 : ContinuousOn (fun s => iteratedDeriv 2 (cgf id ν) (-s)) (Icc s_lo s_hi) := by
    intro s hs
    have hc := (analyticOnNhd_iteratedDeriv_cgf id ν 2 (-s)
      ((mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ (hsub_base hs))).2)).continuousAt
    exact (hc.comp continuous_neg.continuousAt).continuousWithinAt
  obtain ⟨s_min, hs_min_mem, hs_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨s_lo, le_rfl, hslo_hi⟩ hcont_ν2
  let vmin : ℝ := iteratedDeriv 2 (cgf id ν) (-s_min)
  have hvmin_pos : 0 < vmin := iteratedDeriv_two_cgf_pos_of_nonDirac hnν
    ((mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ (hsub_base hs_min_mem))).2)
  have hvmin_le : ∀ s ∈ Icc s_lo s_hi, vmin ≤ iteratedDeriv 2 (cgf id ν) (-s) :=
    fun s hs => isMinOn_iff.mp hs_min s hs
  obtain ⟨C₁, hC₁_pos, hmgf⟩ :=
    D.exact_vertical_exit_mgf_le_of_Icc hnν hPC hslo_hi hδ zero_lt_one hJ
  let C_out : ℝ := 256 * C₁ * Real.exp (C₁ + A / vmin)
  have hC_out_pos : 0 < C_out := by dsimp [C_out]; positivity
  refine ⟨C_out, hC_out_pos, ?_⟩
  intro s hs m n hΔ
  have hmeas_q : Measurable
      (fun ω => ∫ p, ((p.exit.2 : ℝ) ^ 4)
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n) :=
    (measurable_integral_quenchedPathMeasure
      (fun p : UpRightPath m n => (p.exit.2 : ℝ) ^ 4)).comp
      ((D.measurable_transitionField (measurable_diniRoute hPC.monotoneOnGaps)).comp
        (measurable_boundaryQuantileEnv_vert _ _))
  have hint_q : Integrable
      (fun ω => ∫ p, ((p.exit.2 : ℝ) ^ 4)
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
      uniformInputMeasure := by
    refine (integrable_const ((n : ℝ) ^ 4)).mono'
      hmeas_q.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have hnn : 0 ≤ ∫ p, ((p.exit.2 : ℝ) ^ 4)
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n :=
      integral_nonneg fun p => by positivity
    have hbd : ∫ p, ((p.exit.2 : ℝ) ^ 4)
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ≤ (n : ℝ) ^ 4 := by
      have hm := integral_mono (μ := D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
        Integrable.of_finite Integrable.of_finite
        (fun p : UpRightPath m n => pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) p.exit.2)
          (Nat.cast_le.mpr (exit_snd_le p) : (p.exit.2 : ℝ) ≤ (n : ℝ)) 4)
      simpa only [integral_const, probReal_univ, one_smul] using hm
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hbd
  refine ⟨hint_q, ?_⟩
  by_cases hmn0 : m + n = 0
  · have hm0 : m = 0 := Nat.eq_zero_of_add_eq_zero_right hmn0
    have hn0 : n = 0 := Nat.eq_zero_of_add_eq_zero_left hmn0
    subst hm0; subst hn0
    have hzero_q (ω : InputSite → ℝ) :
        (∫ p, ((p.exit.2 : ℝ) ^ 4)
          ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω 0 0) = 0 := by
      refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
      have hp0 : p.exit.2 = 0 := Nat.eq_zero_of_le_zero (exit_snd_le p)
      simp [hp0]
    simp_rw [hzero_q, integral_zero]
    positivity
  · let N : ℝ := (m : ℝ) + (n : ℝ)
    have hN_ge1 : (1 : ℝ) ≤ N := by
      have h1 : (1 : ℕ) ≤ m + n := Nat.one_le_iff_ne_zero.mpr hmn0
      dsimp [N]; exact_mod_cast h1
    have hN_pos : 0 < N := zero_lt_one.trans_le hN_ge1
    have hmax : max (m : ℝ) (n : ℝ) ≤ 1 * N := by
      rw [one_mul]
      exact max_le (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) n))
        (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) m))
    let t : ℝ := N ^ (-2 / 3 : ℝ)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hN_pos _
    have ht_le1 : t ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num : (-2 / 3 : ℝ) ≤ 0)).trans_eq
        (Real.rpow_zero N)
    obtain ⟨hexp_int, hexp_bd⟩ := hmgf hs hN_ge1 hmax ht_pos.le ht_le1
    have hNt32 : N * t ^ (3 / 2 : ℝ) = 1 := by
      dsimp [t]
      rw [← Real.rpow_mul hN_pos.le]
      calc
        N * N ^ ((-2 / 3 : ℝ) * (3 / 2 : ℝ))
          = N ^ (1 : ℝ) * N ^ ((-2 / 3 : ℝ) * (3 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = 1 := by rw [← Real.rpow_add hN_pos]; norm_num
    have hvy_ge : vmin ≤ iteratedDeriv 2 (cgf id ν) (-s) := hvmin_le s hs
    have hvy_pos : 0 < iteratedDeriv 2 (cgf id ν) (-s) := hvmin_pos.trans_le hvy_ge
    have htds_le :
        t * max ((-cgfImbalance μ ν s m n) / iteratedDeriv 2 (cgf id ν) (-s)) 0 ≤ A / vmin := by
      have hmax_ds :
          max ((-cgfImbalance μ ν s m n) / iteratedDeriv 2 (cgf id ν) (-s)) 0 ≤
            (A / vmin) * N ^ (2 / 3 : ℝ) := by
        refine max_le ?_ (by positivity)
        calc
          (-cgfImbalance μ ν s m n) / iteratedDeriv 2 (cgf id ν) (-s)
            ≤ |cgfImbalance μ ν s m n| / iteratedDeriv 2 (cgf id ν) (-s) :=
              div_le_div_of_nonneg_right (neg_le_abs _) hvy_pos.le
          _ ≤ |cgfImbalance μ ν s m n| / vmin :=
              div_le_div_of_nonneg_left (abs_nonneg _) hvmin_pos hvy_ge
          _ ≤ (A * N ^ (2 / 3 : ℝ)) / vmin :=
              div_le_div_of_nonneg_right hΔ hvmin_pos.le
          _ = (A / vmin) * N ^ (2 / 3 : ℝ) := by ring
      have hm := mul_le_mul_of_nonneg_left hmax_ds ht_pos.le
      have hcancel : t * ((A / vmin) * N ^ (2 / 3 : ℝ)) = A / vmin := by
        dsimp [t]
        calc
          N ^ (-2 / 3 : ℝ) * (A / vmin * N ^ (2 / 3 : ℝ))
            = (A / vmin) * (N ^ (-2 / 3 : ℝ) * N ^ (2 / 3 : ℝ)) := by ring
          _ = A / vmin := by rw [← Real.rpow_add hN_pos]; norm_num
      linarith
    have hpow4_pt (ω : InputSite → ℝ) :
        (∫ p, ((p.exit.2 : ℝ) ^ 4) ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n) ≤
          (256 * N ^ (8 / 3 : ℝ)) *
            (∫ p, Real.exp (t * (p.exit.2 : ℝ))
              ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n) := by
      rw [← integral_const_mul]
      refine integral_mono (μ := D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
        Integrable.of_finite Integrable.of_finite fun p => ?_
      have h1 := pow_four_le_const_mul_exp (mul_nonneg ht_pos.le (Nat.cast_nonneg p.exit.2))
      rw [mul_pow] at h1
      have ht4_mul : t ^ 4 * N ^ (8 / 3 : ℝ) = 1 := by
        dsimp [t]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
        norm_num
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hN_pos (8 / 3 : ℝ)).le
      have hL : t ^ 4 * (p.exit.2 : ℝ) ^ 4 * N ^ (8 / 3 : ℝ) = (p.exit.2 : ℝ) ^ 4 := by
        calc
          t ^ 4 * (p.exit.2 : ℝ) ^ 4 * N ^ (8 / 3 : ℝ)
            = (t ^ 4 * N ^ (8 / 3 : ℝ)) * (p.exit.2 : ℝ) ^ 4 := by ring
          _ = (p.exit.2 : ℝ) ^ 4 := by rw [ht4_mul, one_mul]
      linarith
    have hle := integral_mono hint_q (hexp_int.const_mul _) hpow4_pt
    rw [integral_const_mul] at hle
    have hbd2 :
        (∫ ω, ∫ p, Real.exp (t * (p.exit.2 : ℝ))
          ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure) ≤
          C₁ * Real.exp (C₁ + A / vmin) := by
      refine hexp_bd.trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁_pos.le
      rw [mul_assoc, hNt32, mul_one]
      linarith [htds_le]
    calc
      (∫ ω, ∫ p, ((p.exit.2 : ℝ) ^ 4)
          ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure)
        ≤ (256 * N ^ (8 / 3 : ℝ)) * (C₁ * Real.exp (C₁ + A / vmin)) :=
          hle.trans (mul_le_mul_of_nonneg_left hbd2 (by positivity))
      _ = C_out * N ^ (8 / 3 : ℝ) := by dsimp [C_out]; ring

end LatticeGrowth.ConditionalUpdate
