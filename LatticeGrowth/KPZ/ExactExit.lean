module

public import LatticeGrowth.Analysis.ExitCGFExpansion
public import LatticeGrowth.KPZ.MixedBoundary
public import LatticeGrowth.KPZ.VarianceUpper
public import LatticeGrowth.Path.ExitMean
public import LatticeGrowth.Path.ExponentialComparison
public import LatticeGrowth.Stationary.BoundaryComparison
public import LatticeGrowth.Stationary.DiniPaths
public import LatticeGrowth.Stationary.PathTiltComparison
public import LatticeGrowth.Stationary.RainsEJS
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact `PC` exit exponential-moment and coupled boundary perturbation estimates

This module establishes the two core `PC` inputs to Theorem `thm:tails` (and, for the exit
exponential moment, to the point-source input lemma `bf:lem:stationary-input`):

1. **Lemma `lem:tails-exit` (`eq:tails-exit-mgf`)**: under nondegenerate boundary laws `μ, ν` and
   exact polymer convexity `PC`, on any compact base-tilt interval `[s_lo, s_hi]` with interior
   margin `δ > 0` inside `stationaryTiltDomain μ ν` (and in particular on `[-s_*, s_*]` whenever
   `0 ∈ int(𝒟(μ) ∩ 𝒟(ν))`), there exists `C > 0` such that for all `s ∈ [s_lo, s_hi]`, `N ≥ 1`,
   `m, n : ℕ` with `max(m, n) ≤ C₀ N`, and `0 ≤ t ≤ 1`,
   `𝔼[𝔼_{Q^{(s,-s)}_{m,n}}[exp(t τ_X)]] ≤ C exp(C N t^{3/2} + t (d_s(m, n))_+)`.
2. **Lemma `lem:tails-boundary`**: under nondegenerate boundary laws `μ, ν`, `PC` (or `C`), and
   `0 ∈ int(𝒟(μ) ∩ 𝒟(ν))`, there exist `C_b > 0` and `δ_b > 0` such that for all `m, n : ℕ` and
   `0 ≤ δ ≤ δ_b`,
   `𝔼[exp(δ (H_{m,n} - H^{(-δ,0)}_{m,n}))] ≤ √2 (𝔼[𝔼_{Q_{m,n}}[exp(2 C_b δ^2 τ_X)]])^{1/2}`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LatticeGrowth

/-! ### 1. Elementary Cauchy–Schwarz, discrete telescoping, and Young helpers -/

private theorem integrable_and_integral_mul_le_sqrt_nonneg {Ω : Type*} [MeasurableSpace Ω]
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

private theorem exp_nat_eq_one_add_sum (t : ℝ) (r : ℕ) :
    Real.exp (t * (r : ℝ)) =
      1 + ∑ j ∈ Finset.range r, (Real.exp (t * ((j : ℝ) + 1)) - Real.exp (t * (j : ℝ))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, Nat.cast_add, Nat.cast_one]
    ring

private theorem exp_step_le_mul_exp {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    0 ≤ Real.exp (t * ((j : ℝ) + 1)) - Real.exp (t * (j : ℝ)) ∧
      Real.exp (t * ((j : ℝ) + 1)) - Real.exp (t * (j : ℝ)) ≤
        t * Real.exp (t * ((j : ℝ) + 1)) := by
  have hnn : 0 ≤ Real.exp (t * ((j : ℝ) + 1)) - Real.exp (t * (j : ℝ)) := by
    apply sub_nonneg.mpr
    apply Real.exp_le_exp.mpr
    nlinarith
  refine ⟨hnn, ?_⟩
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hexp_pos : 0 < Real.exp (t * ((j : ℝ) + 1)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left h1 hexp_pos.le
  have hprod : Real.exp (t * ((j : ℝ) + 1)) * Real.exp (-t) = Real.exp (t * (j : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hprod] at hmul
  linarith

private theorem young_cubic_exponent {c s_t u : ℝ} (hc : 0 < c) (hs : 0 ≤ s_t) (hu : 0 ≤ u) :
    s_t * u - c * u ^ 3 ≤
      -(c / 2) * u ^ 3 + Real.sqrt (2 / c) * s_t ^ (3 / 2 : ℝ) := by
  let M : ℝ := Real.sqrt ((2 / c) * s_t)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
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
  have hterm_nn : 0 ≤ Real.sqrt (2 / c) * s_t ^ (3 / 2 : ℝ) := by positivity
  suffices h : s_t * u - (c / 2) * u ^ 3 ≤ Real.sqrt (2 / c) * s_t ^ (3 / 2 : ℝ) by linarith
  rcases le_or_gt u M with hle | hgt
  · have h1 : s_t * u ≤ s_t * M := mul_le_mul_of_nonneg_left hle hs
    have h2 : 0 ≤ (c / 2) * u ^ 3 := by positivity
    linarith
  · have hM2 : M ^ 2 = (2 / c) * s_t := Real.sq_sqrt (by positivity)
    have hu2 : (2 / c) * s_t ≤ u ^ 2 := by
      rw [← hM2]
      nlinarith
    have hcu2 : s_t ≤ (c / 2) * u ^ 2 := by
      have := mul_le_mul_of_nonneg_left hu2 (by positivity : 0 ≤ c / 2)
      have hcancel : (c / 2) * ((2 / c) * s_t) = s_t := by field_simp [hc.ne']
      linarith
    have hneg : u * (s_t - (c / 2) * u ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hu (by linarith)
    have heq : s_t * u - (c / 2) * u ^ 3 = u * (s_t - (c / 2) * u ^ 2) := by ring
    linarith

private theorem sum_exp_neg_cubic_le {c N : ℝ} (hc : 0 < c) (hN : 1 ≤ N) (K : ℕ) :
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
      have h2 : 0 ≤ Real.exp (-x * (l : ℝ)) := (Real.exp_pos _).le
      linarith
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
        rw [← Real.rpow_neg hN_pos.le]
        norm_num
      have hxu : x * (l : ℝ) = (c / 2) * u := by
        dsimp [x, u]
        rw [← hinv, div_eq_mul_inv (l : ℝ) (N ^ (2 / 3 : ℝ))]
        ring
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
        exact_mod_cast Finset.card_le_card hsub |>.trans_eq (Finset.card_range L₀)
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
        have : 2 / c ≤ 4 / c := by
          apply div_le_div_of_nonneg_right (by norm_num) hc.le
        nlinarith

/-! ### 2. Exact `PC` exit exponential-moment estimate (`lem:tails-exit`) -/

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (D : ConditionalUpdate μ ν)

private theorem exit_fst_le {m n : ℕ} (p : UpRightPath m n) : p.exit.1 ≤ m := by
  rcases p.exit_on_axes with ⟨hle, _⟩ | ⟨h0, _⟩
  · exact hle
  · omega

private theorem quenchedPathMeasure_exit_fst_compl' (q : TransitionField) (M n t : ℕ) :
    (quenchedPathMeasure q M n).real {p | t + 1 ≤ p.exit.1} =
      1 - (quenchedPathMeasure q M n).real {p | (p.exit.1 : ℝ) ≤ (t : ℝ)} := by
  have hcompl :
      ({p : UpRightPath M n | (p.exit.1 : ℝ) ≤ (t : ℝ)})ᶜ =
        {p : UpRightPath M n | t + 1 ≤ p.exit.1} := by
    ext p
    change ¬ ((p.exit.1 : ℝ) ≤ (t : ℝ)) ↔ t + 1 ≤ p.exit.1
    rw [Nat.cast_le]
    omega
  have hsum := probReal_compl_add (quenchedPathMeasure q M n)
    (MeasurableSet.of_discrete (s := {p : UpRightPath M n | (p.exit.1 : ℝ) ≤ (t : ℝ)}))
  rw [hcompl] at hsum
  linarith

private theorem integral_diniPathMeasure_exit_shift' (hD : D.MonotoneOnGaps) (s : ℝ)
    (hsμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hsν : Integrable (fun y => Real.exp (-s * y)) ν)
    {m h : ℕ} (n : ℕ) (hh : h ≤ m) :
    (∫ ω, (D.diniPathMeasure hD s (-s) ω m n).real {p | h + 1 ≤ p.exit.1}
      ∂uniformInputMeasure) =
    (∫ ω, (D.diniPathMeasure hD s (-s) ω (m - h) n).real {p | 1 ≤ p.exit.1}
      ∂uniformInputMeasure) := by
  let k := m - h
  have htr := (dini_exit_translation (D := D) hD s hsμ hsν h 0 k n (le_rfl : (0 : ℝ) ≤ 0)).1
  have hint_eq := htr.integral_eq
  have hhk : h + k = m := Nat.add_sub_of_le hh
  simp only [add_zero] at hint_eq
  rw [hhk] at hint_eq
  have hl :
      (∫ ω, (D.diniPathMeasure hD s (-s) ω m n).real {p | h + 1 ≤ p.exit.1}
        ∂uniformInputMeasure) =
      1 - ∫ ω, (D.diniPathMeasure hD s (-s) ω m n).real {p | (p.exit.1 : ℝ) ≤ (h : ℝ)}
        ∂uniformInputMeasure := by
    simp_rw [quenchedPathMeasure_exit_fst_compl' _ m n h]
    rw [integral_sub (integrable_const 1)
      (D.integrable_diniPathMeasure_real hD s (-s) m n _)]
    simp
  have hr :
      (∫ ω, (D.diniPathMeasure hD s (-s) ω k n).real {p | 1 ≤ p.exit.1}
        ∂uniformInputMeasure) =
      1 - ∫ ω, (D.diniPathMeasure hD s (-s) ω k n).real {p | (p.exit.1 : ℝ) ≤ 0}
        ∂uniformInputMeasure := by
    have hc : ∀ ω, (D.diniPathMeasure hD s (-s) ω k n).real {p | 1 ≤ p.exit.1} =
        1 - (D.diniPathMeasure hD s (-s) ω k n).real {p | (p.exit.1 : ℝ) ≤ 0} := fun ω => by
      simpa using quenchedPathMeasure_exit_fst_compl' (D.diniTransitionField hD s (-s) ω) k n 0
    simp_rw [hc]
    rw [integral_sub (integrable_const 1)
      (D.integrable_diniPathMeasure_real hD s (-s) k n _)]
    simp
  rw [hl, hr, hint_eq]

private theorem tilted_inputDomain_of_Ioo_pc {ω : InputSite → ℝ} (hω : ∀ p, ω p ∈ Ioo (0 : ℝ) 1)
    {a b : ℝ} (ha : Integrable (fun x => Real.exp (a * x)) μ)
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

private theorem measurable_boundaryQuantileEnv_pc (α β : Measure ℝ) :
    Measurable (boundaryQuantileEnvironment α β) := by
  refine Measurable.of_eval fun s => ?_
  cases s with
  | bottom i => exact (measurable_lowerQuantile α).comp (measurable_pi_apply (InputSite.bottom i))
  | left j => exact (measurable_lowerQuantile β).comp (measurable_pi_apply (InputSite.left j))
  | bulk i j => exact measurable_pi_apply (InputSite.bulk i j)

private theorem diniPathMeasure_tilt_step_pc {γ : ℝ} (hPC : D.PolymerConvexWith γ)
    {ω : InputSite → ℝ} (hω : ∀ p, ω p ∈ Ioo (0 : ℝ) 1)
    {s ε : ℝ} (k n : ℕ) (hε_nn : 0 ≤ ε)
    (hsμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hsν : Integrable (fun y => Real.exp (-s * y)) ν)
    (hseμ : Integrable (fun x => Real.exp ((s + ε) * x)) μ) :
    (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω k n).real {p | 1 ≤ p.exit.1} ≤
      (D.diniPathMeasure hPC.monotoneOnGaps (s + ε) (-s) ω k n).real {p | 1 ≤ p.exit.1} := by
  have hC : D.ConvexOnGaps := hPC.polymerConvexOnGaps.convexOnGaps
  have hm_eq : hC.monotoneOnGaps = hPC.monotoneOnGaps := Subsingleton.elim _ _
  cases hm_eq
  have hp := diniTransitionField_le_of_tilts (D := D) hC hω
    (by linarith : s ≤ s + ε) (le_rfl : -s ≤ -s) hsμ hsν hseμ hsν
  have hord := (quenched_exit_tail_order hp k n 1).1
  have hcast_set :
      ({p : UpRightPath k n | (1 : ℝ) ≤ (p.exit.1 : ℝ)} : Set (UpRightPath k n)) =
        {p | 1 ≤ p.exit.1} := by
    ext p
    simp only [mem_ofPred_eq]
    exact_mod_cast Iff.rfl
  simpa only [hcast_set] using hord

private theorem boundaryQuantileEnv_bulk_pc (α β : Measure ℝ) (ω : InputSite → ℝ) (i j : ℕ) :
    boundaryQuantileEnvironment α β ω (.bulk i j) = ω (.bulk i j) := rfl

private theorem diniPathMeasure_exact_barrier_step {γ : ℝ} (hPC : D.PolymerConvexWith γ)
    {ω : InputSite → ℝ} (hω : ∀ p, ω p ∈ Ioo (0 : ℝ) 1)
    {s ε : ℝ} (k n : ℕ)
    (hr_mem : ε / 2 ∈ Ioc 0 γ)
    (hsν : Integrable (fun y => Real.exp (-s * y)) ν)
    (hseμ : Integrable (fun x => Real.exp ((s + ε) * x)) μ)
    (hns2eν : Integrable (fun y => Real.exp ((-s - 2 * ε) * y)) ν) :
    (D.diniPathMeasure hPC.monotoneOnGaps (s + ε) (-s) ω k n).real {p | 1 ≤ p.exit.1} ≤
      Real.exp ((ε / 2) *
        (D.coupledHeight (s + ε) (-s - 2 * ε) ω k n - D.coupledHeight (s + ε) (-s) ω k n)) := by
  have hbar := D.exponential_boundary_comparison_horizontal hPC
    (tilted_inputDomain_of_Ioo_pc hω hseμ hsν)
    (tilted_inputDomain_of_Ioo_pc hω hseμ hns2eν)
    (fun i j => (boundaryQuantileEnv_bulk_pc _ _ ω i j).trans
      (boundaryQuantileEnv_bulk_pc _ _ ω i j).symm)
    k n hr_mem
    (fun i _ _ => by
      have hz := (D.coupledHeight_zero_right (s + ε) (-s) (-s - 2 * ε) ω i).le
      have h1 : D.coupledHeight (s + ε) (-s) ω i 0 =
        D.inputHeight (boundaryQuantileEnvironment
          (μ.tilted (fun x => (s + ε) * x)) (ν.tilted (fun y => -s * y)) ω) i 0 := rfl
      have h2 : D.coupledHeight (s + ε) (-s - 2 * ε) ω i 0 =
        D.inputHeight (boundaryQuantileEnvironment
          (μ.tilted (fun x => (s + ε) * x)) (ν.tilted (fun y => (-s - 2 * ε) * y)) ω) i 0 := rfl
      rwa [h1, h2] at hz)
  have htf :
      D.diniTransitionField hPC.monotoneOnGaps (s + ε) (-s) ω =
        D.transitionField (D.diniRoute hPC.monotoneOnGaps)
          (boundaryQuantileEnvironment
            (μ.tilted (fun x => (s + ε) * x)) (ν.tilted (fun y => -s * y)) ω) := rfl
  have hlhs :
      (D.diniPathMeasure hPC.monotoneOnGaps (s + ε) (-s) ω k n).real {p | 1 ≤ p.exit.1} =
        (quenchedPathMeasure
          (D.transitionField (D.diniRoute hPC.monotoneOnGaps)
            (boundaryQuantileEnvironment
              (μ.tilted (fun x => (s + ε) * x)) (ν.tilted (fun y => -s * y)) ω)) k n).real
          {p | 1 ≤ p.exit.1} :=
    congrArg (fun q => (quenchedPathMeasure q k n).real _) htf
  have hH1 :
      D.inputHeight
        (boundaryQuantileEnvironment
          (μ.tilted (fun x => (s + ε) * x)) (ν.tilted (fun y => (-s - 2 * ε) * y)) ω) k n =
      D.coupledHeight (s + ε) (-s - 2 * ε) ω k n := rfl
  have hH2 :
      D.inputHeight
        (boundaryQuantileEnvironment
          (μ.tilted (fun x => (s + ε) * x)) (ν.tilted (fun y => -s * y)) ω) k n =
      D.coupledHeight (s + ε) (-s) ω k n := rfl
  rw [hH1, hH2] at hbar
  exact hlhs.trans_le hbar

/-- Exact `PC` one-point annealed horizontal exit tail bound (`eq:tails-one-point`):
for `[u, v] ⊆ stationaryTiltDomain μ ν`, `0 < ε ≤ 2 γ`, `u ≤ s`, and `s + 2ε ≤ v`,
`𝔼[Q^{(s,-s)}_{k,n}(τ_X ≥ 1)] ≤ exp(Λ_{k,n,s}(ε))`. -/
theorem exact_exit_one_point_le
    {γ : ℝ} (hPC : D.PolymerConvexWith γ)
    {u v s ε : ℝ} (hJ : Icc u v ⊆ stationaryTiltDomain μ ν)
    (hε_pos : 0 < ε) (hε_γ : ε ≤ 2 * γ)
    (hus : u ≤ s) (hsv : s + 2 * ε ≤ v) (k n : ℕ) :
    (∫ ω, (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω k n).real {p | 1 ≤ p.exit.1}
      ∂uniformInputMeasure) ≤
      Real.exp (exitCGFLambda μ ν k n s ε) := by
  have hmem (t : ℝ) (ht : t ∈ Icc u v) :
      Integrable (fun x => Real.exp (t * x)) μ ∧
        Integrable (fun y => Real.exp (-t * y)) ν := by
    obtain ⟨h1, h2⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ ht)
    exact ⟨interior_subset (s := integrableExpSet id μ) h1,
      interior_subset (s := integrableExpSet id ν) h2⟩
  obtain ⟨hμ_s, hν_ns⟩ := hmem s ⟨hus, by linarith⟩
  obtain ⟨hμ_se, hν_nse⟩ := hmem (s + ε) ⟨by linarith, by linarith⟩
  obtain ⟨hμ_s2e_raw, hν_ns2e_raw⟩ := hmem (s + 2 * ε) ⟨by linarith, hsv⟩
  have hμ_s2e : Integrable (fun x => Real.exp ((-(-s - 2 * ε)) * x)) μ := by
    simpa only [show -(-s - 2 * ε) = s + 2 * ε by ring] using hμ_s2e_raw
  have hμ_ns : Integrable (fun x => Real.exp ((-(-s)) * x)) μ := by
    simpa only [neg_neg] using hμ_s
  have hν_ns2e : Integrable (fun y => Real.exp ((-s - 2 * ε) * y)) ν := by
    simpa only [show -(s + 2 * ε) = -s - 2 * ε by ring] using hν_ns2e_raw
  have hae : ∀ᵐ ω ∂uniformInputMeasure,
      (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω k n).real {p | 1 ≤ p.exit.1} ≤
        Real.exp ((ε / 2) *
          (D.coupledHeight (s + ε) (-s - 2 * ε) ω k n - D.coupledHeight (s + ε) (-s) ω k n)) := by
    filter_upwards [ae_inputLevels] with ω hω
    exact (D.diniPathMeasure_tilt_step_pc hPC hω k n hε_pos.le hμ_s hν_ns hμ_se).trans
      (D.diniPathMeasure_exact_barrier_step hPC hω k n ⟨by positivity, by linarith⟩
        hν_ns hμ_se hν_ns2e)
  have hrains₁ := D.rains_ejs_commonUniform k n (s + ε) (-s - 2 * ε)
    hμ_se hν_ns2e hμ_s2e hν_nse
  have hrains₂ := D.rains_ejs_commonUniform k n (s + ε) (-s)
    hμ_se hν_ns hμ_ns hν_nse
  rw [show -((s + ε) + (-s - 2 * ε)) = ε by ring] at hrains₁
  rw [show -((s + ε) + (-s)) = -ε by ring] at hrains₂
  let f : (InputSite → ℝ) → ℝ :=
    fun ω => Real.exp ((ε / 2) * D.coupledHeight (s + ε) (-s - 2 * ε) ω k n)
  let g : (InputSite → ℝ) → ℝ :=
    fun ω => Real.exp (-(ε / 2) * D.coupledHeight (s + ε) (-s) ω k n)
  have hf_sq : (fun ω => (f ω) ^ 2) =
      fun ω => Real.exp (ε * D.coupledHeight (s + ε) (-s - 2 * ε) ω k n) := by
    funext ω; dsimp [f]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hg_sq : (fun ω => (g ω) ^ 2) =
      fun ω => Real.exp (-ε * D.coupledHeight (s + ε) (-s) ω k n) := by
    funext ω; dsimp [g]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hf2_int : Integrable (fun ω => (f ω) ^ 2) uniformInputMeasure := by
    rw [hf_sq]; by_contra hn; rw [integral_undef hn] at hrains₁; exact (Real.exp_ne_zero _) hrains₁.symm
  have hg2_int : Integrable (fun ω => (g ω) ^ 2) uniformInputMeasure := by
    rw [hg_sq]; by_contra hn; rw [integral_undef hn] at hrains₂; exact (Real.exp_ne_zero _) hrains₂.symm
  have hf_meas : Measurable f :=
    Real.measurable_exp.comp (measurable_const.mul (D.measurable_coupledHeight _ _ k n))
  have hg_meas : Measurable g :=
    Real.measurable_exp.comp (measurable_const.mul (D.measurable_coupledHeight _ _ k n))
  have hA_pos : 0 < ∫ ω, (f ω) ^ 2 ∂uniformInputMeasure := by rw [hf_sq, hrains₁]; exact Real.exp_pos _
  have hB_pos : 0 < ∫ ω, (g ω) ^ 2 ∂uniformInputMeasure := by rw [hg_sq, hrains₂]; exact Real.exp_pos _
  obtain ⟨hint_fg, hcs⟩ := integrable_and_integral_mul_le_sqrt_nonneg hf_meas hg_meas
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    hf2_int hg2_int hA_pos hB_pos
  have hfg : (fun ω => f ω * g ω) =
      fun ω => Real.exp ((ε / 2) *
        (D.coupledHeight (s + ε) (-s - 2 * ε) ω k n - D.coupledHeight (s + ε) (-s) ω k n)) := by
    funext ω; dsimp [f, g]; rw [← Real.exp_add]; congr 1; ring
  rw [hfg] at hint_fg hcs
  have hmono := integral_mono_ae
    (D.integrable_diniPathMeasure_real hPC.monotoneOnGaps s (-s) k n _) hint_fg hae
  refine (hmono.trans hcs).trans_eq ?_
  rw [hf_sq, hg_sq, hrains₁, hrains₂, ← Real.exp_add]
  have hexp_eq :
      (k : ℝ) * (cgf id μ (-(-s - 2 * ε)) - cgf id μ (s + ε)) +
        (n : ℝ) * (cgf id ν (-(s + ε)) - cgf id ν (-s - 2 * ε)) +
      ((k : ℝ) * (cgf id μ (- -s) - cgf id μ (s + ε)) +
        (n : ℝ) * (cgf id ν (-(s + ε)) - cgf id ν (-s))) =
      2 * exitCGFLambda μ ν k n s ε := by
    rw [exitCGFLambda_eq, show -(-s - 2 * ε) = s + 2 * ε by ring,
      show -(s + ε) = -s - ε by ring, show - -s = s by ring]
    ring
  rw [hexp_eq, show (2 : ℝ) * exitCGFLambda μ ν k n s ε =
    exitCGFLambda μ ν k n s ε + exitCGFLambda μ ν k n s ε by ring,
    Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]

/-- Uniform cubic annealed horizontal exit tail estimate under `PC` on any compact base-tilt
interval `[s_lo, s_hi]` with interior margin `δ > 0` (`eq:tails-cubic-exit`, `eq:xbound`). -/
theorem exact_exit_cubic_tail_le_of_Icc
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hPC : D.PolymerConvexOnGaps)
    {s_lo s_hi δ C₀ : ℝ} (hslo_hi : s_lo ≤ s_hi) (hδ : 0 < δ) (hC₀ : 0 < C₀)
    (hJ : Icc (s_lo - 2 * δ) (s_hi + 2 * δ) ⊆ stationaryTiltDomain μ ν) :
    ∃ c_tail > 0,
      ∀ {s : ℝ}, s ∈ Icc s_lo s_hi →
      ∀ {N : ℝ}, 1 ≤ N →
      ∀ {m n : ℕ}, max (m : ℝ) (n : ℝ) ≤ C₀ * N →
      ∀ (l : ℕ),
        let vx := iteratedDeriv 2 (cgf id μ) s
        let ds := cgfImbalance μ ν s m n / vx
        let h₀ := Nat.floor (max ds 0) + 1
        (∫ ω, (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n).real
          {p | (h₀ + l) + 1 ≤ p.exit.1} ∂uniformInputMeasure) ≤
          Real.exp (-c_tail * ((l : ℝ) / N ^ (2 / 3 : ℝ)) ^ 3) := by
  have hPC_copy := hPC
  rcases hPC_copy with ⟨γ, hPC'⟩
  have hM_eq : hPC.monotoneOnGaps = hPC'.monotoneOnGaps := Subsingleton.elim _ _
  have hsub_base : Icc s_lo s_hi ⊆ Icc (s_lo - 2 * δ) (s_hi + 2 * δ) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcont_μ2 : ContinuousOn (iteratedDeriv 2 (cgf id μ)) (Icc s_lo s_hi) := fun s hs =>
    (analyticOnNhd_iteratedDeriv_cgf id μ 2 s
      ((mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ (hsub_base hs))).1)).continuousAt.continuousWithinAt
  have hcont_ν2 : ContinuousOn (fun s => iteratedDeriv 2 (cgf id ν) (-s)) (Icc s_lo s_hi) := by
    intro s hs
    have hc := (analyticOnNhd_iteratedDeriv_cgf id ν 2 (-s)
      ((mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ (hsub_base hs))).2)).continuousAt
    exact (hc.comp continuous_neg.continuousAt).continuousWithinAt
  obtain ⟨s_min, hs_min_mem, hs_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨s_lo, le_rfl, hslo_hi⟩ hcont_μ2
  let vmin : ℝ := iteratedDeriv 2 (cgf id μ) s_min
  have hvmin_pos : 0 < vmin := iteratedDeriv_two_cgf_pos_of_nonDirac hnμ
    ((mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ (hsub_base hs_min_mem))).1)
  have hvmin_le : ∀ s ∈ Icc s_lo s_hi, vmin ≤ iteratedDeriv 2 (cgf id μ) s :=
    fun s hs => isMinOn_iff.mp hs_min s hs
  obtain ⟨s_max, _, hs_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨s_lo, le_rfl, hslo_hi⟩ hcont_ν2
  let vmax_ν : ℝ := max 1 (iteratedDeriv 2 (cgf id ν) (-s_max))
  have hvmax_pos : 0 < vmax_ν := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hvmax_ge : ∀ s ∈ Icc s_lo s_hi, iteratedDeriv 2 (cgf id ν) (-s) ≤ vmax_ν :=
    fun s hs => (isMaxOn_iff.mp hs_max s hs).trans (le_max_right _ _)
  obtain ⟨C_lam, hC_lam_pos, hlam⟩ := exists_exitCGFLambda_upper_bound_of_subset hC₀ hJ
  let ε₀ : ℝ := min δ (2 * γ)
  have hε₀_pos : 0 < ε₀ := lt_min hδ (mul_pos (by norm_num) hPC'.pos)
  let C₁ : ℝ := C₀ * vmax_ν / vmin
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  let η : ℝ := min (ε₀ / C₁) (vmin / (4 * C_lam))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  let c_tail : ℝ := (vmin / 4) * η ^ 2
  have hc_tail_pos : 0 < c_tail := by dsimp [c_tail]; positivity
  refine ⟨c_tail, hc_tail_pos, ?_⟩
  intro s hs N hN m n hmax l vx ds h₀
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  have hvx_ge : vmin ≤ vx := hvmin_le s hs
  have hvx_pos : 0 < vx := hvmin_pos.trans_le hvx_ge
  have hm_le : (m : ℝ) ≤ C₀ * N := (le_max_left (m : ℝ) (n : ℝ)).trans hmax
  have hn_le : (n : ℝ) ≤ C₀ * N := (le_max_right (m : ℝ) (n : ℝ)).trans hmax
  let h : ℕ := h₀ + l
  by_cases hhm : h < m
  · obtain ⟨hsμ_i, hsν_i⟩ :=
      mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ (hsub_base hs))
    have hsμ : Integrable (fun x => Real.exp (s * x)) μ :=
      interior_subset (s := integrableExpSet id μ) hsμ_i
    have hsν : Integrable (fun y => Real.exp (-s * y)) ν :=
      interior_subset (s := integrableExpSet id ν) hsν_i
    have hQ_eq :
        (fun ω => (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n).real
          {p | h + 1 ≤ p.exit.1}) =
        (fun ω => (D.diniPathMeasure hPC'.monotoneOnGaps s (-s) ω m n).real
          {p | h + 1 ≤ p.exit.1}) := by
      funext ω
      exact congrArg (fun hD => (D.diniPathMeasure hD s (-s) ω m n).real _) hM_eq
    rw [hQ_eq, D.integral_diniPathMeasure_exit_shift' hPC'.monotoneOnGaps s hsμ hsν n hhm.le]
    let w : ℝ := (h : ℝ) - ds
    have hh₀_gt : max ds 0 < (h₀ : ℝ) := by
      dsimp [h₀]; push_cast; exact Nat.lt_floor_add_one (max ds 0)
    have hds_le_max : ds ≤ max ds 0 := le_max_left _ _
    have hw_gt_l : (l : ℝ) < w := by
      dsimp [w, h]; push_cast; linarith
    have hw_pos : 0 < w := (Nat.cast_nonneg l).trans_lt hw_gt_l
    have hw_le_C₁N : w ≤ C₁ * N := by
      have hds_eq : ds = (m : ℝ) - (n : ℝ) * (iteratedDeriv 2 (cgf id ν) (-s) / vx) := by
        change ((m : ℝ) * vx - (n : ℝ) * iteratedDeriv 2 (cgf id ν) (-s)) / vx = _
        rw [sub_div, mul_div_cancel_right₀ _ hvx_pos.ne', mul_div_assoc]
      have hhm_cast : (h : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hhm
      have hvy_nn : 0 ≤ iteratedDeriv 2 (cgf id ν) (-s) := by
        rw [← variance_tilted_mul hsν_i]
        exact variance_nonneg _ _
      have hquot_le : iteratedDeriv 2 (cgf id ν) (-s) / vx ≤ vmax_ν / vmin := by
        calc
          iteratedDeriv 2 (cgf id ν) (-s) / vx
            ≤ vmax_ν / vx := div_le_div_of_nonneg_right (hvmax_ge s hs) hvx_pos.le
          _ ≤ vmax_ν / vmin := div_le_div_of_nonneg_left hvmax_pos.le hvmin_pos hvx_ge
      calc
        w = (h : ℝ) - (m : ℝ) + (n : ℝ) * (iteratedDeriv 2 (cgf id ν) (-s) / vx) := by
            dsimp [w]; rw [hds_eq]; ring
        _ ≤ (n : ℝ) * (iteratedDeriv 2 (cgf id ν) (-s) / vx) := by linarith
        _ ≤ (C₀ * N) * (vmax_ν / vmin) :=
            mul_le_mul hn_le hquot_le (div_nonneg hvy_nn hvx_pos.le) (by positivity)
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
    have hus : s_lo - 2 * δ ≤ s := by linarith [hs.1]
    have hsv : s + 2 * ε ≤ s_hi + 2 * δ := by linarith [hs.2]
    have hone := D.exact_exit_one_point_le hPC' hJ hε_pos hε_γ hus hsv (m - h) n
    have hkm_le : ((m - h : ℕ) : ℝ) ≤ C₀ * N :=
      (Nat.cast_le.mpr (Nat.sub_le m h)).trans hm_le
    have hcub := hlam (N := N) (s := s) (ε := ε) (k := m - h) (n := n)
      hε_pos.le hus hsv hkm_le hn_le
    refine (hone.trans (Real.exp_le_exp.mpr hcub)).trans (Real.exp_le_exp.mpr ?_)
    have hΔ_sub : cgfImbalance μ ν s (m - h) n = -vx * w := by
      rw [cgfImbalance_sub_left μ ν s n hhm.le]
      have hvx_ds : vx * ds = cgfImbalance μ ν s m n := mul_div_cancel₀ _ hvx_pos.ne'
      change cgfImbalance μ ν s m n - (h : ℝ) * vx = -vx * ((h : ℝ) - ds)
      linarith
    have hwε2_nn : 0 ≤ w * ε ^ 2 := mul_nonneg hw_pos.le (sq_nonneg ε)
    have hquad_le : (1 / 2) * cgfImbalance μ ν s (m - h) n * ε ^ 2 ≤ -(vmin / 2) * w * ε ^ 2 := by
      rw [hΔ_sub]
      have : vmin * (w * ε ^ 2) ≤ vx * (w * ε ^ 2) :=
        mul_le_mul_of_nonneg_right hvx_ge hwε2_nn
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
  · have hm_le_h : m ≤ h := not_lt.mp hhm
    have hempty : ({p : UpRightPath m n | h + 1 ≤ p.exit.1} : Set (UpRightPath m n)) = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hge
      have hle := exit_fst_le p
      omega
    simp only [h, hempty, measureReal_empty, integral_zero]
    exact (Real.exp_pos _).le

/-- Uniform annealed exponential-moment estimate for `τ_X` under `PC` on any compact base-tilt
interval `[s_lo, s_hi]` with interior margin `δ > 0` inside `stationaryTiltDomain μ ν`
(`lem:tails-exit`, `eq:tails-exit-mgf`). Notice `[s_lo, s_hi]` need not contain `0`. -/
theorem exact_exit_mgf_le_of_Icc
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hPC : D.PolymerConvexOnGaps)
    {s_lo s_hi δ C₀ : ℝ} (hslo_hi : s_lo ≤ s_hi) (hδ : 0 < δ) (hC₀ : 0 < C₀)
    (hJ : Icc (s_lo - 2 * δ) (s_hi + 2 * δ) ⊆ stationaryTiltDomain μ ν) :
    ∃ C > 0,
      ∀ {s : ℝ}, s ∈ Icc s_lo s_hi →
      ∀ {N : ℝ}, 1 ≤ N →
      ∀ {m n : ℕ}, max (m : ℝ) (n : ℝ) ≤ C₀ * N →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
        let vx := iteratedDeriv 2 (cgf id μ) s
        let ds := cgfImbalance μ ν s m n / vx
        Integrable
            (fun ω => ∫ p, Real.exp (t * (p.exit.1 : ℝ))
              ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
            uniformInputMeasure ∧
          (∫ ω, ∫ p, Real.exp (t * (p.exit.1 : ℝ))
              ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure) ≤
            C * Real.exp (C * N * t ^ (3 / 2 : ℝ) + t * max ds 0) := by
  obtain ⟨c_tail, hc_tail_pos, htail⟩ :=
    D.exact_exit_cubic_tail_le_of_Icc hnμ hPC hslo_hi hδ hC₀ hJ
  let K_sum : ℝ := 4 / c_tail + 3
  have hK_sum_pos : 0 < K_sum := by dsimp [K_sum]; positivity
  let C_Y : ℝ := Real.sqrt (2 / c_tail)
  let C_out : ℝ := max (Real.exp 2 * (1 + 2 * K_sum)) (C_Y + 1)
  have hC_out_pos : 0 < C_out :=
    lt_of_lt_of_le (by positivity : 0 < Real.exp 2 * (1 + 2 * K_sum)) (le_max_left _ _)
  refine ⟨C_out, hC_out_pos, ?_⟩
  intro s hs N hN m n hmax t ht0 ht1 vx ds
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  have hmeas_q : Measurable
      (fun ω => ∫ p, Real.exp (t * (p.exit.1 : ℝ))
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n) :=
    (measurable_integral_quenchedPathMeasure
      (fun p : UpRightPath m n => Real.exp (t * (p.exit.1 : ℝ)))).comp
      ((D.measurable_transitionField (measurable_diniRoute hPC.monotoneOnGaps)).comp
        (measurable_boundaryQuantileEnv_pc _ _))
  have hint_q : Integrable
      (fun ω => ∫ p, Real.exp (t * (p.exit.1 : ℝ))
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
      uniformInputMeasure := by
    refine (integrable_const (Real.exp (t * (m : ℝ)))).mono'
      hmeas_q.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have hnn : 0 ≤ ∫ p, Real.exp (t * (p.exit.1 : ℝ))
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    have hbd : ∫ p, Real.exp (t * (p.exit.1 : ℝ))
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ≤ Real.exp (t * (m : ℝ)) := by
      have hm := integral_mono (μ := D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
        Integrable.of_finite Integrable.of_finite
        (fun p : UpRightPath m n => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (exit_fst_le p)) ht0))
      simpa only [integral_const, probReal_univ, one_smul] using hm
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hbd
  refine ⟨hint_q, ?_⟩
  let h₀ : ℕ := Nat.floor (max ds 0) + 1
  have htail_cubic (l : ℕ) :
      (∫ ω, (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n).real
        {p | (h₀ + l) + 1 ≤ p.exit.1} ∂uniformInputMeasure) ≤
        Real.exp (-c_tail * ((l : ℝ) / N ^ (2 / 3 : ℝ)) ^ 3) :=
    htail hs hN hmax l
  let a_step : ℕ → ℝ := fun j => Real.exp (t * ((j : ℝ) + 1)) - Real.exp (t * (j : ℝ))
  have hquenched_sum (ω : InputSite → ℝ) :
      (∫ p, Real.exp (t * (p.exit.1 : ℝ))
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n) =
        1 + ∑ j ∈ Finset.range m,
          (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n).real {p | j + 1 ≤ p.exit.1} *
            a_step j := by
    have hpt (p : UpRightPath m n) :
        Real.exp (t * (p.exit.1 : ℝ)) = 1 + ∑ j ∈ Finset.range p.exit.1, a_step j :=
      exp_nat_eq_one_add_sum t p.exit.1
    simp_rw [hpt]
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_const, probReal_univ, one_smul,
      integral_through_exit_eq_sum _ (fun p : UpRightPath m n => p.exit.1) exit_fst_le a_step]
    congr 1
  simp_rw [hquenched_sum]
  have hsum_int : Integrable
      (fun ω => ∑ j ∈ Finset.range m,
        (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n).real {p | j + 1 ≤ p.exit.1} * a_step j)
      uniformInputMeasure :=
    integrable_finsetSum _ fun j _ =>
      (D.integrable_diniPathMeasure_real hPC.monotoneOnGaps s (-s) m n _).mul_const (a_step j)
  rw [integral_add (integrable_const 1) hsum_int, integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun j _ =>
      (D.integrable_diniPathMeasure_real hPC.monotoneOnGaps s (-s) m n _).mul_const (a_step j))]
  simp_rw [integral_mul_const]
  let T : ℕ → ℝ := fun j =>
    (∫ ω, (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n).real {p | j + 1 ≤ p.exit.1}
      ∂uniformInputMeasure) * a_step j
  have hT_nn (j : ℕ) : 0 ≤ T j :=
    mul_nonneg (integral_nonneg fun _ => measureReal_nonneg) (exp_step_le_mul_exp ht0 j).1
  have hpad : ∑ j ∈ Finset.range m, T j ≤ ∑ j ∈ Finset.range (h₀ + m), T j :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_add_left m h₀)) (fun j _ _ => hT_nn j)
  rw [Finset.sum_range_add] at hpad
  have hh₀_le : (h₀ : ℝ) ≤ max ds 0 + 1 := by
    have hf := Nat.floor_le (le_max_right ds 0)
    dsimp [h₀]; push_cast; linarith
  have hprefix : 1 + ∑ j ∈ Finset.range h₀, T j ≤ Real.exp 1 * Real.exp (t * max ds 0) := by
    have h1 : ∀ j, T j ≤ a_step j := fun j => by
      have hprob_le :
          (∫ ω, (D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n).real {p | j + 1 ≤ p.exit.1}
            ∂uniformInputMeasure) ≤ 1 := by
        have hm := integral_mono
          (D.integrable_diniPathMeasure_real hPC.monotoneOnGaps s (-s) m n {p | j + 1 ≤ p.exit.1})
          (integrable_const (1 : ℝ))
          (fun ω => (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
        simpa using hm
      calc
        T j ≤ 1 * a_step j := mul_le_mul_of_nonneg_right hprob_le (exp_step_le_mul_exp ht0 j).1
        _ = a_step j := one_mul _
    have htele : 1 + ∑ j ∈ Finset.range h₀, T j ≤ Real.exp (t * (h₀ : ℝ)) := by
      rw [exp_nat_eq_one_add_sum t h₀]
      have hsum_le := Finset.sum_le_sum (s := Finset.range h₀) fun j _ => h1 j
      linarith
    calc
      1 + ∑ j ∈ Finset.range h₀, T j ≤ Real.exp (t * (h₀ : ℝ)) := htele
      _ ≤ Real.exp (1 + t * max ds 0) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left hh₀_le ht0
          linarith
      _ = Real.exp 1 * Real.exp (t * max ds 0) := Real.exp_add 1 _
  let s_t : ℝ := t * N ^ (2 / 3 : ℝ)
  have hs_t_nn : 0 ≤ s_t := by dsimp [s_t]; positivity
  have hs_t_32 : s_t ^ (3 / 2 : ℝ) = N * t ^ (3 / 2 : ℝ) := by
    dsimp [s_t]
    rw [Real.mul_rpow ht0 (by positivity), ← Real.rpow_mul hN_pos.le, mul_comm]
    norm_num
  have htail_sum :
      ∑ l ∈ Finset.range m, T (h₀ + l) ≤
        Real.exp 2 * Real.exp (t * max ds 0) *
          (K_sum * s_t * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ))) := by
    have hterm (l : ℕ) :
        T (h₀ + l) ≤
          Real.exp 2 * Real.exp (t * max ds 0) * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) *
            t * Real.exp (-(c_tail / 2) * ((l : ℝ) / N ^ (2 / 3 : ℝ)) ^ 3) := by
      have ha_bd := (exp_step_le_mul_exp ht0 (h₀ + l)).2
      have hprob_bd := htail_cubic l
      have hmul := mul_le_mul hprob_bd ha_bd (exp_step_le_mul_exp ht0 (h₀ + l)).1
        (Real.exp_pos _).le
      let u : ℝ := (l : ℝ) / N ^ (2 / 3 : ℝ)
      have hu_nn : 0 ≤ u := by dsimp [u]; positivity
      have htl : t * (l : ℝ) = s_t * u := by
        dsimp [s_t, u]
        have hN23_ne : (N ^ (2 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
        field_simp [hN23_ne]
      have hyoung := young_cubic_exponent hc_tail_pos hs_t_nn hu_nn
      rw [hs_t_32] at hyoung
      have hexp_split :
          Real.exp (-c_tail * u ^ 3) * (t * Real.exp (t * (((h₀ + l : ℕ) : ℝ) + 1))) ≤
            Real.exp 2 * Real.exp (t * max ds 0) * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) *
              t * Real.exp (-(c_tail / 2) * u ^ 3) := by
        have h1 :
            Real.exp (-c_tail * u ^ 3) * (t * Real.exp (t * (((h₀ + l : ℕ) : ℝ) + 1))) =
              t * Real.exp (t * ((h₀ : ℝ) + 1) + (s_t * u - c_tail * u ^ 3)) := by
          push_cast
          rw [← htl]
          have : Real.exp (-c_tail * u ^ 3) * (t * Real.exp (t * ((h₀ : ℝ) + (l : ℝ) + 1))) =
              t * (Real.exp (-c_tail * u ^ 3) * Real.exp (t * ((h₀ : ℝ) + (l : ℝ) + 1))) := by ring
          rw [this, ← Real.exp_add]
          congr 2
          ring
        have h2 :
            Real.exp 2 * Real.exp (t * max ds 0) * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) *
                t * Real.exp (-(c_tail / 2) * u ^ 3) =
              t * Real.exp ((2 + t * max ds 0) +
                (-(c_tail / 2) * u ^ 3 + C_Y * N * t ^ (3 / 2 : ℝ))) := by
          have : Real.exp 2 * Real.exp (t * max ds 0) * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) *
                t * Real.exp (-(c_tail / 2) * u ^ 3) =
              t * (Real.exp 2 * Real.exp (t * max ds 0) *
                Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) * Real.exp (-(c_tail / 2) * u ^ 3)) := by
            ring
          rw [this, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
        rw [h1, h2]
        apply mul_le_mul_of_nonneg_left _ ht0
        apply Real.exp_le_exp.mpr
        have hth₀ : t * ((h₀ : ℝ) + 1) ≤ 2 + t * max ds 0 := by
          have := mul_le_mul_of_nonneg_left hh₀_le ht0
          linarith
        dsimp [C_Y]
        linarith
      exact hmul.trans hexp_split
    calc
      ∑ l ∈ Finset.range m, T (h₀ + l)
        ≤ ∑ l ∈ Finset.range m,
            (Real.exp 2 * Real.exp (t * max ds 0) * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) * t) *
              Real.exp (-(c_tail / 2) * ((l : ℝ) / N ^ (2 / 3 : ℝ)) ^ 3) :=
          Finset.sum_le_sum fun l _ => hterm l
      _ = (Real.exp 2 * Real.exp (t * max ds 0) * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) * t) *
            ∑ l ∈ Finset.range m,
              Real.exp (-(c_tail / 2) * ((l : ℝ) / N ^ (2 / 3 : ℝ)) ^ 3) := by
          rw [← Finset.mul_sum]
      _ ≤ (Real.exp 2 * Real.exp (t * max ds 0) * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) * t) *
            (K_sum * N ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_cubic_le hc_tail_pos hN m) (by positivity)
      _ = Real.exp 2 * Real.exp (t * max ds 0) *
            (K_sum * s_t * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ))) := by
          dsimp [s_t]; ring
  have hs_t_absorb : s_t ≤ 1 + Real.exp (N * t ^ (3 / 2 : ℝ)) := by
    rcases le_or_gt s_t 1 with hle1 | hgt1
    · linarith [Real.exp_pos (N * t ^ (3 / 2 : ℝ))]
    · have hs_le_32 : s_t ≤ s_t ^ (3 / 2 : ℝ) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt s_t := by
          rw [Real.le_sqrt (by norm_num) hs_t_nn]; norm_num; exact hgt1.le
        have hmul : s_t * 1 ≤ s_t * Real.sqrt s_t := mul_le_mul_of_nonneg_left h1 hs_t_nn
        have hrpow : s_t * Real.sqrt s_t = s_t ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          calc
            s_t * s_t ^ (1 / 2 : ℝ) = s_t ^ (1 : ℝ) * s_t ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
            _ = s_t ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add (zero_lt_one.trans hgt1)]; norm_num
        linarith
      rw [← hs_t_32]
      have hexp : s_t ^ (3 / 2 : ℝ) ≤ Real.exp (s_t ^ (3 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (s_t ^ (3 / 2 : ℝ))]
      linarith
  have he1_le_e2 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have h1_le_expY : (1 : ℝ) ≤ Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) :=
    Real.one_le_exp (by dsimp [C_Y]; positivity)
  have h1_le_expN : (1 : ℝ) ≤ Real.exp (N * t ^ (3 / 2 : ℝ)) :=
    Real.one_le_exp (by positivity)
  have hcomb :
      1 + ∑ j ∈ Finset.range m, T j ≤
        (Real.exp 2 * (1 + 2 * K_sum)) *
          (Real.exp ((C_Y + 1) * N * t ^ (3 / 2 : ℝ)) * Real.exp (t * max ds 0)) := by
    have hsplit_exp :
        Real.exp ((C_Y + 1) * N * t ^ (3 / 2 : ℝ)) =
          Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) * Real.exp (N * t ^ (3 / 2 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit_exp]
    have hpref2 : 1 + ∑ j ∈ Finset.range h₀, T j ≤ Real.exp 2 * Real.exp (t * max ds 0) :=
      hprefix.trans (mul_le_mul_of_nonneg_right he1_le_e2 (Real.exp_pos _).le)
    have h1_le_prod :
        (1 : ℝ) ≤ Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) * Real.exp (N * t ^ (3 / 2 : ℝ)) :=
      one_le_mul_of_one_le_of_one_le h1_le_expY h1_le_expN
    have hpref_prod :
        Real.exp 2 * Real.exp (t * max ds 0) ≤
          Real.exp 2 * Real.exp (t * max ds 0) *
            (Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) * Real.exp (N * t ^ (3 / 2 : ℝ))) :=
      le_mul_of_one_le_right (by positivity) h1_le_prod
    have hKs_le :
        K_sum * s_t * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) ≤
          2 * K_sum * (Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) * Real.exp (N * t ^ (3 / 2 : ℝ))) := by
      have h1 : s_t ≤ 2 * Real.exp (N * t ^ (3 / 2 : ℝ)) := by linarith
      calc
        K_sum * s_t * Real.exp (C_Y * N * t ^ (3 / 2 : ℝ))
          ≤ K_sum * (2 * Real.exp (N * t ^ (3 / 2 : ℝ))) *
              Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 hK_sum_pos.le) (Real.exp_pos _).le
        _ = 2 * K_sum * (Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) * Real.exp (N * t ^ (3 / 2 : ℝ))) := by
            ring
    have htail_prod :
        ∑ l ∈ Finset.range m, T (h₀ + l) ≤
          Real.exp 2 * Real.exp (t * max ds 0) *
            (2 * K_sum * (Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) * Real.exp (N * t ^ (3 / 2 : ℝ)))) :=
      htail_sum.trans (mul_le_mul_of_nonneg_left hKs_le (by positivity))
    calc
      1 + ∑ j ∈ Finset.range m, T j
        ≤ (1 + ∑ j ∈ Finset.range h₀, T j) + ∑ l ∈ Finset.range m, T (h₀ + l) := by
          linarith [hpad]
      _ ≤ Real.exp 2 * Real.exp (t * max ds 0) *
            (Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) * Real.exp (N * t ^ (3 / 2 : ℝ))) +
          Real.exp 2 * Real.exp (t * max ds 0) *
            (2 * K_sum * (Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) * Real.exp (N * t ^ (3 / 2 : ℝ)))) :=
          add_le_add (hpref2.trans hpref_prod) htail_prod
      _ = (Real.exp 2 * (1 + 2 * K_sum)) *
            ((Real.exp (C_Y * N * t ^ (3 / 2 : ℝ)) * Real.exp (N * t ^ (3 / 2 : ℝ))) *
              Real.exp (t * max ds 0)) := by ring
  have hC1_le : Real.exp 2 * (1 + 2 * K_sum) ≤ C_out := le_max_left _ _
  have hC2_le : C_Y + 1 ≤ C_out := le_max_right _ _
  have hexp_C :
      Real.exp ((C_Y + 1) * N * t ^ (3 / 2 : ℝ)) * Real.exp (t * max ds 0) ≤
        Real.exp (C_out * N * t ^ (3 / 2 : ℝ) + t * max ds 0) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : (C_Y + 1) * (N * t ^ (3 / 2 : ℝ)) ≤ C_out * (N * t ^ (3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hC2_le (by positivity)
    linarith
  exact hcomb.trans (mul_le_mul hC1_le hexp_C (by positivity) hC_out_pos.le)

/-- Symmetric-interval specialization of Lemma `lem:tails-exit` (`eq:tails-exit-mgf`) on `|s| ≤ s_*`
whenever `[-2 s_*, 2 s_*] ⊆ stationaryTiltDomain μ ν`. -/
theorem exact_exit_mgf_le
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hPC : D.PolymerConvexOnGaps)
    {sstar C₀ : ℝ} (hsstar : 0 < sstar) (hC₀ : 0 < C₀)
    (hJ : Icc (-2 * sstar) (2 * sstar) ⊆ stationaryTiltDomain μ ν) :
    ∃ C > 0,
      ∀ {s : ℝ}, |s| ≤ sstar →
      ∀ {N : ℝ}, 1 ≤ N →
      ∀ {m n : ℕ}, max (m : ℝ) (n : ℝ) ≤ C₀ * N →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
        let vx := iteratedDeriv 2 (cgf id μ) s
        let ds := cgfImbalance μ ν s m n / vx
        Integrable
            (fun ω => ∫ p, Real.exp (t * (p.exit.1 : ℝ))
              ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
            uniformInputMeasure ∧
          (∫ ω, ∫ p, Real.exp (t * (p.exit.1 : ℝ))
              ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure) ≤
            C * Real.exp (C * N * t ^ (3 / 2 : ℝ) + t * max ds 0) := by
  have hJ' : Icc (-sstar - 2 * (sstar / 2)) (sstar + 2 * (sstar / 2)) ⊆
      stationaryTiltDomain μ ν := by
    intro t ht
    exact hJ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨C, hC_pos, hbd⟩ := D.exact_exit_mgf_le_of_Icc hnμ hPC
    (by linarith : -sstar ≤ sstar) (by positivity : 0 < sstar / 2) hC₀ hJ'
  refine ⟨C, hC_pos, ?_⟩
  intro s hs N hN m n hmax t ht0 ht1
  exact hbd (abs_le.mp hs) hN hmax ht0 ht1

/-- Direct manuscript version of Lemma `lem:tails-exit` (`eq:tails-exit-mgf`) discharging `s_* > 0`
from `0 ∈ int(𝒟(μ) ∩ 𝒟(ν))` (`eq:0in_interior`). -/
theorem exact_exit_mgf_le_of_zero_mem
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hPC : D.PolymerConvexOnGaps)
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν))
    {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ sstar > 0, ∃ C > 0,
      ∀ {s : ℝ}, |s| ≤ sstar →
      ∀ {N : ℝ}, 1 ≤ N →
      ∀ {m n : ℕ}, max (m : ℝ) (n : ℝ) ≤ C₀ * N →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
        let vx := iteratedDeriv 2 (cgf id μ) s
        let ds := cgfImbalance μ ν s m n / vx
        Integrable
            (fun ω => ∫ p, Real.exp (t * (p.exit.1 : ℝ))
              ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
            uniformInputMeasure ∧
          (∫ ω, ∫ p, Real.exp (t * (p.exit.1 : ℝ))
              ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure) ≤
            C * Real.exp (C * N * t ^ (3 / 2 : ℝ) + t * max ds 0) := by
  obtain ⟨sstar, hsstar, hJ4⟩ := exists_Icc_subset_stationaryTiltDomain hdom
  have hJ2 : Icc (-2 * sstar) (2 * sstar) ⊆ stationaryTiltDomain μ ν := fun t ht =>
    hJ4 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨C, hC_pos, hbd⟩ := D.exact_exit_mgf_le hnμ hPC hsstar hC₀ hJ2
  exact ⟨sstar, hsstar, C, hC_pos, hbd⟩

/-- Uniform annealed fourth horizontal exit-moment estimate on any compact base-tilt interval
`[s_lo, s_hi]` with interior margin `δ > 0` inside `stationaryTiltDomain μ ν` (`eq:tauX4` in
`bf:lem:stationary-input`): whenever `|Δ_s(m, n)| ≤ A (m + n)^{2/3}`, we have
`𝔼[𝔼_{Q^{(s,-s)}_{m,n}}[τ_X^4]] ≤ C (m + n)^{8/3}` for all `m, n : ℕ` (including `(0, 0)` and both
axes). Notice `[s_lo, s_hi]` need not contain `0`. -/
theorem exact_exit_fourth_moment_le_of_Icc
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hPC : D.PolymerConvexOnGaps)
    {s_lo s_hi δ A : ℝ} (hslo_hi : s_lo ≤ s_hi) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hJ : Icc (s_lo - 2 * δ) (s_hi + 2 * δ) ⊆ stationaryTiltDomain μ ν) :
    ∃ C > 0,
      ∀ {s : ℝ}, s ∈ Icc s_lo s_hi →
      ∀ (m n : ℕ),
        |cgfImbalance μ ν s m n| ≤ A * ((m : ℝ) + (n : ℝ)) ^ (2 / 3 : ℝ) →
        Integrable
            (fun ω => ∫ p, ((p.exit.1 : ℝ) ^ 4)
              ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
            uniformInputMeasure ∧
          (∫ ω, ∫ p, ((p.exit.1 : ℝ) ^ 4)
              ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure) ≤
            C * ((m : ℝ) + (n : ℝ)) ^ (8 / 3 : ℝ) := by
  have hsub_base : Icc s_lo s_hi ⊆ Icc (s_lo - 2 * δ) (s_hi + 2 * δ) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcont_μ2 : ContinuousOn (iteratedDeriv 2 (cgf id μ)) (Icc s_lo s_hi) := fun s hs =>
    (analyticOnNhd_iteratedDeriv_cgf id μ 2 s
      ((mem_interior_integrableExpSet_of_mem_stationaryTiltDomain
        (hJ (hsub_base hs))).1)).continuousAt.continuousWithinAt
  obtain ⟨s_min, hs_min_mem, hs_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨s_lo, le_rfl, hslo_hi⟩ hcont_μ2
  let vmin : ℝ := iteratedDeriv 2 (cgf id μ) s_min
  have hvmin_pos : 0 < vmin := iteratedDeriv_two_cgf_pos_of_nonDirac hnμ
    ((mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ (hsub_base hs_min_mem))).1)
  have hvmin_le : ∀ s ∈ Icc s_lo s_hi, vmin ≤ iteratedDeriv 2 (cgf id μ) s :=
    fun s hs => isMinOn_iff.mp hs_min s hs
  obtain ⟨C₁, hC₁_pos, hmgf⟩ :=
    D.exact_exit_mgf_le_of_Icc hnμ hPC hslo_hi hδ zero_lt_one hJ
  let C_out : ℝ := 256 * C₁ * Real.exp (C₁ + A / vmin)
  have hC_out_pos : 0 < C_out := by dsimp [C_out]; positivity
  refine ⟨C_out, hC_out_pos, ?_⟩
  intro s hs m n hΔ
  have hmeas_q : Measurable
      (fun ω => ∫ p, ((p.exit.1 : ℝ) ^ 4)
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n) :=
    (measurable_integral_quenchedPathMeasure
      (fun p : UpRightPath m n => (p.exit.1 : ℝ) ^ 4)).comp
      ((D.measurable_transitionField (measurable_diniRoute hPC.monotoneOnGaps)).comp
        (measurable_boundaryQuantileEnv_pc _ _))
  have hint_q : Integrable
      (fun ω => ∫ p, ((p.exit.1 : ℝ) ^ 4)
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
      uniformInputMeasure := by
    refine (integrable_const ((m : ℝ) ^ 4)).mono'
      hmeas_q.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have hnn : 0 ≤ ∫ p, ((p.exit.1 : ℝ) ^ 4)
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n :=
      integral_nonneg fun p => by positivity
    have hbd : ∫ p, ((p.exit.1 : ℝ) ^ 4)
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ≤ (m : ℝ) ^ 4 := by
      have hm := integral_mono (μ := D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
        Integrable.of_finite Integrable.of_finite
        (fun p : UpRightPath m n => pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) p.exit.1)
          (Nat.cast_le.mpr (exit_fst_le p) : (p.exit.1 : ℝ) ≤ (m : ℝ)) 4)
      simpa only [integral_const, probReal_univ, one_smul] using hm
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hbd
  refine ⟨hint_q, ?_⟩
  by_cases hmn0 : m + n = 0
  · have hm0 : m = 0 := Nat.eq_zero_of_add_eq_zero_right hmn0
    have hn0 : n = 0 := Nat.eq_zero_of_add_eq_zero_left hmn0
    subst hm0; subst hn0
    have hzero_q (ω : InputSite → ℝ) :
        (∫ p, ((p.exit.1 : ℝ) ^ 4)
          ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω 0 0) = 0 := by
      refine integral_eq_zero_of_ae (ae_of_all _ fun p => ?_)
      have hp0 : p.exit.1 = 0 := Nat.eq_zero_of_le_zero (exit_fst_le p)
      simp [hp0]
    simp_rw [hzero_q, integral_zero]
    positivity
  · let N : ℝ := (m : ℝ) + (n : ℝ)
    have hN_ge1 : (1 : ℝ) ≤ N := by
      have h1 : (1 : ℕ) ≤ m + n := Nat.one_le_iff_ne_zero.mpr hmn0
      dsimp [N]
      exact_mod_cast h1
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
      have hN1 : N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      calc
        N * N ^ ((-2 / 3 : ℝ) * (3 / 2 : ℝ))
          = N ^ (1 : ℝ) * N ^ ((-2 / 3 : ℝ) * (3 / 2 : ℝ)) := by rw [← hN1]
        _ = 1 := by rw [← Real.rpow_add hN_pos]; norm_num
    have hvx_ge : vmin ≤ iteratedDeriv 2 (cgf id μ) s := hvmin_le s hs
    have hvx_pos : 0 < iteratedDeriv 2 (cgf id μ) s := hvmin_pos.trans_le hvx_ge
    have htds_le :
        t * max (cgfImbalance μ ν s m n / iteratedDeriv 2 (cgf id μ) s) 0 ≤ A / vmin := by
      have hmax_ds :
          max (cgfImbalance μ ν s m n / iteratedDeriv 2 (cgf id μ) s) 0 ≤
            (A / vmin) * N ^ (2 / 3 : ℝ) := by
        refine max_le ?_ (by positivity)
        calc
          cgfImbalance μ ν s m n / iteratedDeriv 2 (cgf id μ) s
            ≤ |cgfImbalance μ ν s m n| / iteratedDeriv 2 (cgf id μ) s :=
              div_le_div_of_nonneg_right (le_abs_self _) hvx_pos.le
          _ ≤ |cgfImbalance μ ν s m n| / vmin :=
              div_le_div_of_nonneg_left (abs_nonneg _) hvmin_pos hvx_ge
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
    have hexp_const :
        (∫ ω, ∫ p, Real.exp (t * (p.exit.1 : ℝ))
          ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure) ≤
          C₁ * Real.exp (C₁ + A / vmin) := by
      refine hexp_bd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁_pos.le)
      have h1 : C₁ * (N * t ^ (3 / 2 : ℝ)) = C₁ := by rw [hNt32, mul_one]
      linarith
    have hpow4_le_exp : ∀ {x : ℝ}, 0 ≤ x → x ^ 4 ≤ 256 * Real.exp x := by
      intro x hx
      have h1 : x / 4 ≤ Real.exp (x / 4) := by linarith [Real.add_one_le_exp (x / 4)]
      have h4 : (x / 4) ^ 4 ≤ (Real.exp (x / 4)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h1 4
      have hexp4 : (Real.exp (x / 4)) ^ 4 = Real.exp x := by
        rw [← Real.exp_nat_mul]
        congr 1; ring
      rw [hexp4, div_pow] at h4
      norm_num at h4
      linarith
    have hpt_ω (ω : InputSite → ℝ) :
        t ^ 4 * (∫ p, ((p.exit.1 : ℝ) ^ 4)
          ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n) ≤
        256 * ∫ p, Real.exp (t * (p.exit.1 : ℝ))
          ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_mono (μ := D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
        Integrable.of_finite Integrable.of_finite fun p => ?_
      have hx_nn : 0 ≤ t * (p.exit.1 : ℝ) := mul_nonneg ht_pos.le (Nat.cast_nonneg _)
      simpa only [mul_pow] using hpow4_le_exp hx_nn
    have hint_le := integral_mono (hint_q.const_mul (t ^ 4)) (hexp_int.const_mul 256) hpt_ω
    rw [integral_const_mul, integral_const_mul] at hint_le
    have ht4_bd :
        t ^ 4 * (∫ ω, ∫ p, ((p.exit.1 : ℝ) ^ 4)
          ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure) ≤
          C_out := by
      have hm := mul_le_mul_of_nonneg_left hexp_const (by norm_num : (0 : ℝ) ≤ 256)
      dsimp [C_out]
      linarith
    have hmul_N := mul_le_mul_of_nonneg_right ht4_bd (by positivity : 0 ≤ N ^ (8 / 3 : ℝ))
    have ht4_cancel : t ^ 4 * N ^ (8 / 3 : ℝ) = 1 := by
      dsimp [t]
      rw [← Real.rpow_natCast (N ^ (-2 / 3 : ℝ)) 4, ← Real.rpow_mul hN_pos.le,
        ← Real.rpow_add hN_pos]
      norm_num
    have hlhs_eq :
        t ^ 4 * (∫ ω, ∫ p, ((p.exit.1 : ℝ) ^ 4)
          ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure) *
            N ^ (8 / 3 : ℝ) =
        ∫ ω, ∫ p, ((p.exit.1 : ℝ) ^ 4)
          ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure := by
      calc
        t ^ 4 * (∫ ω, ∫ p, ((p.exit.1 : ℝ) ^ 4)
            ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure) *
              N ^ (8 / 3 : ℝ)
          = (∫ ω, ∫ p, ((p.exit.1 : ℝ) ^ 4)
              ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure) *
                (t ^ 4 * N ^ (8 / 3 : ℝ)) := by ring
        _ = _ := by rw [ht4_cancel, mul_one]
    rwa [hlhs_eq] at hmul_N

end ConditionalUpdate

/-! ### 3. Coupled boundary perturbation estimate (`lem:tails-boundary`) -/

section DoobProductHelpers

/-- Recursive prefix-product maximum `max_{0 ≤ k ≤ m} ∏_{i < k} w_i`. -/
private def maxPrefixProd : (m : ℕ) → (Fin m → ℝ) → ℝ
  | 0, _ => 1
  | m + 1, w => max 1 (w 0 * maxPrefixProd m (fun i => w i.succ))

private theorem one_le_maxPrefixProd (m : ℕ) (w : Fin m → ℝ) :
    1 ≤ maxPrefixProd m w := by
  cases m with
  | zero => exact le_rfl
  | succ _ => exact le_max_left _ _

private theorem measurable_maxPrefixProd (m : ℕ) : Measurable (maxPrefixProd m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact measurable_const.max
      ((measurable_pi_apply 0).mul
        (ih.comp (Measurable.of_eval fun i : Fin m => measurable_pi_apply i.succ)))

private theorem maxPrefixProd_mono (m : ℕ) {u v : Fin m → ℝ}
    (hu : ∀ i, 0 ≤ u i) (huv : ∀ i, u i ≤ v i) :
    maxPrefixProd m u ≤ maxPrefixProd m v := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    dsimp [maxPrefixProd]
    apply max_le_max_left 1
    have h1 := ih (fun i => hu i.succ) (fun i => huv i.succ)
    have h2 : 0 ≤ maxPrefixProd m (fun i => u i.succ) :=
      zero_le_one.trans (one_le_maxPrefixProd m _)
    exact mul_le_mul (huv 0) h1 h2 ((hu 0).trans (huv 0))

private theorem prefix_prod_le_maxPrefixProd (m : ℕ) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) {k : ℕ} (hk : k ≤ m) :
    (∏ i : Fin m, if (i : ℕ) < k then w i else 1) ≤ maxPrefixProd m w := by
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp [maxPrefixProd]
  | succ m ih =>
    cases k with
    | zero =>
      simpa using one_le_maxPrefixProd (m + 1) w
    | succ k =>
      have hk_m : k ≤ m := Nat.le_of_succ_le_succ hk
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.val_succ,
        Nat.succ_lt_succ_iff]
      calc
        w 0 * (∏ i : Fin m, if (i : ℕ) < k then w i.succ else 1)
          ≤ w 0 * maxPrefixProd m (fun i => w i.succ) :=
            mul_le_mul_of_nonneg_left (ih (fun i => w i.succ) (fun i => hw i.succ) hk_m) (hw 0)
        _ ≤ maxPrefixProd (m + 1) w := le_max_right _ _

/-- One-step Fubini product peel for Doob's maximal inequality on independent positive factors
with unit expectation. -/
private theorem doob_prod_step {E : Type*} [MeasurableSpace E]
    {α : Measure ℝ} {β : Measure E} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_pos : ∀ x, 0 < f x)
    (hf_int : Integrable f α) (hf_mean : ∫ x, f x ∂α = 1)
    {M' Ptail : E → ℝ} (hM'_meas : Measurable M')
    (hP'_int : Integrable Ptail β) (hP'_mean : ∫ y, Ptail y ∂β = 1)
    (hdoob : ∀ {t : ℝ}, 0 < t →
      t * β.real {y | t ≤ M' y} ≤ ∫ y, ({y' | t ≤ M' y'}).indicator Ptail y ∂β) :
    let M : ℝ × E → ℝ := fun z => max 1 (f z.1 * M' z.2)
    let Pprod : ℝ × E → ℝ := fun z => f z.1 * Ptail z.2
    Integrable Pprod (α.prod β) ∧
      (∫ z, Pprod z ∂(α.prod β) = 1) ∧
      ∀ {t : ℝ}, 0 < t →
        t * (α.prod β).real {z | t ≤ M z} ≤
          ∫ z, ({z' | t ≤ M z'}).indicator Pprod z ∂(α.prod β) := by
  intro M Pprod
  have hP_int : Integrable Pprod (α.prod β) := hf_int.mul_prod hP'_int
  have hP_mean : ∫ z, Pprod z ∂(α.prod β) = 1 := by
    dsimp [Pprod]
    rw [integral_prod_mul (f := f) (g := Ptail), hf_mean, hP'_mean, one_mul]
  refine ⟨hP_int, hP_mean, ?_⟩
  intro t ht
  have hM_meas : Measurable M :=
    measurable_const.max ((hf_meas.comp measurable_fst).mul (hM'_meas.comp measurable_snd))
  have hS_meas : MeasurableSet {z : ℝ × E | t ≤ M z} := measurableSet_le measurable_const hM_meas
  rcases le_or_gt t 1 with ht1 | ht1
  · have huniv : {z : ℝ × E | t ≤ M z} = univ := by
      ext z
      change t ≤ max 1 (f z.1 * M' z.2) ↔ True
      simp [ht1.trans (le_max_left _ _)]
    rw [huniv, probReal_univ, mul_one, indicator_univ, hP_mean]
    exact ht1
  · have hset_eq : {z : ℝ × E | t ≤ M z} = {z : ℝ × E | t ≤ f z.1 * M' z.2} := by
      ext z
      change t ≤ max 1 (f z.1 * M' z.2) ↔ t ≤ f z.1 * M' z.2
      constructor
      · intro h
        rcases le_max_iff.mp h with h1 | h2
        · linarith
        · exact h2
      · intro h
        exact h.trans (le_max_right _ _)
    let S : Set (ℝ × E) := {z | t ≤ f z.1 * M' z.2}
    have hS : MeasurableSet S := by
      dsimp [S]
      rwa [← hset_eq]
    let Ψ : ℝ × E → ℝ := S.indicator (fun _ => t)
    let Φ : ℝ × E → ℝ := S.indicator Pprod
    have hΨ_int : Integrable Ψ (α.prod β) := (integrable_const t).indicator hS
    have hΦ_int : Integrable Φ (α.prod β) := hP_int.indicator hS
    have hLHS : t * (α.prod β).real {z | t ≤ M z} = ∫ z, Ψ z ∂(α.prod β) := by
      rw [hset_eq]
      dsimp [Ψ, S]
      rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]
    rw [hLHS, hset_eq, integral_prod _ hΨ_int, integral_prod _ hΦ_int]
    refine integral_mono hΨ_int.integral_prod_left hΦ_int.integral_prod_left fun x => ?_
    have hfx_pos : 0 < f x := hf_pos x
    have hslice_S (y : E) : (x, y) ∈ S ↔ t / f x ≤ M' y := by
      change t ≤ f x * M' y ↔ t / f x ≤ M' y
      rw [div_le_iff₀' hfx_pos]
    let Sx : Set E := {y | t / f x ≤ M' y}
    have hSx_meas : MeasurableSet Sx := measurableSet_le measurable_const hM'_meas
    have hΨ_slice : (fun y => Ψ (x, y)) = Sx.indicator (fun _ => t) := by
      funext y
      by_cases hy : y ∈ Sx
      · have hxy : (x, y) ∈ S := (hslice_S y).mpr hy
        simp [Ψ, hy, hxy]
      · have hxy : (x, y) ∉ S := fun h => hy ((hslice_S y).mp h)
        simp [Ψ, hy, hxy]
    have hΦ_slice : (fun y => Φ (x, y)) = fun y => f x * Sx.indicator Ptail y := by
      funext y
      by_cases hy : y ∈ Sx
      · have hxy : (x, y) ∈ S := (hslice_S y).mpr hy
        simp [Φ, Pprod, hy, hxy]
      · have hxy : (x, y) ∉ S := fun h => hy ((hslice_S y).mp h)
        simp [Φ, Pprod, hy, hxy]
    rw [hΨ_slice, hΦ_slice, integral_indicator_const _ hSx_meas, smul_eq_mul,
      integral_const_mul]
    have hd := hdoob (div_pos ht hfx_pos)
    have hmul := mul_le_mul_of_nonneg_left hd hfx_pos.le
    have hc : f x * (t / f x * β.real Sx) = β.real Sx * t := by
      field_simp [hfx_pos.ne']
    linarith

/-- Filtration-free Doob maximal inequality for independent positive factors with expectation at
most `1`: `t * P.real {t ≤ max_{0 ≤ k ≤ m} ∏_{i < k} W_i} ≤ 1` for all `t > 0`, together with
integrability of `maxPrefixProd m W`. -/
private theorem doob_maxPrefixProd_le_one.{u} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (m : ℕ) (W : Fin m → Ω → ℝ)
    (hi : iIndepFun W P) (hmeas : ∀ i, Measurable (W i))
    (hpos : ∀ i ω, 0 < W i ω) (hint : ∀ i, Integrable (W i) P)
    (hmean_le : ∀ i, ∫ ω, W i ω ∂P ≤ 1) :
    Integrable (fun ω => maxPrefixProd m (fun i => W i ω)) P ∧
      ∀ {t : ℝ}, 0 < t →
        t * P.real {ω | t ≤ maxPrefixProd m (fun i => W i ω)} ≤ 1 := by
  let μ_i : Fin m → ℝ := fun i => ∫ ω, W i ω ∂P
  have hμ_pos : ∀ i, 0 < μ_i i := fun i => by
    have hnn : ∀ᵐ ω ∂P, 0 ≤ W i ω := ae_of_all _ fun ω => (hpos i ω).le
    rcases (integral_nonneg_of_ae hnn).eq_or_lt with h0 | hgt
    · exfalso
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn (hint i)).mp h0.symm
      obtain ⟨ω, hω0⟩ := hae0.exists
      exact (hpos i ω).ne' hω0
    · exact hgt
  let W' : Fin m → Ω → ℝ := fun i ω => W i ω / μ_i i
  have hW'_meas : ∀ i, Measurable (W' i) := fun i => (hmeas i).div_const (μ_i i)
  have hW'_pos : ∀ i ω, 0 < W' i ω := fun i ω => div_pos (hpos i ω) (hμ_pos i)
  have hW'_int : ∀ i, Integrable (W' i) P := fun i => (hint i).div_const (μ_i i)
  have hW'_mean : ∀ i, ∫ ω, W' i ω ∂P = 1 := fun i => by
    dsimp [W']
    rw [integral_div, div_self (hμ_pos i).ne']
  have hW_le_W' : ∀ i ω, W i ω ≤ W' i ω := fun i ω => by
    dsimp [W']
    rw [le_div_iff₀ (hμ_pos i)]
    exact (mul_le_mul_of_nonneg_left (hmean_le i) (hpos i ω).le).trans_eq (mul_one _)
  have hi' : iIndepFun W' P :=
    hi.comp (fun i x => x / μ_i i) (fun i => measurable_id.div_const (μ_i i))
  have hexact :
      ∀ (k : ℕ) {Ω' : Type u} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
        (U : Fin k → Ω' → ℝ),
        iIndepFun U Q → (∀ i, Measurable (U i)) → (∀ i ω, 0 < U i ω) →
        (∀ i, Integrable (U i) Q) → (∀ i, ∫ ω, U i ω ∂Q = 1) →
        Integrable (fun ω => maxPrefixProd k (fun i => U i ω)) Q ∧
          Integrable (fun ω => ∏ i : Fin k, U i ω) Q ∧
          (∫ ω, (∏ i : Fin k, U i ω) ∂Q = 1) ∧
          ∀ {t : ℝ}, 0 < t →
            t * Q.real {ω | t ≤ maxPrefixProd k (fun i => U i ω)} ≤
              ∫ ω, ({ω' | t ≤ maxPrefixProd k (fun i => U i ω')}).indicator
                (fun ω' => ∏ i : Fin k, U i ω') ω ∂Q := by
    intro k
    induction k with
    | zero =>
      intro Ω' _ Q _ U _ _ _ _ _
      refine ⟨integrable_const 1, integrable_const 1, by simp, ?_⟩
      intro t _ht
      rcases le_or_gt t 1 with ht1 | ht1
      · have huniv : {ω : Ω' | t ≤ maxPrefixProd 0 (fun i => U i ω)} = univ := by
          ext ω; simp [maxPrefixProd, ht1]
        rw [huniv, probReal_univ, mul_one, indicator_univ]
        simpa using ht1
      · have hempty : {ω : Ω' | t ≤ maxPrefixProd 0 (fun i => U i ω)} = ∅ := by
          ext ω; simp [maxPrefixProd, not_le.mpr ht1]
        simp [hempty]
    | succ k ih =>
      intro Ω' _ Q _ U hU_ind hU_meas hU_pos hU_int hU_mean
      let T_rest : Finset (Fin (k + 1)) := Finset.univ.erase 0
      have hind := hU_ind.indepFun_finset₀ {0} T_rest (by simp [T_rest])
        (fun i => (hU_meas i).aemeasurable)
      let Y : Ω' → Fin k → ℝ := fun ω i => U i.succ ω
      have hY_meas : Measurable Y := Measurable.of_eval fun i => hU_meas i.succ
      have hU0Y : IndepFun (U 0) Y Q :=
        hind.comp (measurable_pi_apply (⟨0, by simp⟩ : ↥({0} : Finset (Fin (k + 1)))))
          (Measurable.of_eval fun i : Fin k =>
            measurable_pi_apply (⟨i.succ, by simp [T_rest]⟩ : T_rest))
      let α : Measure ℝ := Q.map (U 0)
      let β : Measure (Fin k → ℝ) := Q.map Y
      have hLaw0 : HasLaw (U 0) α Q := ⟨(hU_meas 0).aemeasurable, rfl⟩
      have hLawY : HasLaw Y β Q := ⟨hY_meas.aemeasurable, rfl⟩
      let _ : IsProbabilityMeasure α := hLaw0.isProbabilityMeasure_iff.mp inferInstance
      let _ : IsProbabilityMeasure β := hLawY.isProbabilityMeasure_iff.mp inferInstance
      have hLawProd : HasLaw (fun ω => (U 0 ω, Y ω)) (α.prod β) Q :=
        hU0Y.hasLaw_prod hLaw0 hLawY
      obtain ⟨hM'_int_Q, hP'_int_Q, hP'_mean_Q, hdoob_Q⟩ :=
        ih (fun i => U i.succ) (hU_ind.precomp (Fin.succ_injective k))
          (fun i => hU_meas i.succ) (fun i => hU_pos i.succ)
          (fun i => hU_int i.succ) (fun i => hU_mean i.succ)
      have hP'_meas : Measurable (fun y : Fin k → ℝ => ∏ i : Fin k, y i) :=
        Finset.measurable_fun_prod Finset.univ fun i _ => measurable_pi_apply i
      have hP'_int_β : Integrable (fun y : Fin k → ℝ => ∏ i : Fin k, y i) β :=
        (integrable_map_measure hP'_meas.aestronglyMeasurable hY_meas.aemeasurable).mpr hP'_int_Q
      have hP'_mean_β : ∫ y, (∏ i : Fin k, y i) ∂β = 1 := by
        rw [integral_map hY_meas.aemeasurable hP'_meas.aestronglyMeasurable]
        exact hP'_mean_Q
      have hdoob_β : ∀ {t : ℝ}, 0 < t →
          t * β.real {y | t ≤ maxPrefixProd k y} ≤
            ∫ y, ({y' | t ≤ maxPrefixProd k y'}).indicator
              (fun y' => ∏ i : Fin k, y' i) y ∂β := by
        intro t ht
        have hS_meas : MeasurableSet {y : Fin k → ℝ | t ≤ maxPrefixProd k y} :=
          measurableSet_le measurable_const (measurable_maxPrefixProd k)
        have hprob : β.real {y | t ≤ maxPrefixProd k y} =
            Q.real {ω | t ≤ maxPrefixProd k (fun i => U i.succ ω)} := by
          simp only [measureReal_def, β, Measure.map_apply hY_meas hS_meas]
          rfl
        have hind_meas : Measurable
            (({y' : Fin k → ℝ | t ≤ maxPrefixProd k y'}).indicator
              (fun y' => ∏ i : Fin k, y' i)) :=
          hP'_meas.indicator hS_meas
        rw [hprob, integral_map hY_meas.aemeasurable hind_meas.aestronglyMeasurable]
        exact hdoob_Q ht
      let f : ℝ → ℝ := fun x => if 0 < x then x else 1
      have hf_meas : Measurable f :=
        Measurable.ite (measurableSet_lt measurable_const measurable_id)
          measurable_id measurable_const
      have hf_pos : ∀ x, 0 < f x := fun x => by
        dsimp [f]; split_ifs with hx
        · exact hx
        · exact zero_lt_one
      have hf_comp : ∀ ω, f (U 0 ω) = U 0 ω := fun ω => by
        simp [f, hU_pos 0 ω]
      have hf_ae : f =ᵐ[α] id := by
        have hae_Q : ∀ᵐ ω ∂Q, U 0 ω ∈ Ioi (0 : ℝ) := ae_of_all _ (hU_pos 0)
        have hae_α : ∀ᵐ x ∂α, x ∈ Ioi (0 : ℝ) :=
          (ae_map_iff (hU_meas 0).aemeasurable measurableSet_Ioi).mpr hae_Q
        filter_upwards [hae_α] with x hx
        have hx' : 0 < x := hx
        simp [f, hx']
      have hf_int_α : Integrable f α := by
        have hid_int : Integrable id α :=
          (integrable_map_measure aestronglyMeasurable_id (hU_meas 0).aemeasurable).mpr (hU_int 0)
        exact hid_int.congr hf_ae.symm
      have hf_mean_α : ∫ x, f x ∂α = 1 := by
        rw [integral_congr_ae hf_ae,
          integral_map (hU_meas 0).aemeasurable aestronglyMeasurable_id]
        exact hU_mean 0
      obtain ⟨hP_prod_int, hP_prod_mean, hdoob_prod⟩ :=
        doob_prod_step hf_meas hf_pos hf_int_α hf_mean_α
          (measurable_maxPrefixProd k) hP'_int_β hP'_mean_β hdoob_β
      have hU0_M'_ind : IndepFun (U 0) (fun ω => maxPrefixProd k (Y ω)) Q :=
        hU0Y.comp measurable_id (measurable_maxPrefixProd k)
      have hmul_M'_int : Integrable (fun ω => U 0 ω * maxPrefixProd k (Y ω)) Q :=
        hU0_M'_ind.integrable_mul (hU_int 0) hM'_int_Q
      have hM_meas_Q : Measurable (fun ω => maxPrefixProd (k + 1) (fun i => U i ω)) :=
        (measurable_maxPrefixProd (k + 1)).comp (Measurable.of_eval hU_meas)
      have hM_int_Q : Integrable (fun ω => maxPrefixProd (k + 1) (fun i => U i ω)) Q := by
        refine ((integrable_const (1 : ℝ)).add hmul_M'_int).mono'
          hM_meas_Q.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
        have h1 : 1 ≤ maxPrefixProd (k + 1) (fun i => U i ω) :=
          one_le_maxPrefixProd (k + 1) _
        have h2 : 0 ≤ U 0 ω * maxPrefixProd k (Y ω) :=
          mul_nonneg (hU_pos 0 ω).le (zero_le_one.trans (one_le_maxPrefixProd k _))
        rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans h1)]
        dsimp only [Pi.add_apply, maxPrefixProd, Y]
        exact max_le (by linarith) (by linarith)
      have hU0_P'_ind : IndepFun (U 0) (fun ω => ∏ i : Fin k, U i.succ ω) Q :=
        hU0Y.comp measurable_id hP'_meas
      have hP_int_Q : Integrable (fun ω => ∏ i : Fin (k + 1), U i ω) Q := by
        have heq : (fun ω => ∏ i : Fin (k + 1), U i ω) =
            fun ω => U 0 ω * ∏ i : Fin k, U i.succ ω := by
          funext ω; exact Fin.prod_univ_succ _
        rw [heq]
        exact hU0_P'_ind.integrable_mul (hU_int 0) hP'_int_Q
      have hP_mean_Q : ∫ ω, (∏ i : Fin (k + 1), U i ω) ∂Q = 1 := by
        have heq : (fun ω => ∏ i : Fin (k + 1), U i ω) =
            fun ω => U 0 ω * ∏ i : Fin k, U i.succ ω := by
          funext ω; exact Fin.prod_univ_succ _
        have hind_eq := hU0_P'_ind.integral_mul_eq_mul_integral
          (hU_meas 0).aestronglyMeasurable (hP'_meas.comp hY_meas).aestronglyMeasurable
        dsimp only [Pi.mul_apply] at hind_eq
        rw [heq, hind_eq, hU_mean 0, hP'_mean_Q, one_mul]
      refine ⟨hM_int_Q, hP_int_Q, hP_mean_Q, ?_⟩
      intro t ht
      let M_prod : ℝ × (Fin k → ℝ) → ℝ := fun z => max 1 (f z.1 * maxPrefixProd k z.2)
      let P_prod : ℝ × (Fin k → ℝ) → ℝ := fun z => f z.1 * ∏ i : Fin k, z.2 i
      have hM_prod_meas : Measurable M_prod :=
        measurable_const.max
          ((hf_meas.comp measurable_fst).mul ((measurable_maxPrefixProd k).comp measurable_snd))
      have hP_prod_meas : Measurable P_prod :=
        (hf_meas.comp measurable_fst).mul (hP'_meas.comp measurable_snd)
      have hSt_meas : MeasurableSet {z | t ≤ M_prod z} :=
        measurableSet_le measurable_const hM_prod_meas
      have hpre_eq : (fun ω => (U 0 ω, Y ω)) ⁻¹' {z | t ≤ M_prod z} =
          {ω | t ≤ maxPrefixProd (k + 1) (fun i => U i ω)} := by
        ext ω
        change t ≤ max 1 (f (U 0 ω) * maxPrefixProd k (Y ω)) ↔
          t ≤ max 1 (U 0 ω * maxPrefixProd k (fun i => U i.succ ω))
        rw [hf_comp ω]
      have hprob_eq : (α.prod β).real {z | t ≤ M_prod z} =
          Q.real {ω | t ≤ maxPrefixProd (k + 1) (fun i => U i ω)} := by
        rw [← hLawProd.map_eq, measureReal_def,
          Measure.map_apply ((hU_meas 0).prodMk hY_meas) hSt_meas, hpre_eq]
        rfl
      have hind_prod_meas : Measurable ({z | t ≤ M_prod z}.indicator P_prod) :=
        hP_prod_meas.indicator hSt_meas
      have hint_eq :
          (∫ z, ({z' | t ≤ M_prod z'}).indicator P_prod z ∂(α.prod β)) =
            ∫ ω, ({ω' | t ≤ maxPrefixProd (k + 1) (fun i => U i ω')}).indicator
              (fun ω' => ∏ i : Fin (k + 1), U i ω') ω ∂Q := by
        rw [← hLawProd.integral_comp hind_prod_meas.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        dsimp only [Function.comp_def]
        have hmem_iff : (U 0 ω, Y ω) ∈ {z | t ≤ M_prod z} ↔
            ω ∈ {ω' | t ≤ maxPrefixProd (k + 1) (fun i => U i ω')} := by
          rw [← hpre_eq]; rfl
        have hval : P_prod (U 0 ω, Y ω) = ∏ i : Fin (k + 1), U i ω := by
          dsimp [P_prod, Y]
          rw [hf_comp ω, Fin.prod_univ_succ]
        by_cases h : ω ∈ {ω' | t ≤ maxPrefixProd (k + 1) (fun i => U i ω')}
        · have hz : (U 0 ω, Y ω) ∈ {z | t ≤ M_prod z} := hmem_iff.mpr h
          simp [h, hz, hval]
        · have hz : (U 0 ω, Y ω) ∉ {z | t ≤ M_prod z} := fun hz' => h (hmem_iff.mp hz')
          simp [h, hz]
      have hd := hdoob_prod ht
      rwa [hprob_eq, hint_eq] at hd
  obtain ⟨hM'_int, hP'_int, hP'_mean, hdoob'⟩ :=
    hexact m W' hi' hW'_meas hW'_pos hW'_int hW'_mean
  have hM_meas : Measurable (fun ω => maxPrefixProd m (fun i => W i ω)) :=
    (measurable_maxPrefixProd m).comp (Measurable.of_eval hmeas)
  have hM_le_M' : ∀ ω, maxPrefixProd m (fun i => W i ω) ≤ maxPrefixProd m (fun i => W' i ω) :=
    fun ω => maxPrefixProd_mono m (fun i => (hpos i ω).le) (fun i => hW_le_W' i ω)
  have hM_int : Integrable (fun ω => maxPrefixProd m (fun i => W i ω)) P := by
    refine hM'_int.mono' hM_meas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have h1 := one_le_maxPrefixProd m (fun i => W i ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans h1)]
    exact hM_le_M' ω
  refine ⟨hM_int, ?_⟩
  intro t ht
  have hsub : {ω | t ≤ maxPrefixProd m (fun i => W i ω)} ⊆
      {ω | t ≤ maxPrefixProd m (fun i => W' i ω)} :=
    fun ω hω => le_trans hω (hM_le_M' ω)
  have hm_prob : P.real {ω | t ≤ maxPrefixProd m (fun i => W i ω)} ≤
      P.real {ω | t ≤ maxPrefixProd m (fun i => W' i ω)} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hind_le :
      (∫ ω, ({ω' | t ≤ maxPrefixProd m (fun i => W' i ω')}).indicator
          (fun ω' => ∏ i : Fin m, W' i ω') ω ∂P) ≤
        ∫ ω, (∏ i : Fin m, W' i ω) ∂P := by
    have hS'_meas : MeasurableSet {ω' | t ≤ maxPrefixProd m (fun i => W' i ω')} :=
      measurableSet_le measurable_const
        ((measurable_maxPrefixProd m).comp (Measurable.of_eval hW'_meas))
    refine integral_mono (hP'_int.indicator hS'_meas) hP'_int fun ω => ?_
    have hprod_nn : 0 ≤ ∏ i : Fin m, W' i ω :=
      Finset.prod_nonneg fun i _ => (hW'_pos i ω).le
    by_cases h : ω ∈ {ω' | t ≤ maxPrefixProd m (fun i => W' i ω')} <;> simp [h, hprod_nn]
  calc
    t * P.real {ω | t ≤ maxPrefixProd m (fun i => W i ω)}
      ≤ t * P.real {ω | t ≤ maxPrefixProd m (fun i => W' i ω)} :=
        mul_le_mul_of_nonneg_left hm_prob ht.le
    _ ≤ ∫ ω, ({ω' | t ≤ maxPrefixProd m (fun i => W' i ω')}).indicator
          (fun ω' => ∏ i : Fin m, W' i ω') ω ∂P := hdoob' ht
    _ ≤ ∫ ω, (∏ i : Fin m, W' i ω) ∂P := hind_le
    _ = 1 := hP'_mean

/-- Ternary shell bound: if `1 ≤ M`, `M` is integrable, `t * P.real {t ≤ M} ≤ 1` for all `t > 0`,
and `0 ≤ p ≤ 1 / 8`, then `M ^ p` is integrable and `∫ M ^ p ∂P ≤ 2`. -/
private theorem integral_rpow_le_two_of_doob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℝ} {p : ℝ}
    (hM_meas : Measurable M) (hM_ge : ∀ ω, 1 ≤ M ω) (hM_int : Integrable M P)
    (hdoob : ∀ {t : ℝ}, 0 < t → t * P.real {ω | t ≤ M ω} ≤ 1)
    (hp0 : 0 ≤ p) (hp8 : p ≤ 1 / 8) :
    Integrable (fun ω => (M ω) ^ p) P ∧ (∫ ω, (M ω) ^ p ∂P) ≤ 2 := by
  have hp1 : p ≤ 1 := hp8.trans (by norm_num)
  have hMp_meas : Measurable (fun ω => (M ω) ^ p) := hM_meas.pow_const p
  have hMp_le_M : ∀ ω, (M ω) ^ p ≤ M ω := fun ω =>
    (Real.rpow_le_rpow_of_exponent_le (hM_ge ω) hp1).trans_eq (Real.rpow_one (M ω))
  have hMp_int : Integrable (fun ω => (M ω) ^ p) P := by
    refine hM_int.mono' hMp_meas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have hnn : 0 ≤ (M ω) ^ p := Real.rpow_nonneg (zero_le_one.trans (hM_ge ω)) p
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hMp_le_M ω
  refine ⟨hMp_int, ?_⟩
  -- Check `3 ^ p ≤ 6 / 5`.
  have h3p_le : (3 : ℝ) ^ p ≤ 6 / 5 := by
    have h1 : (3 : ℝ) ^ p ≤ (3 : ℝ) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hp8
    have h2 : (3 : ℝ) ^ (1 / 8 : ℝ) ≤ 6 / 5 := by
      have hpow8 : ((3 : ℝ) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) ≤ (6 / 5 : ℝ) ^ (8 : ℕ) := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 / 8 : ℝ)) 8,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      by_contra hlt
      have hgt : (6 / 5 : ℝ) < (3 : ℝ) ^ (1 / 8 : ℝ) := not_le.mp hlt
      have hpow_gt : (6 / 5 : ℝ) ^ (8 : ℕ) < ((3 : ℝ) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) :=
        pow_lt_pow_left₀ hgt (by norm_num) (by decide)
      linarith
    exact h1.trans h2
  -- Finite ternary shell inequality on `[1, 3^(J+1)]`.
  have hshell : ∀ (J : ℕ) {x : ℝ}, 1 ≤ x → x ≤ (3 : ℝ) ^ (J + 1) →
      x ^ p ≤ (3 : ℝ) ^ p +
        ∑ j ∈ Finset.range J,
          (3 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * p) * (if (3 : ℝ) ^ (j + 1) ≤ x then 1 else 0) := by
    intro J
    induction J with
    | zero =>
      intro x hx1 hx3
      simp only [zero_add, pow_one, Finset.range_zero, Finset.sum_empty, add_zero] at hx3 ⊢
      exact Real.rpow_le_rpow (zero_le_one.trans hx1) hx3 hp0
    | succ J ih =>
      intro x hx1 hx3
      rw [Finset.sum_range_succ, ← add_assoc]
      rcases le_or_gt x ((3 : ℝ) ^ (J + 1)) with hle | hgt
      · have hprev := ih hx1 hle
        have hextra : 0 ≤ (3 : ℝ) ^ (((J + 2 : ℕ) : ℝ) * p) *
            (if (3 : ℝ) ^ (J + 1) ≤ x then (1 : ℝ) else 0) := by
          split_ifs <;> positivity
        linarith
      · have htrue : (3 : ℝ) ^ (J + 1) ≤ x := hgt.le
        simp only [htrue, ↓reduceIte, mul_one]
        have hprev_nn : 0 ≤ (3 : ℝ) ^ p +
            ∑ j ∈ Finset.range J,
              (3 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * p) *
                (if (3 : ℝ) ^ (j + 1) ≤ x then (1 : ℝ) else 0) := by
          refine add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
          split_ifs <;> positivity
        have htop : x ^ p ≤ (3 : ℝ) ^ (((J + 2 : ℕ) : ℝ) * p) := by
          have hpow_eq : ((3 : ℝ) ^ (J + 2)) ^ p = (3 : ℝ) ^ (((J + 2 : ℕ) : ℝ) * p) := by
            rw [← Real.rpow_natCast (3 : ℝ) (J + 2), ← Real.rpow_mul (by norm_num)]
          rw [← hpow_eq]
          exact Real.rpow_le_rpow (zero_le_one.trans hx1) hx3 hp0
        linarith
  -- Truncated sequence `g J ω := (min (M ω) (3^(J+1)))^p`.
  let g : ℕ → Ω → ℝ := fun J ω => (min (M ω) ((3 : ℝ) ^ (J + 1))) ^ p
  have hg_meas (J : ℕ) : Measurable (g J) := (hM_meas.min measurable_const).pow_const p
  have hg_le_Mp (J : ℕ) (ω : Ω) : 0 ≤ g J ω ∧ g J ω ≤ (M ω) ^ p := by
    have hmin_ge1 : 1 ≤ min (M ω) ((3 : ℝ) ^ (J + 1)) :=
      le_min (hM_ge ω) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
    refine ⟨Real.rpow_nonneg (zero_le_one.trans hmin_ge1) p, ?_⟩
    exact Real.rpow_le_rpow (zero_le_one.trans hmin_ge1) (min_le_left _ _) hp0
  have hg_int (J : ℕ) : Integrable (g J) P := by
    refine hMp_int.mono' (hg_meas J).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_le_Mp J ω).1]
    exact (hg_le_Mp J ω).2
  have hg_integral_le_two (J : ℕ) : ∫ ω, g J ω ∂P ≤ 2 := by
    let S_j : ℕ → Set Ω := fun j => {ω | (3 : ℝ) ^ (j + 1) ≤ M ω}
    have hSj_meas (j : ℕ) : MeasurableSet (S_j j) := measurableSet_le measurable_const hM_meas
    let rhs : Ω → ℝ := fun ω => (3 : ℝ) ^ p +
      ∑ j ∈ Finset.range J,
        (S_j j).indicator (fun _ => (3 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * p)) ω
    have hrhs_int : Integrable rhs P :=
      (integrable_const ((3 : ℝ) ^ p)).add
        (integrable_finsetSum _ fun j _ => (integrable_const _).indicator (hSj_meas j))
    have hpt (ω : Ω) : g J ω ≤ rhs ω := by
      have hmin1 : 1 ≤ min (M ω) ((3 : ℝ) ^ (J + 1)) :=
        le_min (hM_ge ω) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
      have hmin2 : min (M ω) ((3 : ℝ) ^ (J + 1)) ≤ (3 : ℝ) ^ (J + 1) := min_le_right _ _
      have hsh := hshell J hmin1 hmin2
      refine hsh.trans ?_
      dsimp [rhs]
      have hsum_step :
          (∑ j ∈ Finset.range J,
              (3 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * p) *
                (if (3 : ℝ) ^ (j + 1) ≤ min (M ω) ((3 : ℝ) ^ (J + 1)) then (1 : ℝ) else 0)) ≤
            ∑ j ∈ Finset.range J,
              (S_j j).indicator (fun _ => (3 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * p)) ω := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases h : (3 : ℝ) ^ (j + 1) ≤ min (M ω) ((3 : ℝ) ^ (J + 1))
        · have hM_j : ω ∈ S_j j := h.trans (min_le_left _ _)
          simp [h, hM_j]
        · by_cases hM_j : ω ∈ S_j j
          · simp only [h, ↓reduceIte, mul_zero, indicator_of_mem hM_j]
            positivity
          · simp [h, hM_j]
      linarith
    have hmono := integral_mono (hg_int J) hrhs_int hpt
    rw [integral_add (integrable_const _)
        (integrable_finsetSum _ fun j _ => (integrable_const _).indicator (hSj_meas j)),
      integral_const, probReal_univ, one_smul,
      integral_finsetSum _ (fun j _ => (integrable_const _).indicator (hSj_meas j))] at hmono
    have hsum_bd :
        (∑ j ∈ Finset.range J,
          ∫ ω, (S_j j).indicator (fun _ => (3 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * p)) ω ∂P) ≤ 4 / 5 := by
      have hterm (j : ℕ) :
          (∫ ω, (S_j j).indicator (fun _ => (3 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * p)) ω ∂P) ≤
            (12 / 25 : ℝ) * (2 / 5 : ℝ) ^ j := by
        rw [integral_indicator_const _ (hSj_meas j), smul_eq_mul, mul_comm]
        have h3_pos : 0 < (3 : ℝ) ^ (j + 1) := by positivity
        have hd : (3 : ℝ) ^ (j + 1) * P.real (S_j j) ≤ 1 := hdoob h3_pos
        have hprob : P.real (S_j j) ≤ 1 / (3 : ℝ) ^ (j + 1) := (le_div_iff₀' h3_pos).mpr hd
        have h3p_pow : (3 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * p) = ((3 : ℝ) ^ p) ^ (j + 2) := by
          rw [← Real.rpow_natCast ((3 : ℝ) ^ p) (j + 2), ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        have h3p_nn : 0 ≤ (3 : ℝ) ^ p := by positivity
        have hpow_le : ((3 : ℝ) ^ p) ^ (j + 2) ≤ (6 / 5 : ℝ) ^ (j + 2) :=
          pow_le_pow_left₀ h3p_nn h3p_le (j + 2)
        calc
          (3 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * p) * P.real (S_j j)
            ≤ ((3 : ℝ) ^ p) ^ (j + 2) * (1 / (3 : ℝ) ^ (j + 1)) := by
              rw [← h3p_pow]
              exact mul_le_mul_of_nonneg_left hprob (by positivity)
          _ ≤ (6 / 5 : ℝ) ^ (j + 2) * (1 / (3 : ℝ) ^ (j + 1)) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = (12 / 25 : ℝ) * ((6 / 5 : ℝ) ^ j / (3 : ℝ) ^ j) := by
              rw [pow_succ, pow_succ, pow_succ (3 : ℝ)]
              ring
          _ = (12 / 25 : ℝ) * (2 / 5 : ℝ) ^ j := by
              rw [← div_pow]
              norm_num
      have hgeom : (∑ j ∈ Finset.range J, (2 / 5 : ℝ) ^ j) ≤ 5 / 3 := by
        have htelesc : ∀ k : ℕ,
            (1 - (2 / 5 : ℝ)) * (∑ j ∈ Finset.range k, (2 / 5 : ℝ) ^ j) =
              1 - (2 / 5 : ℝ) ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
        have h1 : (3 / 5 : ℝ) * (∑ j ∈ Finset.range J, (2 / 5 : ℝ) ^ j) ≤ 1 := by
          have := htelesc J
          have hnn : 0 ≤ (2 / 5 : ℝ) ^ J := by positivity
          linarith
        linarith
      calc
        (∑ j ∈ Finset.range J,
            ∫ ω, (S_j j).indicator (fun _ => (3 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * p)) ω ∂P)
          ≤ ∑ j ∈ Finset.range J, (12 / 25 : ℝ) * (2 / 5 : ℝ) ^ j :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (12 / 25 : ℝ) * ∑ j ∈ Finset.range J, (2 / 5 : ℝ) ^ j := by rw [← Finset.mul_sum]
        _ ≤ (12 / 25 : ℝ) * (5 / 3 : ℝ) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
        _ = 4 / 5 := by norm_num
    linarith
  -- Pass `J → ∞` via dominated convergence with `bound := fun ω => (M ω) ^ p`.
  have h3_gt_nat : ∀ k : ℕ, (k : ℝ) ≤ (3 : ℝ) ^ (k + 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      push_cast
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      rw [pow_succ (3 : ℝ) (k + 1)]
      linarith
  have hae_tendsto : ∀ᵐ ω ∂P, Tendsto (fun J => g J ω) atTop (𝓝 ((M ω) ^ p)) := by
    refine ae_of_all _ fun ω => ?_
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, eventually_atTop]
    refine ⟨Nat.ceil (M ω), fun J hJ => ?_⟩
    have hM_le_3 : M ω ≤ (3 : ℝ) ^ (J + 1) :=
      (Nat.le_ceil (M ω)).trans ((Nat.cast_le.mpr hJ).trans (h3_gt_nat J))
    dsimp [g]
    rw [min_eq_left hM_le_3]
  have hint_tendsto := tendsto_integral_of_dominated_convergence (fun ω => (M ω) ^ p)
    (fun J => (hg_meas J).aestronglyMeasurable) hMp_int
    (fun J => ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_le_Mp J ω).1]
      exact (hg_le_Mp J ω).2)
    hae_tendsto
  exact le_of_tendsto' hint_tendsto hg_integral_le_two

/-- Scalar four-exponential bound `AMGM` in `lem:tails-boundary`: for `x ≤ y` and `0 ≤ t₀`,
`exp(t₀ (y - x)) - 1 ≤ (exp(2 t₀ y) - exp(2 t₀ x)) + (exp(-2 t₀ x) - exp(-2 t₀ y))`. -/
private theorem exp_diff_sub_one_le_four_exp {x y t₀ : ℝ} (hxy : x ≤ y) (ht₀ : 0 ≤ t₀) :
    Real.exp (t₀ * (y - x)) - 1 ≤
      (Real.exp (2 * t₀ * y) - Real.exp (2 * t₀ * x)) +
        (Real.exp (-2 * t₀ * x) - Real.exp (-2 * t₀ * y)) := by
  let u : ℝ := Real.exp (t₀ * x)
  let r : ℝ := Real.exp (t₀ * (y - x))
  have hu_pos : 0 < u := Real.exp_pos _
  have hr_ge : 1 ≤ r := Real.one_le_exp (mul_nonneg ht₀ (sub_nonneg.mpr hxy))
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
  have he2x : Real.exp (2 * t₀ * x) = u ^ 2 := by
    dsimp [u]; rw [sq, ← Real.exp_add]; congr 1; ring
  have he2y : Real.exp (2 * t₀ * y) = u ^ 2 * r ^ 2 := by
    dsimp [u, r]; rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hen2x : Real.exp (-2 * t₀ * x) = (u ^ 2)⁻¹ := by
    rw [show -2 * t₀ * x = -(2 * t₀ * x) by ring, Real.exp_neg, he2x]
  have hen2y : Real.exp (-2 * t₀ * y) = (u ^ 2 * r ^ 2)⁻¹ := by
    rw [show -2 * t₀ * y = -(2 * t₀ * y) by ring, Real.exp_neg, he2y]
  change r - 1 ≤ _
  rw [he2y, he2x, hen2x, hen2y]
  have hid :
      ((u ^ 2 * r ^ 2 - u ^ 2) + ((u ^ 2)⁻¹ - (u ^ 2 * r ^ 2)⁻¹)) - (r - 1) =
        (r ^ 2 - 1) * (u - (u * r)⁻¹) ^ 2 + (r - 1) * (r + 2) / r := by
    field_simp [hu_pos.ne', hr_pos.ne']
    ring
  have hr2_nn : 0 ≤ r ^ 2 - 1 := by nlinarith
  have hterm1 : 0 ≤ (r ^ 2 - 1) * (u - (u * r)⁻¹) ^ 2 := mul_nonneg hr2_nn (sq_nonneg _)
  have hterm2 : 0 ≤ (r - 1) * (r + 2) / r := div_nonneg (by nlinarith) hr_pos.le
  linarith

/-- Quenched exponential Jensen inequality on the finite discrete probability measure
`quenchedPathMeasure q m n`: `exp (∫ f ∂Q) ≤ ∫ exp ∘ f ∂Q`. -/
private theorem exp_integral_quenchedPathMeasure_le (q : TransitionField) {m n : ℕ}
    (f : UpRightPath m n → ℝ) :
    Real.exp (∫ p, f p ∂quenchedPathMeasure q m n) ≤
      ∫ p, Real.exp (f p) ∂quenchedPathMeasure q m n := by
  let Q := quenchedPathMeasure q m n
  have hw_nn : ∀ p ∈ (Finset.univ : Finset (UpRightPath m n)), 0 ≤ Q.real {p} :=
    fun _ _ => measureReal_nonneg
  have hw_sum : ∑ p ∈ (Finset.univ : Finset (UpRightPath m n)), Q.real {p} = 1 := by
    have h1 : ∫ _p, (1 : ℝ) ∂Q = 1 := by simp [Q]
    rw [integral_fintype Integrable.of_finite] at h1
    simpa only [smul_eq_mul, mul_one] using h1
  have hj := convexOn_exp.map_sum_le hw_nn hw_sum (fun p _ => mem_univ (f p))
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simpa [smul_eq_mul] using hj

/-- Quenched Cauchy–Schwarz / variance-nonnegativity inequality `(∫ g ∂Q)^2 ≤ ∫ g^2 ∂Q` on
`quenchedPathMeasure q m n`. -/
private theorem sq_integral_quenchedPathMeasure_le (q : TransitionField) {m n : ℕ}
    (g : UpRightPath m n → ℝ) :
    (∫ p, g p ∂quenchedPathMeasure q m n) ^ 2 ≤
      ∫ p, (g p) ^ 2 ∂quenchedPathMeasure q m n := by
  let Q := quenchedPathMeasure q m n
  have hlp : MemLp g 2 Q := MemLp.of_discrete
  have hvar := variance_nonneg g Q
  rw [variance_eq_sub hlp] at hvar
  change 0 ≤ (∫ p, (g p) ^ 2 ∂Q) - (∫ p, g p ∂Q) ^ 2 at hvar
  linarith

end DoobProductHelpers

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (D : ConditionalUpdate μ ν)

/-- Coupled boundary perturbation estimate under microscopic convexity `C` (`lem:tails-boundary`):
assuming `0 ∈ int(𝒟(μ))` (requiring exponential moments near `0` only on the perturbed horizontal
boundary law `μ`), there exist `C_b > 0` and `δ_b > 0` such that for all `m, n : ℕ` and all
`0 ≤ δ ≤ δ_b`,
`𝔼[exp(δ (H_{m,n} - H^{(-δ,0)}_{m,n}))] ≤ √2 (𝔼[𝔼_{Q_{m,n}}[exp(2 C_b δ^2 τ_X)]])^{1/2}`. -/
theorem coupled_boundary_perturbation_mgf_le_of_convex
    (hC : D.ConvexOnGaps)
    (hdom_μ : 0 ∈ interior (integrableExpSet id μ)) :
    ∃ C_b > 0, ∃ δ_b > 0,
      ∀ (m n : ℕ) {δ : ℝ}, 0 ≤ δ → δ ≤ δ_b →
        Integrable
            (fun ω => Real.exp (δ * (D.coupledHeight 0 0 ω m n - D.coupledHeight (-δ) 0 ω m n)))
            uniformInputMeasure ∧
          Integrable
            (fun ω => ∫ p, Real.exp (2 * C_b * δ ^ 2 * (p.exit.1 : ℝ))
              ∂D.diniPathMeasure hC.monotoneOnGaps 0 0 ω m n)
            uniformInputMeasure ∧
          (∫ ω, Real.exp (δ * (D.coupledHeight 0 0 ω m n - D.coupledHeight (-δ) 0 ω m n))
              ∂uniformInputMeasure) ≤
            Real.sqrt 2 *
              Real.sqrt
                (∫ ω, ∫ p, Real.exp (2 * C_b * δ ^ 2 * (p.exit.1 : ℝ))
                  ∂D.diniPathMeasure hC.monotoneOnGaps 0 0 ω m n ∂uniformInputMeasure) := by
  -- 1. Extract `[-4 s_*, 4 s_*] ⊆ interior (integrableExpSet id μ)` and set `t₀ = s_* / 2`.
  obtain ⟨r_μ, hr_μ, hball_μ⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (isOpen_interior.mem_nhds hdom_μ)
  let sstar : ℝ := r_μ / 5
  have hsstar : 0 < sstar := by dsimp [sstar]; positivity
  let t₀ : ℝ := sstar / 2
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  -- Note `s ∈ [-sstar, 0]` and `± 2 t₀ = ± sstar` stay inside `[-2 sstar, sstar] ⊆ [-4 sstar, 4 sstar]`.
  have hmem_μ (z : ℝ) (hz : z ∈ Icc (-4 * sstar) (4 * sstar)) :
      z ∈ interior (integrableExpSet id μ) := by
    apply hball_μ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by dsimp [sstar] at hz; linarith [hz.1], by dsimp [sstar] at hz; linarith [hz.2]⟩
  -- 2. Lipschitz bound on `φ₊(s) = exp(K_μ(s + 2 t₀) - K_μ(s))` and `φ₋(s) = exp(K_μ(s - 2 t₀) - K_μ(s))`
  --    over `s ∈ [-sstar, 0]`.
  let φ_pos : ℝ → ℝ := fun s => Real.exp (cgf id μ (s + 2 * t₀) - cgf id μ s)
  let φ_neg : ℝ → ℝ := fun s => Real.exp (cgf id μ (s - 2 * t₀) - cgf id μ s)
  have hcont_pos' : ContinuousOn
      (fun s => (deriv (cgf id μ) (s + 2 * t₀) - deriv (cgf id μ) s) * φ_pos s)
      (Icc (-sstar) 0) := by
    intro s hs
    have hs1 : s + 2 * t₀ ∈ interior (integrableExpSet id μ) :=
      hmem_μ _ ⟨by dsimp [t₀]; linarith [hs.1], by dsimp [t₀]; linarith [hs.2]⟩
    have hs0 : s ∈ interior (integrableExpSet id μ) :=
      hmem_μ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd1 : ContinuousAt (fun u => deriv (cgf id μ) (u + 2 * t₀)) s := by
      have h := (analyticOnNhd_iteratedDeriv_cgf id μ 1 (s + 2 * t₀) hs1).continuousAt
      rw [iteratedDeriv_one] at h
      exact ContinuousAt.comp (f := fun u => u + 2 * t₀) (g := deriv (cgf id μ)) h
        (continuous_id.add continuous_const).continuousAt
    have hd0 : ContinuousAt (deriv (cgf id μ)) s := by
      have h := (analyticOnNhd_iteratedDeriv_cgf id μ 1 s hs0).continuousAt
      rwa [iteratedDeriv_one] at h
    have hc1 : ContinuousAt (fun u => cgf id μ (u + 2 * t₀)) s := by
      have h := (analyticOnNhd_iteratedDeriv_cgf id μ 0 (s + 2 * t₀) hs1).continuousAt
      rw [iteratedDeriv_zero] at h
      exact ContinuousAt.comp (f := fun u => u + 2 * t₀) (g := cgf id μ) h
        (continuous_id.add continuous_const).continuousAt
    have hc0 : ContinuousAt (cgf id μ) s := by
      have h := (analyticOnNhd_iteratedDeriv_cgf id μ 0 s hs0).continuousAt
      rwa [iteratedDeriv_zero] at h
    exact ((hd1.sub hd0).mul (Real.continuous_exp.continuousAt.comp (hc1.sub hc0))).continuousWithinAt
  have hcont_neg' : ContinuousOn
      (fun s => (deriv (cgf id μ) (s - 2 * t₀) - deriv (cgf id μ) s) * φ_neg s)
      (Icc (-sstar) 0) := by
    intro s hs
    have hs1 : s - 2 * t₀ ∈ interior (integrableExpSet id μ) :=
      hmem_μ _ ⟨by dsimp [t₀]; linarith [hs.1], by dsimp [t₀]; linarith [hs.2]⟩
    have hs0 : s ∈ interior (integrableExpSet id μ) :=
      hmem_μ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd1 : ContinuousAt (fun u => deriv (cgf id μ) (u - 2 * t₀)) s := by
      have h := (analyticOnNhd_iteratedDeriv_cgf id μ 1 (s - 2 * t₀) hs1).continuousAt
      rw [iteratedDeriv_one] at h
      exact ContinuousAt.comp (f := fun u => u - 2 * t₀) (g := deriv (cgf id μ)) h
        (continuous_id.sub continuous_const).continuousAt
    have hd0 : ContinuousAt (deriv (cgf id μ)) s := by
      have h := (analyticOnNhd_iteratedDeriv_cgf id μ 1 s hs0).continuousAt
      rwa [iteratedDeriv_one] at h
    have hc1 : ContinuousAt (fun u => cgf id μ (u - 2 * t₀)) s := by
      have h := (analyticOnNhd_iteratedDeriv_cgf id μ 0 (s - 2 * t₀) hs1).continuousAt
      rw [iteratedDeriv_zero] at h
      exact ContinuousAt.comp (f := fun u => u - 2 * t₀) (g := cgf id μ) h
        (continuous_id.sub continuous_const).continuousAt
    have hc0 : ContinuousAt (cgf id μ) s := by
      have h := (analyticOnNhd_iteratedDeriv_cgf id μ 0 s hs0).continuousAt
      rwa [iteratedDeriv_zero] at h
    exact ((hd1.sub hd0).mul (Real.continuous_exp.continuousAt.comp (hc1.sub hc0))).continuousWithinAt
  have hne_I : (Icc (-sstar) 0).Nonempty := ⟨0, by linarith, le_rfl⟩
  obtain ⟨s_p, _, hs_p⟩ := isCompact_Icc.exists_isMaxOn hne_I hcont_pos'.norm
  obtain ⟨s_n, _, hs_n⟩ := isCompact_Icc.exists_isMaxOn hne_I hcont_neg'.norm
  let L_pos : ℝ := ‖(deriv (cgf id μ) (s_p + 2 * t₀) - deriv (cgf id μ) s_p) * φ_pos s_p‖
  let L_neg : ℝ := ‖(deriv (cgf id μ) (s_n - 2 * t₀) - deriv (cgf id μ) s_n) * φ_neg s_n‖
  let C_lip : ℝ := L_pos + L_neg + 1
  have hC_lip_pos : 0 < C_lip := by
    have : 0 ≤ L_pos := norm_nonneg _
    have : 0 ≤ L_neg := norm_nonneg _
    dsimp [C_lip]; linarith
  let C_b : ℝ := C_lip / t₀
  have hCb_pos : 0 < C_b := div_pos hC_lip_pos ht₀_pos
  let δ_b : ℝ := min sstar (t₀ / 16)
  have hδb_pos : 0 < δ_b := lt_min hsstar (by positivity)
  refine ⟨C_b, hCb_pos, δ_b, hδb_pos, ?_⟩
  intro m n δ hδ0 hδ_le
  have hδ_sstar : δ ≤ sstar := hδ_le.trans (min_le_left _ _)
  have hδ_t₀ : δ ≤ t₀ / 16 := hδ_le.trans (min_le_right _ _)
  -- Step A: One-coordinate exponential increment bound `∫ exp(t₀ D_0) ≤ exp(C_b t₀ δ)`.
  let 𝒰 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let _ : IsProbabilityMeasure 𝒰 := ⟨by simp [𝒰, Real.volume_Ioo]⟩
  let d_fn : ℝ → ℝ := fun u =>
    lowerQuantile (μ.tilted (fun x => (0 : ℝ) * x)) u -
      lowerQuantile (μ.tilted (fun x => -δ * x)) u
  have hd_meas : Measurable d_fn :=
    (measurable_lowerQuantile _).sub (measurable_lowerQuantile _)
  have hμ_negδ_int : Integrable (fun x => Real.exp (-δ * x)) μ :=
    interior_subset (s := integrableExpSet id μ)
      (hmem_μ (-δ) ⟨by linarith, by linarith⟩)
  have hμ_0_int : Integrable (fun x => Real.exp ((0 : ℝ) * x)) μ := by simp
  have hν_0_int : Integrable (fun y => Real.exp ((0 : ℝ) * y)) ν := by simp
  have hd_nn_Ioo : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ d_fn u := fun u hu =>
    sub_nonneg.mpr (lowerQuantile_tilted_mono μ (by linarith : -δ ≤ (0 : ℝ)) hμ_negδ_int hμ_0_int hu)
  -- Evaluate `∫ u, exp(± 2 t₀ lowerQuantile (μ.tilted (s * ·)) u) ∂𝒰 = exp(cgf(s ± 2 t₀) - cgf s)`.
  have hquant_exp_int (s c : ℝ)
      (hs_int : Integrable (fun x => Real.exp (s * x)) μ)
      (hsc_int : Integrable (fun x => Real.exp ((s + c) * x)) μ) :
      Integrable (fun u => Real.exp (c * lowerQuantile (μ.tilted (fun x => s * x)) u)) 𝒰 ∧
        (∫ u, Real.exp (c * lowerQuantile (μ.tilted (fun x => s * x)) u) ∂𝒰 =
          Real.exp (cgf id μ (s + c) - cgf id μ s)) := by
    let _ := isProbabilityMeasure_tilted hs_int
    have hmap : Measure.map (lowerQuantile (μ.tilted (fun x => s * x))) 𝒰 =
        μ.tilted (fun x => s * x) := map_lowerQuantile _
    have hexp_m : Measurable (fun x : ℝ => Real.exp (c * x)) :=
      Real.measurable_exp.comp (measurable_const.mul measurable_id)
    have hint_tilt : Integrable (fun x => Real.exp (c * x)) (μ.tilted (fun x => s * x)) := by
      rw [integrable_tilted_iff hs_int]
      simp only [smul_eq_mul]
      have heq : (fun x : ℝ => Real.exp (s * x) * Real.exp (c * x)) =
          fun x => Real.exp ((s + c) * x) := by
        funext x; rw [← Real.exp_add]; congr 1; ring
      rwa [heq]
    have hLawQ : HasLaw (lowerQuantile (μ.tilted (fun x => s * x)))
        (μ.tilted (fun x => s * x)) 𝒰 :=
      ⟨(measurable_lowerQuantile _).aemeasurable, hmap⟩
    have hint_𝒰 : Integrable
        (fun u => Real.exp (c * lowerQuantile (μ.tilted (fun x => s * x)) u)) 𝒰 :=
      (integrable_map_measure hexp_m.aestronglyMeasurable
        (measurable_lowerQuantile _).aemeasurable).mp (hmap.symm ▸ hint_tilt)
    refine ⟨hint_𝒰, ?_⟩
    have hcomp :
        ((fun x : ℝ => Real.exp (c * x)) ∘ lowerQuantile (μ.tilted (fun x => s * x))) =
          fun u => Real.exp (c * lowerQuantile (μ.tilted (fun x => s * x)) u) := rfl
    rw [← hcomp, hLawQ.integral_comp hexp_m.aestronglyMeasurable]
    have hid : (fun x : ℝ => s * x) = fun x => s * id x := rfl
    rw [hid, integral_tilted_mul_eq_cgf (X := id) (fun x => Real.exp (c * x)) hs_int]
    calc
      (∫ x, Real.exp (s * id x - cgf id μ s) • Real.exp (c * x) ∂μ)
        = Real.exp (-cgf id μ s) * ∫ x, Real.exp ((s + c) * id x) ∂μ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [id_eq, smul_eq_mul, ← Real.exp_add]
          ring_nf
      _ = Real.exp (-cgf id μ s) * Real.exp (cgf id μ (s + c)) := by
          have hmgf : (∫ x, Real.exp ((s + c) * id x) ∂μ) = mgf id μ (s + c) := rfl
          rw [hmgf, exp_cgf (X := id) hsc_int]
      _ = Real.exp (cgf id μ (s + c) - cgf id μ s) := by
          rw [← Real.exp_add]; congr 1; ring
  have h1_pos := hquant_exp_int 0 (2 * t₀) hμ_0_int
    (interior_subset (s := integrableExpSet id μ)
      (hmem_μ _ ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩))
  have h2_pos := hquant_exp_int (-δ) (2 * t₀) hμ_negδ_int
    (interior_subset (s := integrableExpSet id μ)
      (hmem_μ _ ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩))
  have h1_neg := hquant_exp_int 0 (-2 * t₀) hμ_0_int
    (interior_subset (s := integrableExpSet id μ)
      (hmem_μ _ ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩))
  have h2_neg := hquant_exp_int (-δ) (-2 * t₀) hμ_negδ_int
    (interior_subset (s := integrableExpSet id μ)
      (hmem_μ _ ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩))
  have hfour_int : Integrable
      (fun u => 1 + ((Real.exp (2 * t₀ * lowerQuantile (μ.tilted (fun x => (0 : ℝ) * x)) u) -
          Real.exp (2 * t₀ * lowerQuantile (μ.tilted (fun x => -δ * x)) u)) +
        (Real.exp (-2 * t₀ * lowerQuantile (μ.tilted (fun x => -δ * x)) u) -
          Real.exp (-2 * t₀ * lowerQuantile (μ.tilted (fun x => (0 : ℝ) * x)) u)))) 𝒰 :=
    (integrable_const 1).add ((h1_pos.1.sub h2_pos.1).add (h2_neg.1.sub h1_neg.1))
  have hexp_d_int : Integrable (fun u => Real.exp (t₀ * d_fn u)) 𝒰 := by
    refine hfour_int.mono' (Real.measurable_exp.comp (measurable_const.mul hd_meas)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    have hle := lowerQuantile_tilted_mono μ (by linarith : -δ ≤ (0 : ℝ)) hμ_negδ_int hμ_0_int hu
    have hamgm := exp_diff_sub_one_le_four_exp hle ht₀_pos.le
    dsimp [d_fn]
    linarith
  -- Bound `|φ_pos 0 - φ_pos (-δ)| ≤ L_pos * δ` and `|φ_neg (-δ) - φ_neg 0| ≤ L_neg * δ` via MVT.
  have hφ_pos_diff : |φ_pos 0 - φ_pos (-δ)| ≤ L_pos * δ := by
    have hderiv : ∀ s ∈ Icc (-δ) 0,
        HasDerivAt φ_pos ((deriv (cgf id μ) (s + 2 * t₀) - deriv (cgf id μ) s) * φ_pos s) s ∧
          ‖(deriv (cgf id μ) (s + 2 * t₀) - deriv (cgf id μ) s) * φ_pos s‖ ≤ L_pos := by
      intro s hs
      have hs_I : s ∈ Icc (-sstar) 0 := ⟨by linarith [hs.1], hs.2⟩
      have hs1 : s + 2 * t₀ ∈ interior (integrableExpSet id μ) :=
        hmem_μ _ ⟨by dsimp [t₀]; linarith [hs_I.1], by dsimp [t₀]; linarith [hs_I.2]⟩
      have hs0 : s ∈ interior (integrableExpSet id μ) :=
        hmem_μ _ ⟨by linarith [hs_I.1], by linarith [hs_I.2]⟩
      have hd1 : HasDerivAt (fun u => cgf id μ (u + 2 * t₀)) (deriv (cgf id μ) (s + 2 * t₀)) s := by
        have h := (analyticOnNhd_iteratedDeriv_cgf id μ 0 (s + 2 * t₀) hs1).differentiableAt.hasDerivAt
        rw [iteratedDeriv_zero] at h
        simpa [Function.comp_def] using h.comp s ((hasDerivAt_id s).add_const (2 * t₀))
      have hd0 : HasDerivAt (cgf id μ) (deriv (cgf id μ) s) s := by
        have h := (analyticOnNhd_iteratedDeriv_cgf id μ 0 s hs0).differentiableAt.hasDerivAt
        rwa [iteratedDeriv_zero] at h
      have hexp_d : HasDerivAt φ_pos
          ((deriv (cgf id μ) (s + 2 * t₀) - deriv (cgf id μ) s) * φ_pos s) s := by
        have hsub : HasDerivAt (fun u => cgf id μ (u + 2 * t₀) - cgf id μ u)
            (deriv (cgf id μ) (s + 2 * t₀) - deriv (cgf id μ) s) s := hd1.sub hd0
        simpa only [φ_pos, mul_comm (Real.exp _)] using hsub.exp
      exact ⟨hexp_d, isMaxOn_iff.mp hs_p s hs_I⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ_pos) (s := Icc (-δ) 0)
      (C := L_pos) (fun s hs => (hderiv s hs).1.hasDerivWithinAt)
      (fun s hs => (hderiv s hs).2)
      (convex_Icc (-δ) 0) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    simpa only [Real.norm_eq_abs, sub_neg_eq_add, zero_add, abs_of_nonneg hδ0] using hmvt
  have hφ_neg_diff : |φ_neg (-δ) - φ_neg 0| ≤ L_neg * δ := by
    have hderiv : ∀ s ∈ Icc (-δ) 0,
        HasDerivAt φ_neg ((deriv (cgf id μ) (s - 2 * t₀) - deriv (cgf id μ) s) * φ_neg s) s ∧
          ‖(deriv (cgf id μ) (s - 2 * t₀) - deriv (cgf id μ) s) * φ_neg s‖ ≤ L_neg := by
      intro s hs
      have hs_I : s ∈ Icc (-sstar) 0 := ⟨by linarith [hs.1], hs.2⟩
      have hs1 : s - 2 * t₀ ∈ interior (integrableExpSet id μ) :=
        hmem_μ _ ⟨by dsimp [t₀]; linarith [hs_I.1], by dsimp [t₀]; linarith [hs_I.2]⟩
      have hs0 : s ∈ interior (integrableExpSet id μ) :=
        hmem_μ _ ⟨by linarith [hs_I.1], by linarith [hs_I.2]⟩
      have hd1 : HasDerivAt (fun u => cgf id μ (u - 2 * t₀)) (deriv (cgf id μ) (s - 2 * t₀)) s := by
        have h := (analyticOnNhd_iteratedDeriv_cgf id μ 0 (s - 2 * t₀) hs1).differentiableAt.hasDerivAt
        rw [iteratedDeriv_zero] at h
        simpa [Function.comp_def] using h.comp s ((hasDerivAt_id s).sub_const (2 * t₀))
      have hd0 : HasDerivAt (cgf id μ) (deriv (cgf id μ) s) s := by
        have h := (analyticOnNhd_iteratedDeriv_cgf id μ 0 s hs0).differentiableAt.hasDerivAt
        rwa [iteratedDeriv_zero] at h
      have hexp_d : HasDerivAt φ_neg
          ((deriv (cgf id μ) (s - 2 * t₀) - deriv (cgf id μ) s) * φ_neg s) s := by
        have hsub : HasDerivAt (fun u => cgf id μ (u - 2 * t₀) - cgf id μ u)
            (deriv (cgf id μ) (s - 2 * t₀) - deriv (cgf id μ) s) s := hd1.sub hd0
        simpa only [φ_neg, mul_comm (Real.exp _)] using hsub.exp
      exact ⟨hexp_d, isMaxOn_iff.mp hs_n s hs_I⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ_neg) (s := Icc (-δ) 0)
      (C := L_neg) (fun s hs => (hderiv s hs).1.hasDerivWithinAt)
      (fun s hs => (hderiv s hs).2)
      (convex_Icc (-δ) 0) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
    simpa only [Real.norm_eq_abs, sub_zero, abs_neg, abs_of_nonneg hδ0] using hmvt
  have hexp_d_bd : ∫ u, Real.exp (t₀ * d_fn u) ∂𝒰 ≤ Real.exp (C_b * t₀ * δ) := by
    have hae_le : ∀ᵐ u ∂𝒰, Real.exp (t₀ * d_fn u) ≤
        1 + ((Real.exp (2 * t₀ * lowerQuantile (μ.tilted (fun x => (0 : ℝ) * x)) u) -
            Real.exp (2 * t₀ * lowerQuantile (μ.tilted (fun x => -δ * x)) u)) +
          (Real.exp (-2 * t₀ * lowerQuantile (μ.tilted (fun x => -δ * x)) u) -
            Real.exp (-2 * t₀ * lowerQuantile (μ.tilted (fun x => (0 : ℝ) * x)) u))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hle := lowerQuantile_tilted_mono μ (by linarith : -δ ≤ (0 : ℝ)) hμ_negδ_int hμ_0_int hu
      have hamgm := exp_diff_sub_one_le_four_exp hle ht₀_pos.le
      dsimp [d_fn]; linarith
    have hmono := integral_mono_ae hexp_d_int hfour_int hae_le
    have hfour_val :
        (∫ u, (1 + ((Real.exp (2 * t₀ * lowerQuantile (μ.tilted (fun x => (0 : ℝ) * x)) u) -
            Real.exp (2 * t₀ * lowerQuantile (μ.tilted (fun x => -δ * x)) u)) +
          (Real.exp (-2 * t₀ * lowerQuantile (μ.tilted (fun x => -δ * x)) u) -
            Real.exp (-2 * t₀ * lowerQuantile (μ.tilted (fun x => (0 : ℝ) * x)) u)))) ∂𝒰) =
          1 + ((φ_pos 0 - φ_pos (-δ)) + (φ_neg (-δ) - φ_neg 0)) := by
      have ha : Integrable
          (fun u => Real.exp (2 * t₀ * lowerQuantile (μ.tilted (fun x => (0 : ℝ) * x)) u) -
            Real.exp (2 * t₀ * lowerQuantile (μ.tilted (fun x => -δ * x)) u)) 𝒰 :=
        h1_pos.1.sub h2_pos.1
      have hb : Integrable
          (fun u => Real.exp (-2 * t₀ * lowerQuantile (μ.tilted (fun x => -δ * x)) u) -
            Real.exp (-2 * t₀ * lowerQuantile (μ.tilted (fun x => (0 : ℝ) * x)) u)) 𝒰 :=
        h2_neg.1.sub h1_neg.1
      have hab : Integrable
          (fun u => (Real.exp (2 * t₀ * lowerQuantile (μ.tilted (fun x => (0 : ℝ) * x)) u) -
              Real.exp (2 * t₀ * lowerQuantile (μ.tilted (fun x => -δ * x)) u)) +
            (Real.exp (-2 * t₀ * lowerQuantile (μ.tilted (fun x => -δ * x)) u) -
              Real.exp (-2 * t₀ * lowerQuantile (μ.tilted (fun x => (0 : ℝ) * x)) u))) 𝒰 :=
        ha.add hb
      rw [integral_add (integrable_const (1 : ℝ)) hab, integral_const, probReal_univ, one_smul,
        integral_add ha hb, integral_sub h1_pos.1 h2_pos.1, integral_sub h2_neg.1 h1_neg.1,
        h1_pos.2, h2_pos.2, h1_neg.2, h2_neg.2]
      dsimp [φ_pos, φ_neg]
      rw [show -δ + -2 * t₀ = -δ - 2 * t₀ by ring, show (0 : ℝ) + -2 * t₀ = 0 - 2 * t₀ by ring]
    rw [hfour_val] at hmono
    have h1 : φ_pos 0 - φ_pos (-δ) ≤ L_pos * δ := (le_abs_self _).trans hφ_pos_diff
    have h2 : φ_neg (-δ) - φ_neg 0 ≤ L_neg * δ := (le_abs_self _).trans hφ_neg_diff
    have h3 : 1 + ((φ_pos 0 - φ_pos (-δ)) + (φ_neg (-δ) - φ_neg 0)) ≤ 1 + C_lip * δ := by
      dsimp [C_lip]; linarith
    have h4 : 1 + C_lip * δ ≤ Real.exp (C_b * t₀ * δ) := by
      have hc : C_b * t₀ * δ = C_lip * δ := by dsimp [C_b]; field_simp [ht₀_pos.ne']
      rw [hc]
      linarith [Real.add_one_le_exp (C_lip * δ)]
    exact hmono.trans (h3.trans h4)
  -- Step B: Apply `doob_maxPrefixProd_le_one` and `integral_rpow_le_two_of_doob` on `uniformInputMeasure`.
  let w_fn : ℝ → ℝ := fun u => Real.exp (t₀ * (d_fn u - C_b * δ))
  have hw_meas : Measurable w_fn :=
    Real.measurable_exp.comp (measurable_const.mul (hd_meas.sub_const _))
  let W : Fin m → (InputSite → ℝ) → ℝ := fun i ω => w_fn (ω (InputSite.bottom i))
  have hU_indep : iIndepFun (fun (i : InputSite) (ω : InputSite → ℝ) => ω i) uniformInputMeasure := by
    unfold uniformInputMeasure
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ => measurable_pi_apply _), Measure.map_id']
    congr; funext i
    exact ((measurePreserving_eval_infinitePi (fun _ : InputSite => 𝒰) i).map_eq).symm
  have hW_indep : iIndepFun W uniformInputMeasure :=
    (hU_indep.precomp (g := fun i : Fin m => InputSite.bottom i)
      (fun i j h => Fin.ext (InputSite.bottom.inj h))).comp
      (fun _ => w_fn) (fun _ => hw_meas)
  have hW_meas : ∀ i : Fin m, Measurable (W i) :=
    fun i => hw_meas.comp (measurable_pi_apply (InputSite.bottom i))
  have hW_pos : ∀ (i : Fin m) ω, 0 < W i ω := fun _ _ => Real.exp_pos _
  have hw_eq_mul : w_fn = fun u => Real.exp (-C_b * t₀ * δ) * Real.exp (t₀ * d_fn u) := by
    funext u; dsimp [w_fn]; rw [← Real.exp_add]; congr 1; ring
  have hw_int_𝒰 : Integrable w_fn 𝒰 := by
    rw [hw_eq_mul]; exact hexp_d_int.const_mul _
  have hw_mean_le : ∫ u, w_fn u ∂𝒰 ≤ 1 := by
    rw [hw_eq_mul, integral_const_mul]
    calc
      Real.exp (-C_b * t₀ * δ) * (∫ u, Real.exp (t₀ * d_fn u) ∂𝒰)
        ≤ Real.exp (-C_b * t₀ * δ) * Real.exp (C_b * t₀ * δ) :=
          mul_le_mul_of_nonneg_left hexp_d_bd (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hW_int : ∀ i : Fin m, Integrable (W i) uniformInputMeasure := fun i =>
    (measurePreserving_eval_infinitePi (fun _ : InputSite => 𝒰) (.bottom i)).integrable_comp_of_integrable
      hw_int_𝒰
  have hW_mean_le : ∀ i : Fin m, ∫ ω, W i ω ∂uniformInputMeasure ≤ 1 := fun i => by
    have hmp := (measurePreserving_eval_infinitePi (fun _ : InputSite => 𝒰) (.bottom i)).hasLaw
    have heq := hmp.integral_comp hw_meas.aestronglyMeasurable
    have hfn : (w_fn ∘ Function.eval (InputSite.bottom (i : ℕ))) = W i := rfl
    have hmeas_eq : (Measure.infinitePi fun _ : InputSite => 𝒰) = uniformInputMeasure := rfl
    rw [hfn, hmeas_eq] at heq
    rw [heq]
    exact hw_mean_le
  obtain ⟨hM_int, hM_doob⟩ :=
    doob_maxPrefixProd_le_one m W hW_indep hW_meas hW_pos hW_int hW_mean_le
  let M : (InputSite → ℝ) → ℝ := fun ω => maxPrefixProd m (fun i => W i ω)
  have hM_meas : Measurable M := (measurable_maxPrefixProd m).comp (Measurable.of_eval hW_meas)
  have hM_ge1 : ∀ ω, 1 ≤ M ω := fun ω => one_le_maxPrefixProd m _
  have hp_range : 0 ≤ 2 * δ / t₀ ∧ 2 * δ / t₀ ≤ 1 / 8 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ ht₀_pos]
    linarith
  obtain ⟨hM2_int, hM2_le⟩ :=
    integral_rpow_le_two_of_doob hM_meas hM_ge1 hM_int hM_doob hp_range.1 hp_range.2
  -- Step C: Pointwise path boundary comparison, quenched Jensen, and Cauchy–Schwarz.
  let Q₀ := fun ω => D.diniPathMeasure hC.monotoneOnGaps 0 0 ω m n
  let E_exit1 : (InputSite → ℝ) → ℝ :=
    fun ω => ∫ p, Real.exp (C_b * δ ^ 2 * (p.exit.1 : ℝ)) ∂Q₀ ω
  let E_exit2 : (InputSite → ℝ) → ℝ :=
    fun ω => ∫ p, Real.exp (2 * C_b * δ ^ 2 * (p.exit.1 : ℝ)) ∂Q₀ ω
  have hE1_meas : Measurable E_exit1 :=
    (measurable_integral_quenchedPathMeasure
      (fun p : UpRightPath m n => Real.exp (C_b * δ ^ 2 * (p.exit.1 : ℝ)))).comp
      ((D.measurable_transitionField (measurable_diniRoute hC.monotoneOnGaps)).comp
        (measurable_boundaryQuantileEnv_pc _ _))
  have hE2_meas : Measurable E_exit2 :=
    (measurable_integral_quenchedPathMeasure
      (fun p : UpRightPath m n => Real.exp (2 * C_b * δ ^ 2 * (p.exit.1 : ℝ)))).comp
      ((D.measurable_transitionField (measurable_diniRoute hC.monotoneOnGaps)).comp
        (measurable_boundaryQuantileEnv_pc _ _))
  have hE2_int : Integrable E_exit2 uniformInputMeasure := by
    refine (integrable_const (Real.exp (2 * C_b * δ ^ 2 * (m : ℝ)))).mono'
      hE2_meas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have hnn : 0 ≤ E_exit2 ω := integral_nonneg fun _ => (Real.exp_pos _).le
    have hbd : E_exit2 ω ≤ Real.exp (2 * C_b * δ ^ 2 * (m : ℝ)) := by
      have hm := integral_mono (μ := Q₀ ω) Integrable.of_finite Integrable.of_finite
        (fun p : UpRightPath m n => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (exit_fst_le p))
            (by positivity : 0 ≤ 2 * C_b * δ ^ 2)))
      simpa only [integral_const, probReal_univ, one_smul] using hm
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hbd
  have hE1_sq_le_E2 : ∀ ω, (E_exit1 ω) ^ 2 ≤ E_exit2 ω := fun ω => by
    have hcs := sq_integral_quenchedPathMeasure_le (D.diniTransitionField hC.monotoneOnGaps 0 0 ω)
      (fun p : UpRightPath m n => Real.exp (C_b * δ ^ 2 * (p.exit.1 : ℝ)))
    have hsq_eq : (fun p : UpRightPath m n => (Real.exp (C_b * δ ^ 2 * (p.exit.1 : ℝ))) ^ 2) =
        fun p => Real.exp (2 * C_b * δ ^ 2 * (p.exit.1 : ℝ)) := by
      funext p; rw [sq, ← Real.exp_add]; congr 1; ring
    rwa [hsq_eq] at hcs
  have hE1_sq_int : Integrable (fun ω => (E_exit1 ω) ^ 2) uniformInputMeasure := by
    refine hE2_int.mono' (hE1_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hE1_sq_le_E2 ω
  let F_M : (InputSite → ℝ) → ℝ := fun ω => (M ω) ^ (δ / t₀)
  have hFM_meas : Measurable F_M := hM_meas.pow_const (δ / t₀)
  have hFM_sq : (fun ω => (F_M ω) ^ 2) = fun ω => (M ω) ^ (2 * δ / t₀) := by
    funext ω
    dsimp [F_M]
    rw [← Real.rpow_natCast ((M ω) ^ (δ / t₀)) 2,
      ← Real.rpow_mul (zero_le_one.trans (hM_ge1 ω))]
    congr 1; ring
  have hFM_sq_int : Integrable (fun ω => (F_M ω) ^ 2) uniformInputMeasure := by
    rwa [hFM_sq]
  have hFM_sq_pos : 0 < ∫ ω, (F_M ω) ^ 2 ∂uniformInputMeasure := by
    have hge1 : ∀ ω, (1 : ℝ) ≤ (F_M ω) ^ 2 := fun ω => by
      rw [congrFun hFM_sq ω]
      exact Real.one_le_rpow (hM_ge1 ω) hp_range.1
    have hm := integral_mono (integrable_const (1 : ℝ)) hFM_sq_int hge1
    simp only [integral_const, probReal_univ, one_smul] at hm
    exact zero_lt_one.trans_le hm
  have hE1_ge1 : ∀ ω, 1 ≤ E_exit1 ω := fun ω => by
    have hm := integral_mono (μ := Q₀ ω) Integrable.of_finite Integrable.of_finite
      (fun p : UpRightPath m n => Real.one_le_exp (by positivity : 0 ≤ C_b * δ ^ 2 * (p.exit.1 : ℝ)))
    simpa only [integral_const, probReal_univ, one_smul] using hm
  have hE1_sq_pos : 0 < ∫ ω, (E_exit1 ω) ^ 2 ∂uniformInputMeasure := by
    have hm := integral_mono (integrable_const (1 : ℝ)) hE1_sq_int
      (fun ω => by nlinarith [hE1_ge1 ω])
    simp only [integral_const, probReal_univ, one_smul] at hm
    exact zero_lt_one.trans_le hm
  obtain ⟨hprod_int, hprod_cs⟩ :=
    integrable_and_integral_mul_le_sqrt_nonneg hFM_meas hE1_meas
      (fun ω => Real.rpow_nonneg (zero_le_one.trans (hM_ge1 ω)) _)
      (fun ω => zero_le_one.trans (hE1_ge1 ω))
      hFM_sq_int hE1_sq_int hFM_sq_pos hE1_sq_pos
  -- Pointwise comparison on `ae_inputLevels`:
  -- `exp(δ (H_{m,n} - H^{(-δ,0)}_{m,n})) ≤ F_M ω * E_exit1 ω`.
  have hae_bound : ∀ᵐ ω ∂uniformInputMeasure,
      Real.exp (δ * (D.coupledHeight 0 0 ω m n - D.coupledHeight (-δ) 0 ω m n)) ≤
        F_M ω * E_exit1 ω := by
    filter_upwards [ae_inputLevels] with ω hω
    let ωhat := boundaryQuantileEnvironment
      (μ.tilted (fun x => -δ * x)) (ν.tilted (fun y => (0 : ℝ) * y)) ω
    let ω₀ := boundaryQuantileEnvironment
      (μ.tilted (fun x => (0 : ℝ) * x)) (ν.tilted (fun y => (0 : ℝ) * y)) ω
    have hdom_hat := tilted_inputDomain_of_Ioo_pc hω hμ_negδ_int hν_0_int
    have hdom_0 := tilted_inputDomain_of_Ioo_pc hω hμ_0_int hν_0_int
    have hcmp := (D.path_boundary_comparison hC hdom_hat hdom_0
      (fun i j => (boundaryQuantileEnv_bulk_pc _ _ ω i j).trans
        (boundaryQuantileEnv_bulk_pc _ _ ω i j).symm) m n).2
    -- Identify `G (p.exit.1) (p.exit.2)` with `∑ i ∈ Finset.range p.exit.1, d_fn (ω (.bottom i))`.
    let S_walk : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, d_fn (ω (.bottom i))
    have h₀_eq (k : ℕ) :
        D.inputHeight ω₀ k 0 =
          height (fun i => lowerQuantile (μ.tilted (fun x => (0 : ℝ) * x)) (ω (.bottom i)))
            (fun j => lowerQuantile (ν.tilted (fun y => (0 : ℝ) * y)) (ω (.left j)))
            (fun i j => D.theta (ω (.bulk i j))) k 0 := rfl
    have hhat_eq (k : ℕ) :
        D.inputHeight ωhat k 0 =
          height (fun i => lowerQuantile (μ.tilted (fun x => -δ * x)) (ω (.bottom i)))
            (fun j => lowerQuantile (ν.tilted (fun y => (0 : ℝ) * y)) (ω (.left j)))
            (fun i j => D.theta (ω (.bulk i j))) k 0 := rfl
    have hG_bottom : ∀ k : ℕ, D.inputHeight ω₀ k 0 - D.inputHeight ωhat k 0 = S_walk k := by
      intro k
      induction k with
      | zero =>
        rw [h₀_eq 0, hhat_eq 0]
        simp [S_walk]
      | succ k ih =>
        have hstep : S_walk (k + 1) = S_walk k + d_fn (ω (.bottom k)) :=
          Finset.sum_range_succ _ k
        rw [hstep, ← ih, h₀_eq (k + 1), hhat_eq (k + 1), height_bottom_succ, height_bottom_succ,
          ← h₀_eq k, ← hhat_eq k]
        dsimp [d_fn]
        ring
    have hG_left : ∀ l : ℕ, D.inputHeight ω₀ 0 l - D.inputHeight ωhat 0 l = 0 := by
      intro l
      have hzl := D.coupledHeight_zero_left (0 : ℝ) (-δ) (0 : ℝ) ω l
      have h0_l : D.coupledHeight 0 0 ω 0 l = D.inputHeight ω₀ 0 l := rfl
      have hhat_l : D.coupledHeight (-δ) 0 ω 0 l = D.inputHeight ωhat 0 l := rfl
      rw [h0_l, hhat_l] at hzl
      linarith
    have hG_exit (p : UpRightPath m n) :
        D.inputHeight ω₀ p.exit.1 p.exit.2 - D.inputHeight ωhat p.exit.1 p.exit.2 =
          S_walk p.exit.1 := by
      rcases p.exit_on_axes with ⟨_, h0⟩ | ⟨h0, _⟩
      · rw [h0, hG_bottom]
      · rw [h0, hG_left]; simp [S_walk]
    have hH0_mn : D.inputHeight ω₀ m n = D.coupledHeight 0 0 ω m n := rfl
    have hHhat_mn : D.inputHeight ωhat m n = D.coupledHeight (-δ) 0 ω m n := rfl
    have htf0 :
        D.transitionField (D.diniRoute hC.monotoneOnGaps) ω₀ =
          D.diniTransitionField hC.monotoneOnGaps 0 0 ω := rfl
    have hQ0_eq :
        quenchedPathMeasure (D.transitionField (D.diniRoute hC.monotoneOnGaps) ω₀) m n =
          Q₀ ω :=
      congrArg (fun q => quenchedPathMeasure q m n) htf0
    have hint_eq :
        (∫ p, (D.inputHeight ω₀ p.exit.1 p.exit.2 - D.inputHeight ωhat p.exit.1 p.exit.2) ∂Q₀ ω) =
          ∫ p, S_walk p.exit.1 ∂Q₀ ω :=
      integral_congr_ae (ae_of_all _ hG_exit)
    have hcmp' :
        D.coupledHeight 0 0 ω m n - D.coupledHeight (-δ) 0 ω m n ≤
          ∫ p, S_walk p.exit.1 ∂Q₀ ω := by
      rw [← hint_eq, ← hH0_mn, ← hHhat_mn, ← hQ0_eq]
      exact hcmp
    -- Multiply by `δ ≥ 0`, exponentiate, apply quenched Jensen, and bound `S_walk k` via `M ω`.
    have hδ_mul :
        δ * (D.coupledHeight 0 0 ω m n - D.coupledHeight (-δ) 0 ω m n) ≤
          ∫ p, δ * S_walk p.exit.1 ∂Q₀ ω := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hcmp' hδ0
    have hjensen_raw := exp_integral_quenchedPathMeasure_le
      (D.diniTransitionField hC.monotoneOnGaps 0 0 ω)
      (fun p : UpRightPath m n => δ * S_walk p.exit.1)
    have hQ0_def :
        quenchedPathMeasure (D.diniTransitionField hC.monotoneOnGaps 0 0 ω) m n = Q₀ ω := rfl
    rw [hQ0_def] at hjensen_raw
    have hjensen := (Real.exp_le_exp.mpr hδ_mul).trans hjensen_raw
    -- Bound `Real.exp (δ * S_walk k) ≤ F_M ω * Real.exp (C_b * δ^2 * k)` for every `k ≤ m`.
    have hS_bound : ∀ {k : ℕ}, k ≤ m →
        Real.exp (δ * S_walk k) ≤ F_M ω * Real.exp (C_b * δ ^ 2 * (k : ℝ)) := by
      intro k hk
      have hprod_eq :
          (∏ i : Fin m, if (i : ℕ) < k then W i ω else 1) =
            Real.exp (t₀ * (S_walk k - C_b * δ * (k : ℝ))) := by
        have hfin :
            (∏ i : Fin m, if (i : ℕ) < k then W i ω else 1) =
              ∏ j ∈ Finset.range m, (if j < k then w_fn (ω (.bottom j)) else 1) :=
          Fin.prod_univ_eq_prod_range (fun j => if j < k then w_fn (ω (.bottom j)) else 1) m
        rw [hfin, ← Finset.prod_filter]
        have hfilt : (Finset.range m).filter (· < k) = Finset.range k := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
        dsimp [w_fn]
        rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        dsimp [S_walk]
        congr 2; ring
      have hle_M : Real.exp (t₀ * (S_walk k - C_b * δ * (k : ℝ))) ≤ M ω := by
        rw [← hprod_eq]
        exact prefix_prod_le_maxPrefixProd m (fun i => W i ω) (fun i => (hW_pos i ω).le) hk
      have hrpow_le := Real.rpow_le_rpow (Real.exp_pos _).le hle_M
        (div_nonneg hδ0 ht₀_pos.le)
      have hexp_rpow :
          (Real.exp (t₀ * (S_walk k - C_b * δ * (k : ℝ)))) ^ (δ / t₀) =
            Real.exp (δ * S_walk k - C_b * δ ^ 2 * (k : ℝ)) := by
        rw [← Real.exp_mul]
        congr 1
        field_simp [ht₀_pos.ne']
      rw [hexp_rpow] at hrpow_le
      have hmul := mul_le_mul_of_nonneg_right hrpow_le (Real.exp_pos (C_b * δ ^ 2 * (k : ℝ))).le
      have hcancel :
          Real.exp (δ * S_walk k - C_b * δ ^ 2 * (k : ℝ)) * Real.exp (C_b * δ ^ 2 * (k : ℝ)) =
            Real.exp (δ * S_walk k) := by
        rw [← Real.exp_add]; congr 1; ring
      rwa [hcancel] at hmul
    have hq_mono := integral_mono (μ := Q₀ ω) Integrable.of_finite Integrable.of_finite
      (fun p : UpRightPath m n => hS_bound (exit_fst_le p))
    rw [integral_const_mul] at hq_mono
    exact hjensen.trans hq_mono
  have hLHS_meas : Measurable
      (fun ω => Real.exp (δ * (D.coupledHeight 0 0 ω m n - D.coupledHeight (-δ) 0 ω m n))) :=
    Real.measurable_exp.comp
      (measurable_const.mul ((D.measurable_coupledHeight 0 0 m n).sub
        (D.measurable_coupledHeight (-δ) 0 m n)))
  have hLHS_int : Integrable
      (fun ω => Real.exp (δ * (D.coupledHeight 0 0 ω m n - D.coupledHeight (-δ) 0 ω m n)))
      uniformInputMeasure := by
    refine hprod_int.mono' hLHS_meas.aestronglyMeasurable ?_
    filter_upwards [hae_bound] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact hω
  refine ⟨hLHS_int, hE2_int, ?_⟩
  have hint_mono := integral_mono_ae hLHS_int hprod_int hae_bound
  have hE1_le_E2_int :
      (∫ ω, (E_exit1 ω) ^ 2 ∂uniformInputMeasure) ≤ ∫ ω, E_exit2 ω ∂uniformInputMeasure :=
    integral_mono hE1_sq_int hE2_int hE1_sq_le_E2
  have hFM_le_2 : (∫ ω, (F_M ω) ^ 2 ∂uniformInputMeasure) ≤ 2 := by
    rwa [hFM_sq]
  have hE2_int_nn : 0 ≤ ∫ ω, E_exit2 ω ∂uniformInputMeasure :=
    integral_nonneg fun _ => integral_nonneg fun _ => (Real.exp_pos _).le
  calc
    (∫ ω, Real.exp (δ * (D.coupledHeight 0 0 ω m n - D.coupledHeight (-δ) 0 ω m n))
        ∂uniformInputMeasure)
      ≤ ∫ ω, F_M ω * E_exit1 ω ∂uniformInputMeasure := hint_mono
    _ ≤ Real.sqrt ((∫ ω, (F_M ω) ^ 2 ∂uniformInputMeasure) *
          (∫ ω, (E_exit1 ω) ^ 2 ∂uniformInputMeasure)) := hprod_cs
    _ ≤ Real.sqrt (2 * ∫ ω, E_exit2 ω ∂uniformInputMeasure) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul hFM_le_2 hE1_le_E2_int hE1_sq_pos.le (by norm_num)
    _ = Real.sqrt 2 * Real.sqrt (∫ ω, E_exit2 ω ∂uniformInputMeasure) :=
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _

/-- Direct manuscript specialization of Lemma `lem:tails-boundary` under `PC`
(`lem:convexity-hierarchy`, `lem:tails-boundary`). -/
theorem coupled_boundary_perturbation_mgf_le
    (hPC : D.PolymerConvexOnGaps)
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν)) :
    ∃ C_b > 0, ∃ δ_b > 0,
      ∀ (m n : ℕ) {δ : ℝ}, 0 ≤ δ → δ ≤ δ_b →
        Integrable
            (fun ω => Real.exp (δ * (D.coupledHeight 0 0 ω m n - D.coupledHeight (-δ) 0 ω m n)))
            uniformInputMeasure ∧
          Integrable
            (fun ω => ∫ p, Real.exp (2 * C_b * δ ^ 2 * (p.exit.1 : ℝ))
              ∂D.diniPathMeasure hPC.monotoneOnGaps 0 0 ω m n)
            uniformInputMeasure ∧
          (∫ ω, Real.exp (δ * (D.coupledHeight 0 0 ω m n - D.coupledHeight (-δ) 0 ω m n))
              ∂uniformInputMeasure) ≤
            Real.sqrt 2 *
              Real.sqrt
                (∫ ω, ∫ p, Real.exp (2 * C_b * δ ^ 2 * (p.exit.1 : ℝ))
                  ∂D.diniPathMeasure hPC.monotoneOnGaps 0 0 ω m n ∂uniformInputMeasure) := by
  have hC : D.ConvexOnGaps := hPC.approxPolymerConvexOnGaps.convexOnGaps
  have hM_eq : hC.monotoneOnGaps = hPC.monotoneOnGaps := Subsingleton.elim _ _
  have hdom_μ : 0 ∈ interior (integrableExpSet id μ) := by
    rw [interior_inter] at hdom
    exact hdom.1
  simpa only [hM_eq] using D.coupled_boundary_perturbation_mgf_le_of_convex hC hdom_μ

end ConditionalUpdate

end LatticeGrowth
