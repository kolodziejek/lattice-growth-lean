module

public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform cubic Taylor expansion of the Rains–EJS exit cumulant combination

This module proves the scalar signed-step second-finite-difference remainder bound and instantiates
it with mathlib's cumulant-generating functions `cgf id μ` and `cgf id ν` to obtain the uniform
cubic expansion `eq:tails-exit-expansion` for `Λ_{k,n,s}(ε)` (`eq:defLambda`, `eq:Delta_s`).
-/

public section

open MeasureTheory ProbabilityTheory Set Real

namespace LatticeGrowth

/-- Second forward finite difference `D_h^2 f(x) = f(x + 2h) - 2f(x + h) + f(x)` with signed step
`h : ℝ` (`eq:defLambda`). -/
@[expose] def secondDiff (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  f (x + 2 * h) - 2 * f (x + h) + f x

/-- The second forward finite difference vanishes at zero step `h = 0` (`eq:defLambda`). -/
@[simp] theorem secondDiff_zero (f : ℝ → ℝ) (x : ℝ) : secondDiff f x 0 = 0 := by
  simp [secondDiff]
  ring

/-- Explicit expansion of the negative vertical step `-D_{-ε}^2 f(-s)` appearing in
`eq:defLambda`. -/
theorem neg_secondDiff_neg (f : ℝ → ℝ) (s ε : ℝ) :
    -secondDiff f (-s) (-ε) = 2 * f (-s - ε) - f (-s - 2 * ε) - f (-s) := by
  unfold secondDiff
  rw [show -s + 2 * (-ε) = -s - 2 * ε by ring, show -s + (-ε) = -s - ε by ring]
  ring

/-- Monotonicity helper on `[0, 1]`: a function vanishing at `0` with nonnegative derivative on
`[0, 1]` is nonnegative on `[0, 1]`. -/
private theorem nonneg_on_unit_of_hasDerivAt_nonneg {ϕ ϕ' : ℝ → ℝ} (h0 : ϕ 0 = 0)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt ϕ (ϕ' u) u)
    (hge : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ϕ' u) :
    ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ϕ u := by
  have hcont : ContinuousOn ϕ (Icc 0 1) :=
    fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ ϕ (interior (Icc 0 1)) :=
    fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
  have hle := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv hcont hdiff (C := 0)
    (fun u hu => by rw [(hd u (interior_subset hu)).deriv]; exact hge u (interior_subset hu))
  intro u hu
  have h := hle 0 ⟨le_rfl, zero_le_one⟩ u hu hu.1
  linarith

/-- Comparison helper on `[0, 1]`: if `g 0 = 0`, `B 0 = 0`, and `|g'| ≤ B'` on `[0, 1]`, then
`|g| ≤ B` on `[0, 1]`. -/
private theorem abs_le_on_unit_of_hasDerivAt_abs_le {g g' B B' : ℝ → ℝ}
    (hg0 : g 0 = 0) (hB0 : B 0 = 0)
    (hdg : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' u) u)
    (hdB : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt B (B' u) u)
    (hbd : ∀ u ∈ Icc (0 : ℝ) 1, |g' u| ≤ B' u) :
    ∀ u ∈ Icc (0 : ℝ) 1, |g u| ≤ B u := by
  have hsub := nonneg_on_unit_of_hasDerivAt_nonneg (ϕ := fun u => B u - g u)
    (ϕ' := fun u => B' u - g' u) (by simp [hg0, hB0])
    (fun u hu => (hdB u hu).sub (hdg u hu))
    (fun u hu => by linarith [(le_abs_self (g' u)).trans (hbd u hu)])
  have hadd := nonneg_on_unit_of_hasDerivAt_nonneg (ϕ := fun u => B u + g u)
    (ϕ' := fun u => B' u + g' u) (by simp [hg0, hB0])
    (fun u hu => (hdB u hu).add (hdg u hu))
    (fun u hu => by linarith [(neg_le_abs (g' u)).trans (hbd u hu)])
  intro u hu
  exact abs_le.mpr ⟨by linarith [hadd u hu], by linarith [hsub u hu]⟩

/-- Quadratic Taylor remainder bound with signed step `t : ℝ` when the first three derivatives
exist and `|f'''| ≤ M` on the unordered segment `uIcc x (x + t)` (`eq:tails-exit-expansion`). -/
theorem abs_sub_quadratic_taylor_le {f : ℝ → ℝ} {x t M : ℝ}
    (hd : ∀ n < 3, ∀ z ∈ uIcc x (x + t), DifferentiableAt ℝ (iteratedDeriv n f) z)
    (hM : ∀ z ∈ uIcc x (x + t), |iteratedDeriv 3 f z| ≤ M) :
    |f (x + t) - f x - t * deriv f x - (1 / 2) * iteratedDeriv 2 f x * t ^ 2| ≤
      M / 6 * |t| ^ 3 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x left_mem_uIcc)
  have hmem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : x + u * t ∈ uIcc x (x + t) := by
    have heq : x + u * t = (1 - u) * x + u * (x + t) := by ring
    rw [heq]
    exact (convex_uIcc x (x + t)) left_mem_uIcc right_mem_uIcc
      (by linarith [hu.2]) hu.1 (by ring)
  have hcomp (n : ℕ) (hn : n < 3) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun v => iteratedDeriv n f (x + v * t))
        (iteratedDeriv (n + 1) f (x + u * t) * t) u := by
    have hz : DifferentiableAt ℝ (iteratedDeriv n f) (x + u * t) := hd n hn _ (hmem u hu)
    have h1 : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f (x + u * t)) (x + u * t) := by
      rw [iteratedDeriv_succ]
      exact hz.hasDerivAt
    have h2 : HasDerivAt (fun v : ℝ => x + v * t) t u := by
      simpa using ((hasDerivAt_id u).mul_const t).const_add x
    exact h1.comp u h2
  let g₂ : ℝ → ℝ := fun u => t ^ 2 * (iteratedDeriv 2 f (x + u * t) - iteratedDeriv 2 f x)
  let g₁ : ℝ → ℝ := fun u => t * (deriv f (x + u * t) - deriv f x) - t ^ 2 * iteratedDeriv 2 f x * u
  let g₀ : ℝ → ℝ := fun u =>
    f (x + u * t) - f x - t * deriv f x * u - (1 / 2) * iteratedDeriv 2 f x * t ^ 2 * u ^ 2
  let B₂ : ℝ → ℝ := fun u => M * |t| ^ 3 * u
  let B₁ : ℝ → ℝ := fun u => M * |t| ^ 3 * u ^ 2 / 2
  let B₀ : ℝ → ℝ := fun u => M * |t| ^ 3 * u ^ 3 / 6
  have hstep₂ : ∀ u ∈ Icc (0 : ℝ) 1, |g₂ u| ≤ B₂ u := by
    refine abs_le_on_unit_of_hasDerivAt_abs_le
      (g' := fun u => t ^ 2 * (iteratedDeriv 3 f (x + u * t) * t))
      (B' := fun _ => M * |t| ^ 3)
      (by simp [g₂]) (by simp [B₂]) ?_ ?_ ?_
    · intro u hu
      have h := ((hcomp 2 (by omega) u hu).sub_const (iteratedDeriv 2 f x)).const_mul (t ^ 2)
      simpa [g₂] using h
    · intro u _
      simpa [B₂] using (hasDerivAt_id u).const_mul (M * |t| ^ 3)
    · intro u hu
      rw [abs_mul, abs_mul, abs_pow]
      have h3 := hM (x + u * t) (hmem u hu)
      calc
        |t| ^ 2 * (|iteratedDeriv 3 f (x + u * t)| * |t|)
          = |t| ^ 3 * |iteratedDeriv 3 f (x + u * t)| := by ring
        _ ≤ |t| ^ 3 * M := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = M * |t| ^ 3 := by ring
  have hstep₁ : ∀ u ∈ Icc (0 : ℝ) 1, |g₁ u| ≤ B₁ u := by
    refine abs_le_on_unit_of_hasDerivAt_abs_le (by simp [g₁]) (by simp [B₁]) ?_ ?_ hstep₂
    · intro u hu
      have h1 := hcomp 1 (by omega) u hu
      simp only [iteratedDeriv_one] at h1
      have h : HasDerivAt g₁
          (t * (iteratedDeriv 2 f (x + u * t) * t) - t ^ 2 * iteratedDeriv 2 f x * 1) u :=
        ((h1.sub_const (deriv f x)).const_mul t).sub
          ((hasDerivAt_id u).const_mul (t ^ 2 * iteratedDeriv 2 f x))
      refine h.congr_deriv ?_
      dsimp [g₂]
      ring
    · intro u _
      have h : HasDerivAt B₁ (M * |t| ^ 3 * ((2 : ℕ) * u ^ (2 - 1)) / 2) u :=
        (((hasDerivAt_pow 2 u).const_mul (M * |t| ^ 3)).div_const 2)
      refine h.congr_deriv ?_
      dsimp [B₂]
      ring
  have hstep₀ : ∀ u ∈ Icc (0 : ℝ) 1, |g₀ u| ≤ B₀ u := by
    refine abs_le_on_unit_of_hasDerivAt_abs_le (by simp [g₀]) (by simp [B₀]) ?_ ?_ hstep₁
    · intro u hu
      have h0 := hcomp 0 (by omega) u hu
      simp only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] at h0
      have h : HasDerivAt g₀
          (deriv f (x + u * t) * t - t * deriv f x * 1 -
            (1 / 2) * iteratedDeriv 2 f x * t ^ 2 * ((2 : ℕ) * u ^ (2 - 1))) u :=
        (((h0.sub_const (f x)).sub ((hasDerivAt_id u).const_mul (t * deriv f x))).sub
          ((hasDerivAt_pow 2 u).const_mul ((1 / 2) * iteratedDeriv 2 f x * t ^ 2)))
      refine h.congr_deriv ?_
      dsimp [g₁]
      ring
    · intro u _
      have h : HasDerivAt B₀ (M * |t| ^ 3 * ((3 : ℕ) * u ^ (3 - 1)) / 6) u :=
        (((hasDerivAt_pow 3 u).const_mul (M * |t| ^ 3)).div_const 6)
      refine h.congr_deriv ?_
      dsimp [B₁]
      ring
  have h1 := hstep₀ 1 ⟨zero_le_one, le_rfl⟩
  have hg₀1 : g₀ 1 = f (x + t) - f x - t * deriv f x - (1 / 2) * iteratedDeriv 2 f x * t ^ 2 := by
    dsimp [g₀]
    rw [one_mul]
    ring
  have hB₀1 : B₀ 1 = M / 6 * |t| ^ 3 := by
    dsimp [B₀]
    ring
  rwa [hg₀1, hB₀1] at h1

/-- Scalar second-finite-difference cubic remainder estimate for signed step `h : ℝ` when the third
derivative is bounded by `M` on `uIcc x (x + 2 * h)` (`eq:tails-exit-expansion`). -/
theorem abs_secondDiff_sub_iteratedDeriv_two_le {f : ℝ → ℝ} {x h M : ℝ}
    (hd : ∀ n < 3, ∀ z ∈ uIcc x (x + 2 * h), DifferentiableAt ℝ (iteratedDeriv n f) z)
    (hM : ∀ z ∈ uIcc x (x + 2 * h), |iteratedDeriv 3 f z| ≤ M) :
    |secondDiff f x h - iteratedDeriv 2 f x * h ^ 2| ≤ (5 / 3) * M * |h| ^ 3 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x left_mem_uIcc)
  have hmid : x + h ∈ uIcc x (x + 2 * h) := by
    have heq : x + h = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (x + 2 * h) := by
      simp only [smul_eq_mul]
      ring
    rw [heq]
    exact (convex_uIcc x (x + 2 * h)) left_mem_uIcc right_mem_uIcc
      (by norm_num) (by norm_num) (by norm_num)
  have hsub : uIcc x (x + h) ⊆ uIcc x (x + 2 * h) :=
    uIcc_subset_uIcc left_mem_uIcc hmid
  have h2 := abs_sub_quadratic_taylor_le (f := f) (x := x) (t := 2 * h) (M := M) hd hM
  have h1 := abs_sub_quadratic_taylor_le (f := f) (x := x) (t := h) (M := M)
    (fun n hn z hz => hd n hn z (hsub hz)) (fun z hz => hM z (hsub hz))
  let R₂ := f (x + 2 * h) - f x - (2 * h) * deriv f x -
    (1 / 2) * iteratedDeriv 2 f x * (2 * h) ^ 2
  let R₁ := f (x + h) - f x - h * deriv f x - (1 / 2) * iteratedDeriv 2 f x * h ^ 2
  have hdecomp : secondDiff f x h - iteratedDeriv 2 f x * h ^ 2 = R₂ - 2 * R₁ := by
    dsimp [secondDiff, R₂, R₁]
    ring
  rw [hdecomp]
  have habs2 : |2 * h| ^ 3 = 8 * |h| ^ 3 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  calc
    |R₂ - 2 * R₁| ≤ |R₂| + |2 * R₁| := abs_sub _ _
    _ = |R₂| + 2 * |R₁| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ M / 6 * |2 * h| ^ 3 + 2 * (M / 6 * |h| ^ 3) := by
        gcongr
    _ = (5 / 3) * M * |h| ^ 3 := by
        rw [habs2]
        ring

/-- Explicit negative-step specialization of `abs_secondDiff_sub_iteratedDeriv_two_le` for the
vertical difference `2 f(-s - ε) - f(-s - 2ε) - f(-s) = -D_{-ε}^2 f(-s)` with `0 ≤ ε`, matching the
second expansion display preceding `eq:tails-exit-expansion`. -/
theorem abs_neg_secondDiff_neg_add_iteratedDeriv_two_le {f : ℝ → ℝ} {s ε M : ℝ}
    (hε : 0 ≤ ε)
    (hd : ∀ n < 3, ∀ z ∈ uIcc (-s) (-s - 2 * ε), DifferentiableAt ℝ (iteratedDeriv n f) z)
    (hM : ∀ z ∈ uIcc (-s) (-s - 2 * ε), |iteratedDeriv 3 f z| ≤ M) :
    |(2 * f (-s - ε) - f (-s - 2 * ε) - f (-s)) - (-iteratedDeriv 2 f (-s) * ε ^ 2)| ≤
      (5 / 3) * M * ε ^ 3 := by
  have hseg : uIcc (-s) (-s + 2 * (-ε)) = uIcc (-s) (-s - 2 * ε) := by
    congr 1
    ring
  have h := abs_secondDiff_sub_iteratedDeriv_two_le (f := f) (x := -s) (h := -ε) (M := M)
    (by rwa [hseg]) (by rwa [hseg])
  have heq : (2 * f (-s - ε) - f (-s - 2 * ε) - f (-s)) - (-iteratedDeriv 2 f (-s) * ε ^ 2) =
      -(secondDiff f (-s) (-ε) - iteratedDeriv 2 f (-s) * (-ε) ^ 2) := by
    rw [← neg_secondDiff_neg]
    ring
  rw [heq, abs_neg]
  simpa only [abs_neg, abs_of_nonneg hε] using h

/-- Every iterated derivative of `cgf X η` is analytic on a neighborhood of
`interior (integrableExpSet X η)` (`eq:tilts`, `eq:tails-exit-expansion`). -/
theorem analyticOnNhd_iteratedDeriv_cgf {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (η : Measure Ω) (n : ℕ) :
    AnalyticOnNhd ℝ (iteratedDeriv n (cgf X η)) (interior (integrableExpSet X η)) := by
  rw [iteratedDeriv_eq_iterate]
  exact analyticOnNhd_cgf.iterated_deriv n

/-- Uniform bound on `|iteratedDeriv n (cgf X η)|` over any compact subset
`K ⊆ interior (integrableExpSet X η)`, obtained from analyticity of `cgf` and compactness
(`eq:tails-exit-expansion`). -/
theorem exists_iteratedDeriv_cgf_bound_of_isCompact {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (η : Measure Ω) {K : Set ℝ} (hK : IsCompact K)
    (hsub : K ⊆ interior (integrableExpSet X η)) (n : ℕ) :
    ∃ M ≥ 0, ∀ t ∈ K, |iteratedDeriv n (cgf X η) t| ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ ht => False.elim ht⟩
  have hcont : ContinuousOn (fun t => |iteratedDeriv n (cgf X η) t|) K := by
    intro t ht
    exact ((analyticOnNhd_iteratedDeriv_cgf X η n t (hsub ht)).continuousAt.norm).continuousWithinAt
  obtain ⟨t₀, ht₀, hmax⟩ := hK.exists_isMaxOn hne hcont
  exact ⟨|iteratedDeriv n (cgf X η) t₀|, abs_nonneg _, fun t ht => isMaxOn_iff.mp hmax t ht⟩

/-- The Rains–EJS cumulant combination
`Λ_{k,n,s}(ε) = (k / 2) D_ε^2 K_μ(s) - (n / 2) D_{-ε}^2 K_ν(-s)` (`eq:defLambda`). -/
@[expose] noncomputable def exitCGFLambda (μ ν : Measure ℝ) (k n : ℕ) (s ε : ℝ) : ℝ :=
  (k : ℝ) / 2 * secondDiff (cgf id μ) s ε -
    (n : ℝ) / 2 * secondDiff (cgf id ν) (-s) (-ε)

/-- The tilted cumulant curvature imbalance `Δ_s(k, n) = k K_μ''(s) - n K_ν''(-s)`
(`eq:Delta_s`). -/
@[expose] noncomputable def cgfImbalance (μ ν : Measure ℝ) (s : ℝ) (k n : ℕ) : ℝ :=
  (k : ℝ) * iteratedDeriv 2 (cgf id μ) s -
    (n : ℝ) * iteratedDeriv 2 (cgf id ν) (-s)

/-- Horizontal shift identity `Δ_s(m - h, n) = Δ_s(m, n) - h K_μ''(s)` for `h ≤ m`, used to
rewrite `Δ_s(m - h, n) = -K_μ''(s) (h - d_s(m, n))` in `lem:tails-exit` and
`prop:variance-master` (`eq:Delta_s`, `eq:ds_def`). -/
theorem cgfImbalance_sub_left (μ ν : Measure ℝ) (s : ℝ) {m h : ℕ} (n : ℕ) (hh : h ≤ m) :
    cgfImbalance μ ν s (m - h) n =
      cgfImbalance μ ν s m n - (h : ℝ) * iteratedDeriv 2 (cgf id μ) s := by
  unfold cgfImbalance
  rw [Nat.cast_sub hh]
  ring

/-- The cumulant combination `Λ_{k,n,s}(ε)` vanishes at `ε = 0`
(`eq:defLambda`, `eq:tails-exit-expansion`). -/
@[simp] theorem exitCGFLambda_zero (μ ν : Measure ℝ) (k n : ℕ) (s : ℝ) :
    exitCGFLambda μ ν k n s 0 = 0 := by
  simp [exitCGFLambda]

/-- Equivalence of `exitCGFLambda` with the expanded manuscript display `eq:defLambda`. -/
theorem exitCGFLambda_eq (μ ν : Measure ℝ) (k n : ℕ) (s ε : ℝ) :
    exitCGFLambda μ ν k n s ε =
      (k : ℝ) / 2 * (cgf id μ (s + 2 * ε) - 2 * cgf id μ (s + ε) + cgf id μ s) +
        (n : ℝ) / 2 * (2 * cgf id ν (-s - ε) - cgf id ν (-s - 2 * ε) - cgf id ν (-s)) := by
  unfold exitCGFLambda secondDiff
  rw [show -s + 2 * (-ε) = -s - 2 * ε by ring, show -s + (-ε) = -s - ε by ring]
  ring

/-- Uniform two-sided cubic Taylor remainder estimate for `Λ_{k,n,s}(ε)` on any compact interval
`[u, v]` (not necessarily containing `0`) inside the opposite-tilt domain
`𝒥 = int (𝒟(μ) ∩ (-𝒟(ν)))`, valid whenever `0 ≤ ε`, `u ≤ s`, and `s + 2ε ≤ v`
(`eq:J_def`, `eq:defLambda`, `eq:Delta_s`, `eq:tails-exit-expansion`). -/
theorem exists_exitCGFLambda_cubic_bound_of_subset {μ ν : Measure ℝ} {u v : ℝ}
    (hJ : Icc u v ⊆
      interior (integrableExpSet id μ ∩ (fun t : ℝ => -t) ⁻¹' integrableExpSet id ν)) :
    ∃ C > 0, ∀ {s ε : ℝ} (k n : ℕ),
      0 ≤ ε → u ≤ s → s + 2 * ε ≤ v →
      |exitCGFLambda μ ν k n s ε - (1 / 2) * cgfImbalance μ ν s k n * ε ^ 2| ≤
        C * ((k : ℝ) + (n : ℝ)) * ε ^ 3 := by
  have hμ : Icc u v ⊆ interior (integrableExpSet id μ) := by
    intro t ht
    have h := hJ ht
    rw [interior_inter] at h
    exact h.1
  have hν : Icc (-v) (-u) ⊆ interior (integrableExpSet id ν) := by
    intro t ht
    have hneg : -t ∈ Icc u v := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h := hJ hneg
    rw [interior_inter] at h
    have h' : -(-t) ∈ interior (integrableExpSet id ν) :=
      (Homeomorph.neg ℝ).isOpenMap.interior_preimage_subset_preimage_interior h.2
    simpa only [neg_neg] using h'
  obtain ⟨Mμ, hMμ0, hMμ⟩ :=
    exists_iteratedDeriv_cgf_bound_of_isCompact id μ isCompact_Icc hμ 3
  obtain ⟨Mν, hMν0, hMν⟩ :=
    exists_iteratedDeriv_cgf_bound_of_isCompact id ν isCompact_Icc hν 3
  let C : ℝ := (5 / 6) * (Mμ + Mν) + 1
  have hCpos : 0 < C := by
    dsimp [C]
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro s ε k n hε hus hsv
  have hsegμ : uIcc s (s + 2 * ε) ⊆ Icc u v :=
    uIcc_subset_Icc ⟨hus, by linarith⟩ ⟨by linarith, hsv⟩
  have hsegν : uIcc (-s) (-s + 2 * (-ε)) ⊆ Icc (-v) (-u) :=
    uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hdiffμ := abs_secondDiff_sub_iteratedDeriv_two_le (f := cgf id μ) (x := s) (h := ε)
    (M := Mμ)
    (fun m _ z hz => (analyticOnNhd_iteratedDeriv_cgf id μ m z (hμ (hsegμ hz))).differentiableAt)
    (fun z hz => hMμ z (hsegμ hz))
  have hdiffν := abs_secondDiff_sub_iteratedDeriv_two_le (f := cgf id ν) (x := -s) (h := -ε)
    (M := Mν)
    (fun m _ z hz => (analyticOnNhd_iteratedDeriv_cgf id ν m z (hν (hsegν hz))).differentiableAt)
    (fun z hz => hMν z (hsegν hz))
  let Rμ := secondDiff (cgf id μ) s ε - iteratedDeriv 2 (cgf id μ) s * ε ^ 2
  let Rν := secondDiff (cgf id ν) (-s) (-ε) - iteratedDeriv 2 (cgf id ν) (-s) * (-ε) ^ 2
  have hsplit :
      exitCGFLambda μ ν k n s ε - (1 / 2) * cgfImbalance μ ν s k n * ε ^ 2 =
        (k : ℝ) / 2 * Rμ - (n : ℝ) / 2 * Rν := by
    dsimp [exitCGFLambda, cgfImbalance, Rμ, Rν]
    ring
  rw [hsplit]
  have habs_ε : |ε| = ε := abs_of_nonneg hε
  have habs_nε : |-ε| = ε := by rw [abs_neg, habs_ε]
  rw [habs_ε] at hdiffμ
  rw [habs_nε] at hdiffν
  have hk0 : 0 ≤ (k : ℝ) / 2 := by positivity
  have hn0 : 0 ≤ (n : ℝ) / 2 := by positivity
  have hRμ_le : |Rμ| ≤ 2 * C * ε ^ 3 := by
    refine hdiffμ.trans ?_
    have h1 : (5 / 3) * Mμ ≤ 2 * C := by dsimp [C]; linarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hRν_le : |Rν| ≤ 2 * C * ε ^ 3 := by
    refine hdiffν.trans ?_
    have h1 : (5 / 3) * Mν ≤ 2 * C := by dsimp [C]; linarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  calc
    |(k : ℝ) / 2 * Rμ - (n : ℝ) / 2 * Rν|
      ≤ |(k : ℝ) / 2 * Rμ| + |(n : ℝ) / 2 * Rν| := abs_sub _ _
    _ = (k : ℝ) / 2 * |Rμ| + (n : ℝ) / 2 * |Rν| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hk0, abs_of_nonneg hn0]
    _ ≤ (k : ℝ) / 2 * (2 * C * ε ^ 3) + (n : ℝ) / 2 * (2 * C * ε ^ 3) := by
        gcongr
    _ = C * ((k : ℝ) + (n : ℝ)) * ε ^ 3 := by
        ring

/-- Uniform cubic remainder bound for `Λ_{k,n,s}(ε)` on any symmetric compact interval `[-b, b]`
inside the exponential-moment interiors of `μ` and `ν`, valid whenever `0 ≤ ε` and
`|s| + 2ε ≤ b` (`eq:defLambda`, `eq:Delta_s`, `eq:tails-exit-expansion`). -/
theorem exists_exitCGFLambda_cubic_bound_of_Icc {μ ν : Measure ℝ} {b : ℝ}
    (hμ : Icc (-b) b ⊆ interior (integrableExpSet id μ))
    (hν : Icc (-b) b ⊆ interior (integrableExpSet id ν)) :
    ∃ C > 0, ∀ {s ε : ℝ} (k n : ℕ),
      0 ≤ ε → |s| + 2 * ε ≤ b →
      |exitCGFLambda μ ν k n s ε - (1 / 2) * cgfImbalance μ ν s k n * ε ^ 2| ≤
        C * ((k : ℝ) + (n : ℝ)) * ε ^ 3 := by
  have hJ : Icc (-b) b ⊆
      interior (integrableExpSet id μ ∩ (fun t : ℝ => -t) ⁻¹' integrableExpSet id ν) := by
    intro t ht
    rw [interior_inter]
    refine ⟨hμ ht, ?_⟩
    have hneg : -t ∈ interior (integrableExpSet id ν) :=
      hν ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage continuous_neg) hneg
  obtain ⟨C, hCpos, hC⟩ := exists_exitCGFLambda_cubic_bound_of_subset hJ
  refine ⟨C, hCpos, ?_⟩
  intro s ε k n hε hsb
  have hsI := abs_le.mp (by linarith : |s| ≤ b - 2 * ε)
  exact hC k n hε (by linarith [hsI.1]) (by linarith [hsI.2])

/-- Uniform two-sided cubic Taylor remainder estimate for `Λ_{k,n,s}(ε)` over `|s| ≤ a`,
`0 ≤ ε ≤ a / 2`, and all `k, n : ℕ`, assuming `[-2a, 2a]` lies inside the opposite-tilt domain
`𝒥 = int (𝒟(μ) ∩ (-𝒟(ν)))` (`eq:J_def`, `eq:defLambda`, `eq:Delta_s`,
`eq:tails-exit-expansion`). -/
theorem exists_exitCGFLambda_cubic_bound {μ ν : Measure ℝ} {a : ℝ}
    (hJ : Icc (-2 * a) (2 * a) ⊆
      interior (integrableExpSet id μ ∩ (fun t : ℝ => -t) ⁻¹' integrableExpSet id ν)) :
    ∃ C > 0, ∀ {s ε : ℝ} (k n : ℕ),
      |s| ≤ a → 0 ≤ ε → ε ≤ a / 2 →
      |exitCGFLambda μ ν k n s ε - (1 / 2) * cgfImbalance μ ν s k n * ε ^ 2| ≤
        C * ((k : ℝ) + (n : ℝ)) * ε ^ 3 := by
  obtain ⟨C, hCpos, hC⟩ := exists_exitCGFLambda_cubic_bound_of_subset hJ
  refine ⟨C, hCpos, ?_⟩
  intro s ε k n hs hε0 hεa
  have hsI := abs_le.mp hs
  exact hC k n hε0 (by linarith [hsI.1]) (by linarith [hsI.2])

/-- One-sided linear-in-`N` cubic bound `eq:tails-exit-expansion` on an arbitrary symmetric compact
interval `[-b, b]` inside the exponential-moment interiors of `μ` and `ν`, valid whenever
`0 ≤ ε`, `|s| + 2ε ≤ b`, and `k, n ≤ C₀ N` (`eq:defLambda`, `eq:Delta_s`,
`eq:tails-exit-expansion`). -/
theorem exists_exitCGFLambda_upper_bound_of_Icc {μ ν : Measure ℝ} {b C₀ : ℝ} (hC₀ : 0 < C₀)
    (hμ : Icc (-b) b ⊆ interior (integrableExpSet id μ))
    (hν : Icc (-b) b ⊆ interior (integrableExpSet id ν)) :
    ∃ C' > 0, ∀ {N s ε : ℝ} {k n : ℕ},
      0 ≤ ε → |s| + 2 * ε ≤ b →
      (k : ℝ) ≤ C₀ * N → (n : ℝ) ≤ C₀ * N →
      exitCGFLambda μ ν k n s ε ≤
        (1 / 2) * cgfImbalance μ ν s k n * ε ^ 2 + C' * N * ε ^ 3 := by
  obtain ⟨C, hCpos, hC⟩ := exists_exitCGFLambda_cubic_bound_of_Icc hμ hν
  refine ⟨2 * C * C₀, by positivity, ?_⟩
  intro N s ε k n hε0 hsb hkN hnN
  have hdiff :
      exitCGFLambda μ ν k n s ε - (1 / 2) * cgfImbalance μ ν s k n * ε ^ 2 ≤
        C * ((k : ℝ) + (n : ℝ)) * ε ^ 3 :=
    (le_abs_self _).trans (hC k n hε0 hsb)
  have hsum : (k : ℝ) + (n : ℝ) ≤ 2 * C₀ * N := by linarith
  have hscale : C * ((k : ℝ) + (n : ℝ)) * ε ^ 3 ≤ 2 * C * C₀ * N * ε ^ 3 := by
    calc
      C * ((k : ℝ) + (n : ℝ)) * ε ^ 3 ≤ C * (2 * C₀ * N) * ε ^ 3 := by
        gcongr
      _ = 2 * C * C₀ * N * ε ^ 3 := by ring
  linarith

/-- One-sided linear-in-`N` cubic bound `eq:tails-exit-expansion` on any compact interval
`[u, v]` (not necessarily containing `0`) inside `𝒥 = int (𝒟(μ) ∩ (-𝒟(ν)))`, valid whenever
`0 ≤ ε`, `u ≤ s`, `s + 2ε ≤ v`, and `k, n ≤ C₀ N` (`eq:J_def`, `eq:defLambda`, `eq:Delta_s`,
`eq:tails-exit-expansion`). -/
theorem exists_exitCGFLambda_upper_bound_of_subset {μ ν : Measure ℝ} {u v C₀ : ℝ} (hC₀ : 0 < C₀)
    (hJ : Icc u v ⊆
      interior (integrableExpSet id μ ∩ (fun t : ℝ => -t) ⁻¹' integrableExpSet id ν)) :
    ∃ C' > 0, ∀ {N s ε : ℝ} {k n : ℕ},
      0 ≤ ε → u ≤ s → s + 2 * ε ≤ v →
      (k : ℝ) ≤ C₀ * N → (n : ℝ) ≤ C₀ * N →
      exitCGFLambda μ ν k n s ε ≤
        (1 / 2) * cgfImbalance μ ν s k n * ε ^ 2 + C' * N * ε ^ 3 := by
  obtain ⟨C, hCpos, hC⟩ := exists_exitCGFLambda_cubic_bound_of_subset hJ
  refine ⟨2 * C * C₀, by positivity, ?_⟩
  intro N s ε k n hε0 hus hsv hkN hnN
  have hdiff :
      exitCGFLambda μ ν k n s ε - (1 / 2) * cgfImbalance μ ν s k n * ε ^ 2 ≤
        C * ((k : ℝ) + (n : ℝ)) * ε ^ 3 :=
    (le_abs_self _).trans (hC k n hε0 hus hsv)
  have hsum : (k : ℝ) + (n : ℝ) ≤ 2 * C₀ * N := by linarith
  have hscale : C * ((k : ℝ) + (n : ℝ)) * ε ^ 3 ≤ 2 * C * C₀ * N * ε ^ 3 := by
    calc
      C * ((k : ℝ) + (n : ℝ)) * ε ^ 3 ≤ C * (2 * C₀ * N) * ε ^ 3 := by
        gcongr
      _ = 2 * C * C₀ * N * ε ^ 3 := by ring
  linarith

/-- Manuscript one-sided linear-in-`N` cubic bound `eq:tails-exit-expansion`:
`Λ_{k,n,s}(ε) ≤ (1 / 2) Δ_s(k, n) ε^2 + C' N ε^3` when `k, n ≤ C₀ N`, `|s| ≤ a`, and
`0 ≤ ε ≤ a / 2` (`eq:defLambda`, `eq:Delta_s`, `eq:tails-exit-expansion`). -/
theorem exists_exitCGFLambda_upper_bound {μ ν : Measure ℝ} {a C₀ : ℝ} (hC₀ : 0 < C₀)
    (hJ : Icc (-2 * a) (2 * a) ⊆
      interior (integrableExpSet id μ ∩ (fun t : ℝ => -t) ⁻¹' integrableExpSet id ν)) :
    ∃ C' > 0, ∀ {N s ε : ℝ} {k n : ℕ},
      |s| ≤ a → 0 ≤ ε → ε ≤ a / 2 →
      (k : ℝ) ≤ C₀ * N → (n : ℝ) ≤ C₀ * N →
      exitCGFLambda μ ν k n s ε ≤
        (1 / 2) * cgfImbalance μ ν s k n * ε ^ 2 + C' * N * ε ^ 3 := by
  obtain ⟨C', hC'pos, hC'⟩ := exists_exitCGFLambda_upper_bound_of_subset hC₀ hJ
  refine ⟨C', hC'pos, ?_⟩
  intro N s ε k n hs hε0 hεa hkN hnN
  have hsI := abs_le.mp hs
  exact hC' hε0 (by linarith [hsI.1]) (by linarith [hsI.2]) hkN hnN

end LatticeGrowth
