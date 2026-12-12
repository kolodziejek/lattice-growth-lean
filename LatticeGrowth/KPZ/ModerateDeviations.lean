module

public import LatticeGrowth.Analysis.CubicMGF
public import LatticeGrowth.KPZ.ExactExit
public import LatticeGrowth.KPZ.TiltSeparation
public import LatticeGrowth.Model.HeightMonotonicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stationary KPZ centered cubic MGF bounds and upper-tail moderate deviations

This module completes Section `sec:moderate-deviations` of `manuscript/v4-b/main.tex` under exact
polymer convexity `PC` and `0 ∈ int(𝒟(μ) ∩ 𝒟(ν))` (`eq:0in_interior`):

1. **Proposition `prop:tails-mgf` (`ConditionalUpdate.characteristic_centered_mgf_bounds`)**:
   combines the Rains–EJS identity at `(-δ, 0)` (`eq:tails-rains-minus`), strict positivity of the
   nonlinearity coefficient `C_3(μ, ν) > 0` (`prop:cumulant-dichotomy` (ii)), the coupled boundary
   perturbation estimate (`lem:tails-boundary`), and the exact `PC` horizontal exit exponential
   moment estimate (`lem:tails-exit`) to establish matching two-sided cubic MGF bounds
   `c exp(c N λ^3) ≤ 𝔼[exp(λ (H_{m,n} - 𝔼[H_{m,n}]))] ≤ C exp(C N λ^3)`
   for `0 ≤ λ ≤ l₀`, uniformly for all `N ≥ 1` and all `(m, n)` in the zero-tilt characteristic
   window.
2. **Theorem `thm:tails` (`ConditionalUpdate.characteristic_upper_tail_moderate_deviations`,
   `eq:upper-tail`)**: feeds `characteristic_centered_mgf_bounds` into the checked scalar
   moderate-deviation transfer `exists_upper_tail_of_cubic_mgf` (`LatticeGrowth.Analysis.CubicMGF`)
   to obtain matching upper and lower bounds on the upper tail:
   `c exp(-C t^{3/2}) ≤ ℙ(H_{m,n} - 𝔼[H_{m,n}] ≥ t N^{1/3}) ≤ C exp(-c t^{3/2})`
   uniformly for all `N ≥ 1`, all `(m, n)` in the zero-tilt characteristic window, and all
   `1 ≤ t ≤ c N^{2/3}`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth

/-! ### 1. Elementary Cauchy–Schwarz, Young, and third-order Taylor helpers -/

private theorem integrable_and_integral_mul_le_sqrt_md {Ω : Type*} [MeasurableSpace Ω]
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

/-- Characteristic-window Young absorption inequality (`eq:tails-young-window`): for `A₁ ≥ 0`,
`η > 0`, `N > 0`, and `δ ≥ 0`,
`A₁ δ^2 N^{2/3} ≤ η N δ^3 + A₁^3 / η^2`. -/
private theorem young_quad_le_cubic {A₁ η N δ : ℝ}
    (hA₁ : 0 ≤ A₁) (hη : 0 < η) (hN : 0 < N) (hδ : 0 ≤ δ) :
    A₁ * δ ^ 2 * N ^ (2 / 3 : ℝ) ≤ η * N * δ ^ 3 + A₁ ^ 3 / η ^ 2 := by
  let M : ℝ := (A₁ / η) * N ^ (-1 / 3 : ℝ)
  have hN23_nn : 0 ≤ N ^ (2 / 3 : ℝ) := Real.rpow_nonneg hN.le _
  have hN13_pos : 0 < N ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hN _
  have hN_inv13 : N ^ (-1 / 3 : ℝ) * N ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hN]; norm_num
  have hN_inv23 : (N ^ (-1 / 3 : ℝ)) ^ 2 * N ^ (2 / 3 : ℝ) = 1 := by
    rw [sq, ← Real.rpow_add hN, ← Real.rpow_add hN]; norm_num
  have hN_split : N ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) = N := by
    rw [← Real.rpow_add hN]; norm_num
  rcases le_or_gt δ M with hle | hgt
  · have hδ2 : δ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hδ hle 2
    have h1 : A₁ * δ ^ 2 * N ^ (2 / 3 : ℝ) ≤ A₁ * M ^ 2 * N ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 hA₁) hN23_nn
    have h2 : A₁ * M ^ 2 * N ^ (2 / 3 : ℝ) = A₁ ^ 3 / η ^ 2 := by
      dsimp [M]
      calc
        A₁ * (A₁ / η * N ^ (-1 / 3 : ℝ)) ^ 2 * N ^ (2 / 3 : ℝ)
          = (A₁ ^ 3 / η ^ 2) * ((N ^ (-1 / 3 : ℝ)) ^ 2 * N ^ (2 / 3 : ℝ)) := by ring
        _ = A₁ ^ 3 / η ^ 2 := by rw [hN_inv23, mul_one]
    have h3 : 0 ≤ η * N * δ ^ 3 := by positivity
    linarith
  · have h1 : A₁ ≤ η * N ^ (1 / 3 : ℝ) * δ := by
      have hm := mul_le_mul_of_nonneg_left hgt.le (by positivity : 0 ≤ η * N ^ (1 / 3 : ℝ))
      have hc : (η * N ^ (1 / 3 : ℝ)) * M = A₁ := by
        dsimp [M]
        calc
          (η * N ^ (1 / 3 : ℝ)) * (A₁ / η * N ^ (-1 / 3 : ℝ))
            = (η * (A₁ / η)) * (N ^ (-1 / 3 : ℝ) * N ^ (1 / 3 : ℝ)) := by ring
          _ = A₁ := by rw [hN_inv13, mul_one]; field_simp [hη.ne']
      linarith
    have h2 :
        A₁ * (δ ^ 2 * N ^ (2 / 3 : ℝ)) ≤
          (η * N ^ (1 / 3 : ℝ) * δ) * (δ ^ 2 * N ^ (2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (η * N ^ (1 / 3 : ℝ) * δ) * (δ ^ 2 * N ^ (2 / 3 : ℝ)) = η * N * δ ^ 3 := by
      calc
        (η * N ^ (1 / 3 : ℝ) * δ) * (δ ^ 2 * N ^ (2 / 3 : ℝ))
          = η * (N ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ)) * δ ^ 3 := by ring
        _ = η * N * δ ^ 3 := by rw [hN_split]
    have h4 : 0 ≤ A₁ ^ 3 / η ^ 2 := by positivity
    linarith

/-- Third-order Taylor lower bound on `[0, δ]` from a lower bound `B ≤ R'''` when `R 0 = R' 0 = 0`. -/
private theorem cubic_taylor_lower_of_thirdDeriv
    {R R' R'' R''' : ℝ → ℝ} {δ B : ℝ} (hδ : 0 ≤ δ)
    (hR0 : R 0 = 0) (hR'0 : R' 0 = 0)
    (hd0 : ∀ u ∈ Icc 0 δ, HasDerivAt R (R' u) u)
    (hd1 : ∀ u ∈ Icc 0 δ, HasDerivAt R' (R'' u) u)
    (hd2 : ∀ u ∈ Icc 0 δ, HasDerivAt R'' (R''' u) u)
    (hlow : ∀ u ∈ Icc 0 δ, B ≤ R''' u) :
    (1 / 2) * R'' 0 * δ ^ 2 + (B / 6) * δ ^ 3 ≤ R δ := by
  have hnonneg_step : ∀ {f f' : ℝ → ℝ}, f 0 = 0 →
      (∀ u ∈ Icc 0 δ, HasDerivAt f (f' u) u) →
      (∀ u ∈ Icc 0 δ, 0 ≤ f' u) →
      ∀ u ∈ Icc 0 δ, 0 ≤ f u := by
    intro f f' hf0 hdf hge
    have hmono : MonotoneOn f (Icc 0 δ) := monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
      (fun u hu => (hdf u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hdf u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu' := interior_subset hu
        rw [(hdf u hu').deriv]
        exact hge u hu')
    intro u hu
    simpa [hf0] using hmono ⟨le_rfl, hδ⟩ hu hu.1
  let g₂ : ℝ → ℝ := fun u => R'' u - R'' 0 - B * u
  let g₁ : ℝ → ℝ := fun u => R' u - R'' 0 * u - (B / 2) * u ^ 2
  let g₀ : ℝ → ℝ := fun u => R u - (1 / 2) * R'' 0 * u ^ 2 - (B / 6) * u ^ 3
  have hg₂_nn : ∀ u ∈ Icc 0 δ, 0 ≤ g₂ u := by
    refine hnonneg_step (f' := fun u => R''' u - B) (by simp [g₂]) (fun u hu => ?_)
      (fun u hu => sub_nonneg.mpr (hlow u hu))
    have hlin : HasDerivAt (fun v => B * v) B u := by
      simpa using (hasDerivAt_id u).const_mul B
    exact ((hd2 u hu).sub_const (R'' 0)).sub hlin
  have hg₁_nn : ∀ u ∈ Icc 0 δ, 0 ≤ g₁ u := by
    refine hnonneg_step (f' := g₂) (by simp [g₁, hR'0]) (fun u hu => ?_) hg₂_nn
    have hlin : HasDerivAt (fun v => R'' 0 * v) (R'' 0) u := by
      simpa using (hasDerivAt_id u).const_mul (R'' 0)
    have hsq : HasDerivAt (fun v => (B / 2) * v ^ 2) (B * u) u := by
      have h := (hasDerivAt_pow 2 u).const_mul (B / 2)
      refine h.congr_deriv ?_
      push_cast; ring
    exact ((hd1 u hu).sub hlin).sub hsq
  have hg₀_nn : ∀ u ∈ Icc 0 δ, 0 ≤ g₀ u := by
    refine hnonneg_step (f' := g₁) (by simp [g₀, hR0]) (fun u hu => ?_) hg₁_nn
    have hsq : HasDerivAt (fun v => (1 / 2) * R'' 0 * v ^ 2) (R'' 0 * u) u := by
      have h := (hasDerivAt_pow 2 u).const_mul ((1 / 2) * R'' 0)
      refine h.congr_deriv ?_
      push_cast; ring
    have hcb : HasDerivAt (fun v => (B / 6) * v ^ 3) ((B / 2) * u ^ 2) u := by
      have h := (hasDerivAt_pow 3 u).const_mul (B / 6)
      refine h.congr_deriv ?_
      push_cast; ring
    exact ((hd0 u hu).sub hsq).sub hcb
  have hend := hg₀_nn δ ⟨hδ, le_rfl⟩
  dsimp [g₀] at hend
  linarith

/-- Third-order Taylor upper bound on `[0, δ]` from an upper bound `R''' ≤ M` when `R 0 = R' 0 = 0`. -/
private theorem cubic_taylor_upper_of_thirdDeriv
    {R R' R'' R''' : ℝ → ℝ} {δ M : ℝ} (hδ : 0 ≤ δ)
    (hR0 : R 0 = 0) (hR'0 : R' 0 = 0)
    (hd0 : ∀ u ∈ Icc 0 δ, HasDerivAt R (R' u) u)
    (hd1 : ∀ u ∈ Icc 0 δ, HasDerivAt R' (R'' u) u)
    (hd2 : ∀ u ∈ Icc 0 δ, HasDerivAt R'' (R''' u) u)
    (hup : ∀ u ∈ Icc 0 δ, R''' u ≤ M) :
    R δ ≤ (1 / 2) * R'' 0 * δ ^ 2 + (M / 6) * δ ^ 3 := by
  have h := cubic_taylor_lower_of_thirdDeriv (R := fun u => -R u) (R' := fun u => -R' u)
    (R'' := fun u => -R'' u) (R''' := fun u => -R''' u) (B := -M) hδ
    (by simp [hR0]) (by simp [hR'0])
    (fun u hu => (hd0 u hu).neg)
    (fun u hu => (hd1 u hu).neg)
    (fun u hu => (hd2 u hu).neg)
    (fun u hu => neg_le_neg (hup u hu))
  linarith

/-! ### 2. The Rains–EJS centered cumulant function `R_-(δ)` (`eq:tails-rains-minus`) -/

/-- Centered Rains–EJS log-moment function at tilt `(-δ, 0)` (`eq:tails-rains-minus`):
`R_-(δ) = -m K_μ(-δ) + n K_ν(δ) - δ φ_{m,n}(0)`. -/
@[expose] noncomputable def rainsMinusCGF (μ ν : Measure ℝ) (m n : ℕ) (δ : ℝ) : ℝ :=
  -(m : ℝ) * cgf id μ (-δ) + (n : ℝ) * cgf id ν δ - δ * tiltedMeanPhi μ ν m n 0

@[simp] theorem rainsMinusCGF_zero (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (m n : ℕ) :
    rainsMinusCGF μ ν m n 0 = 0 := by
  simp [rainsMinusCGF]

private theorem hasDerivAt_rainsMinusCGF {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (m n : ℕ) {u : ℝ}
    (hnu : -u ∈ stationaryTiltDomain μ ν) :
    HasDerivAt (rainsMinusCGF μ ν m n)
      (tiltedMeanPhi μ ν m n (-u) - tiltedMeanPhi μ ν m n 0) u ∧
    HasDerivAt (fun v => tiltedMeanPhi μ ν m n (-v) - tiltedMeanPhi μ ν m n 0)
      (-cgfImbalance μ ν (-u) m n) u ∧
    HasDerivAt (fun v => -cgfImbalance μ ν (-v) m n)
      (iteratedDeriv 2 (tiltedMeanPhi μ ν m n) (-u)) u := by
  obtain ⟨hμ_nu, hν_u_raw⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hnu
  have hν_u : u ∈ interior (integrableExpSet id ν) := by
    simpa only [neg_neg] using hν_u_raw
  have hd_μ_base : HasDerivAt (cgf id μ) (deriv (cgf id μ) (-u)) (-u) := by
    have h := (analyticOnNhd_iteratedDeriv_cgf id μ 0 (-u) hμ_nu).differentiableAt.hasDerivAt
    rwa [iteratedDeriv_zero] at h
  have hd_μ : HasDerivAt (fun v => cgf id μ (-v)) (-deriv (cgf id μ) (-u)) u := by
    have hc : HasDerivAt (fun v => cgf id μ (-v)) (deriv (cgf id μ) (-u) * (-1)) u :=
      hd_μ_base.comp u (hasDerivAt_id u).neg
    exact hc.congr_deriv (by ring)
  have hd_ν : HasDerivAt (cgf id ν) (deriv (cgf id ν) u) u := by
    have h := (analyticOnNhd_iteratedDeriv_cgf id ν 0 u hν_u).differentiableAt.hasDerivAt
    rwa [iteratedDeriv_zero] at h
  have hd0 : HasDerivAt (rainsMinusCGF μ ν m n)
      (tiltedMeanPhi μ ν m n (-u) - tiltedMeanPhi μ ν m n 0) u := by
    have h1 := ((hd_μ.const_mul (-(m : ℝ))).add (hd_ν.const_mul (n : ℝ))).sub
      ((hasDerivAt_id u).mul_const (tiltedMeanPhi μ ν m n 0))
    refine h1.congr_deriv ?_
    dsimp [tiltedMeanPhi]
    rw [neg_neg]
    ring
  have hd1 : HasDerivAt (fun v => tiltedMeanPhi μ ν m n (-v) - tiltedMeanPhi μ ν m n 0)
      (-cgfImbalance μ ν (-u) m n) u := by
    have hc : HasDerivAt (fun v => tiltedMeanPhi μ ν m n (-v))
        (cgfImbalance μ ν (-u) m n * (-1)) u :=
      (hasDerivAt_tiltedMeanPhi m n hnu).comp u (hasDerivAt_id u).neg
    exact (hc.sub_const (tiltedMeanPhi μ ν m n 0)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun v => -cgfImbalance μ ν (-v) m n)
      (iteratedDeriv 2 (tiltedMeanPhi μ ν m n) (-u)) u := by
    have hc : HasDerivAt (fun v => cgfImbalance μ ν (-v) m n)
        (((m : ℝ) * iteratedDeriv 3 (cgf id μ) (-u) +
          (n : ℝ) * iteratedDeriv 3 (cgf id ν) (-(-u))) * (-1)) u :=
      (hasDerivAt_cgfImbalance m n hnu).comp u (hasDerivAt_id u).neg
    refine hc.neg.congr_deriv ?_
    rw [iteratedDeriv_two_tiltedMeanPhi m n hnu]
    ring
  exact ⟨hd0, hd1, hd2⟩

/-! ### 3. Proposition `prop:tails-mgf` and Theorem `thm:tails` -/

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (D : ConditionalUpdate μ ν)

private theorem boundaryQuantileEnv_bottom_md (α β : Measure ℝ) (ω : InputSite → ℝ) (i : ℕ) :
    boundaryQuantileEnvironment α β ω (.bottom i) = lowerQuantile α (ω (.bottom i)) := rfl

private theorem boundaryQuantileEnv_left_md (α β : Measure ℝ) (ω : InputSite → ℝ) (j : ℕ) :
    boundaryQuantileEnvironment α β ω (.left j) = lowerQuantile β (ω (.left j)) := rfl

private theorem boundaryQuantileEnv_bulk_md (α β : Measure ℝ) (ω : InputSite → ℝ) (i j : ℕ) :
    boundaryQuantileEnvironment α β ω (.bulk i j) = ω (.bulk i j) := rfl

private theorem coupledHeight_zero_zero_eq (ω : InputSite → ℝ) (m n : ℕ) :
    D.coupledHeight 0 0 ω m n =
      D.inputHeight (boundaryQuantileEnvironment μ ν ω) m n := by
  have h0μ : μ.tilted (fun x : ℝ => (0 : ℝ) * x) = μ := by
    have hz : (fun x : ℝ => (0 : ℝ) * x) = 0 := by funext x; simp
    rw [hz, tilted_zero]
  have h0ν : ν.tilted (fun y : ℝ => (0 : ℝ) * y) = ν := by
    have hz : (fun y : ℝ => (0 : ℝ) * y) = 0 := by funext y; simp
    rw [hz, tilted_zero]
  have hdef : D.coupledHeight 0 0 ω m n =
    D.inputHeight (boundaryQuantileEnvironment
      (μ.tilted (fun x : ℝ => (0 : ℝ) * x)) (ν.tilted (fun y : ℝ => (0 : ℝ) * y)) ω) m n := rfl
  rw [hdef, h0μ, h0ν]

private theorem ae_coupledHeight_neg_zero_le (hD : D.MonotoneOnGaps)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hμ_neg : Integrable (fun x => Real.exp (-δ * x)) μ)
    (m n : ℕ) :
    ∀ᵐ ω ∂uniformInputMeasure,
      D.coupledHeight (-δ) 0 ω m n ≤ D.coupledHeight 0 0 ω m n := by
  have hμ_0 : Integrable (fun x => Real.exp ((0 : ℝ) * x)) μ := by simp
  have hν_0 : Integrable (fun y => Real.exp ((0 : ℝ) * y)) ν := by simp
  filter_upwards [ae_inputLevels] with ω hω
  let _ := isProbabilityMeasure_tilted hμ_neg
  let _ := isProbabilityMeasure_tilted hμ_0
  let _ := isProbabilityMeasure_tilted hν_0
  let env_neg := boundaryQuantileEnvironment
    (μ.tilted (fun x => -δ * x)) (ν.tilted (fun y => (0 : ℝ) * y)) ω
  let env_0 := boundaryQuantileEnvironment
    (μ.tilted (fun x => (0 : ℝ) * x)) (ν.tilted (fun y => (0 : ℝ) * y)) ω
  have hdom_neg : ∀ s, env_neg s ∈ inputDomain μ ν s := by
    intro s
    cases s with
    | bottom i =>
      exact (tilted_absolutelyContinuous μ (fun x => -δ * x)).support_mono
        (lowerQuantile_mem_support _ (hω (.bottom i)))
    | left j =>
      exact (tilted_absolutelyContinuous ν (fun y => (0 : ℝ) * y)).support_mono
        (lowerQuantile_mem_support _ (hω (.left j)))
    | bulk i j => exact hω (.bulk i j)
  have hdom_0 : ∀ s, env_0 s ∈ inputDomain μ ν s := by
    intro s
    cases s with
    | bottom i =>
      exact (tilted_absolutelyContinuous μ (fun x => (0 : ℝ) * x)).support_mono
        (lowerQuantile_mem_support _ (hω (.bottom i)))
    | left j =>
      exact (tilted_absolutelyContinuous ν (fun y => (0 : ℝ) * y)).support_mono
        (lowerQuantile_mem_support _ (hω (.left j)))
    | bulk i j => exact hω (.bulk i j)
  have hmono := D.inputHeight_mono_boundaries hD hdom_neg hdom_0
    (fun i => by
      dsimp only [env_neg, env_0]
      rw [boundaryQuantileEnv_bottom_md, boundaryQuantileEnv_bottom_md]
      exact lowerQuantile_tilted_mono μ (by linarith : -δ ≤ 0) hμ_neg hμ_0 (hω (.bottom i)))
    (fun j => ((boundaryQuantileEnv_left_md _ _ ω j).trans
      (boundaryQuantileEnv_left_md _ _ ω j).symm).le)
    (fun i j => (boundaryQuantileEnv_bulk_md _ _ ω i j).trans
      (boundaryQuantileEnv_bulk_md _ _ ω i j).symm)
    m n
  have h1 : D.inputHeight env_neg m n = D.coupledHeight (-δ) 0 ω m n := rfl
  have h2 : D.inputHeight env_0 m n = D.coupledHeight 0 0 ω m n := rfl
  rwa [h1, h2] at hmono

private theorem integrable_and_integral_exp_rainsMinus
    {sstar δ : ℝ} (hJ : Icc (-sstar) sstar ⊆ stationaryTiltDomain μ ν)
    (hδ0 : 0 ≤ δ) (hδs : δ ≤ sstar) (m n : ℕ) :
    let μ₀ := tiltedMeanPhi μ ν m n 0
    Integrable (fun ω => Real.exp (δ * (D.coupledHeight (-δ) 0 ω m n - μ₀)))
        uniformInputMeasure ∧
      (∫ ω, Real.exp (δ * (D.coupledHeight (-δ) 0 ω m n - μ₀)) ∂uniformInputMeasure) =
        Real.exp (rainsMinusCGF μ ν m n δ) := by
  intro μ₀
  have hmem (t : ℝ) (ht : t ∈ Icc (-sstar) sstar) :
      Integrable (fun x => Real.exp (t * x)) μ ∧
        Integrable (fun y => Real.exp (-t * y)) ν := by
    obtain ⟨h1, h2⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ ht)
    exact ⟨interior_subset (s := integrableExpSet id μ) h1,
      interior_subset (s := integrableExpSet id ν) h2⟩
  have hμ_neg : Integrable (fun x => Real.exp ((-δ) * x)) μ :=
    (hmem (-δ) ⟨by linarith, by linarith⟩).1
  have hν_pos_raw : Integrable (fun y => Real.exp (-(-δ) * y)) ν :=
    (hmem (-δ) ⟨by linarith, by linarith⟩).2
  have hμ_0 : Integrable (fun x => Real.exp ((-(0 : ℝ)) * x)) μ := by simp
  have hν_0 : Integrable (fun y => Real.exp ((0 : ℝ) * y)) ν := by simp
  have hrains := D.rains_ejs_commonUniform m n (-δ) 0 hμ_neg hν_0 hμ_0 hν_pos_raw
  have hH_def : ∀ ω,
      D.inputHeight
        (boundaryQuantileEnvironment
          (μ.tilted (fun x => (-δ) * x)) (ν.tilted (fun y => (0 : ℝ) * y)) ω) m n =
      D.coupledHeight (-δ) 0 ω m n := fun _ => rfl
  have hfn :
      (fun ω => Real.exp (-((-δ) + (0 : ℝ)) *
        D.inputHeight
          (boundaryQuantileEnvironment
            (μ.tilted (fun x => (-δ) * x)) (ν.tilted (fun y => (0 : ℝ) * y)) ω) m n)) =
      fun ω => Real.exp (δ * D.coupledHeight (-δ) 0 ω m n) := by
    funext ω
    rw [hH_def ω, show -((-δ) + (0 : ℝ)) = δ by ring]
  rw [hfn] at hrains
  have hint_raw : Integrable (fun ω => Real.exp (δ * D.coupledHeight (-δ) 0 ω m n))
      uniformInputMeasure := by
    by_contra hn
    rw [integral_undef hn] at hrains
    exact (Real.exp_ne_zero _) hrains.symm
  have hsplit :
      (fun ω => Real.exp (δ * (D.coupledHeight (-δ) 0 ω m n - μ₀))) =
        fun ω => Real.exp (-δ * μ₀) * Real.exp (δ * D.coupledHeight (-δ) 0 ω m n) := by
    funext ω
    rw [← Real.exp_add]
    congr 1; ring
  refine ⟨by rw [hsplit]; exact hint_raw.const_mul _, ?_⟩
  rw [hsplit, integral_const_mul, hrains, ← Real.exp_add]
  congr 1
  simp only [rainsMinusCGF, neg_zero, neg_neg, cgf_zero]
  ring

/-- Proposition `prop:tails-mgf`: matching two-sided cubic exponential-moment bounds for the
centered stationary height `H_{m,n} - 𝔼[H_{m,n}]` throughout the zero-tilt characteristic window
under exact polymer convexity `PC` and `0 ∈ int(𝒟(μ) ∩ 𝒟(ν))` (`eq:0in_interior`). -/
theorem characteristic_centered_mgf_bounds
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hPC : D.PolymerConvexOnGaps)
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν))
    {c₀ C₀ A : ℝ} (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀) (hA : 0 ≤ A) :
    ∃ c > 0, ∃ C > 0, ∃ l₀ > 0,
      ∀ {N : ℝ}, 1 ≤ N →
      ∀ {m n : ℕ},
        c₀ * N ≤ max (m : ℝ) (n : ℝ) →
        max (m : ℝ) (n : ℝ) ≤ C₀ * N →
        |(m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]| ≤ A * N ^ (2 / 3 : ℝ) →
      ∀ l ∈ Icc (0 : ℝ) l₀,
        let Hbar : (InputSite → ℝ) → ℝ :=
          fun ω => D.inputHeight ω m n - ∫ ω', D.inputHeight ω' m n ∂inputMeasure μ ν
        Integrable (fun ω => Real.exp (l * Hbar ω)) (inputMeasure μ ν) ∧
          c * Real.exp (c * N * l ^ 3) ≤ (∫ ω, Real.exp (l * Hbar ω) ∂inputMeasure μ ν) ∧
          (∫ ω, Real.exp (l * Hbar ω) ∂inputMeasure μ ν) ≤ C * Real.exp (C * N * l ^ 3) := by
  have hC₀ : 0 < C₀ := hc₀.trans_le hcC
  have hAPC : D.ApproxPolymerConvexOnGaps := hPC.approxPolymerConvexOnGaps
  have hdom' := hdom
  rw [interior_inter] at hdom'
  have hμ₂ : MemLp id 2 μ := memLp_of_mem_interior_integrableExpSet hdom'.1 2
  have hva_pos : 0 < Var[id; μ] := variance_pos_of_ne_dirac hnμ hμ₂
  -- 1. Tilt domain `[-4 sstar, 4 sstar] ⊆ stationaryTiltDomain μ ν` and curvature bounds.
  obtain ⟨sstar, hsstar, hJ4⟩ := exists_Icc_subset_stationaryTiltDomain hdom
  have hJ2 : Icc (-2 * sstar) (2 * sstar) ⊆ stationaryTiltDomain μ ν := fun t ht =>
    hJ4 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJ1 : Icc (-sstar) sstar ⊆ stationaryTiltDomain μ ν := fun t ht =>
    hJ4 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨s₀, ⟨hs₀_pos, hs₀_le⟩, c₂, hc₂_pos, _, _, _, _, N₁, hN₁_ge, hphi2⟩ :=
    D.exists_tiltedMeanPhi_secondDeriv_bounds hnμ hnν hAPC hdom hc₀ hcC hA hsstar hJ4
  -- Uniform third-derivative CGF bound on `[-sstar, sstar]` valid for all `N ≥ 1`.
  obtain ⟨hμI, hνI⟩ :=
    Icc_subset_interior_integrableExpSet_of_stationaryTiltDomain (by ring) hJ4
  have hsub_s : Icc (-sstar) sstar ⊆ Icc (-4 * sstar) (4 * sstar) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨M₃μ, _, hM₃μ⟩ := exists_iteratedDeriv_cgf_bound_of_isCompact (X := id) (η := μ)
    isCompact_Icc (hsub_s.trans hμI) 3
  obtain ⟨M₃ν, _, hM₃ν⟩ := exists_iteratedDeriv_cgf_bound_of_isCompact (X := id) (η := ν)
    isCompact_Icc (hsub_s.trans hνI) 3
  let C₃ : ℝ := C₀ * (|M₃μ| + |M₃ν| + 1)
  have hC₃_pos : 0 < C₃ := by dsimp [C₃]; positivity
  -- 2. Coupled boundary perturbation (`lem:tails-boundary`) and exact exit MGF (`lem:tails-exit`).
  obtain ⟨C_b, hCb_pos, δ_b, hδb_pos, hpert⟩ := D.coupled_boundary_perturbation_mgf_le hPC hdom
  obtain ⟨C_e, hCe_pos, hexit⟩ := D.exact_exit_mgf_le hnμ hPC hsstar hC₀ hJ2
  -- 3. Choose `δ_up` and `l₀ := δ_up / 2`.
  let δ_up : ℝ := min s₀ (min δ_b (1 / Real.sqrt (2 * C_b)))
  have hδ_up_pos : 0 < δ_up := lt_min hs₀_pos (lt_min hδb_pos (by positivity))
  let l₀ : ℝ := δ_up / 2
  have hl₀_pos : 0 < l₀ := by dsimp [l₀]; positivity
  -- 4. Choose global lower and upper constants `c_mgf, C_mgf > 0`.
  let K_low : ℝ := (A / 2) ^ 3 / (c₂ / 12) ^ 2
  let c_mgf : ℝ :=
    min (c₂ / 12) (min (Real.exp (-K_low)) (Real.exp (-(c₂ / 12) * N₁ * l₀ ^ 3)))
  have hc_mgf_pos : 0 < c_mgf := lt_min (by positivity) (lt_min (Real.exp_pos _) (Real.exp_pos _))
  let A_exit : ℝ := 2 * C_b * A / Var[id; μ]
  let K_up_exp : ℝ := (A / 2) ^ 3 + A_exit ^ 3
  let K_up_rate : ℝ :=
    (C₃ / 6 + 1) + (C_e * (2 * C_b) ^ (3 / 2 : ℝ) + 1)
  let C_pre : ℝ := (2 * C_e) ^ (1 / 4 : ℝ) * Real.exp (K_up_exp / 2) + 1
  let C_mgf : ℝ := max C_pre (8 * K_up_rate + 1)
  have hC_mgf_pos : 0 < C_mgf :=
    lt_of_lt_of_le (by dsimp [C_pre]; positivity) (le_max_left _ _)
  refine ⟨c_mgf, hc_mgf_pos, C_mgf, hC_mgf_pos, l₀, hl₀_pos, ?_⟩
  intro N hN m n hmin hmax hwin l hl Hbar
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  have hm_le : (m : ℝ) ≤ C₀ * N := (le_max_left (m : ℝ) (n : ℝ)).trans hmax
  have hn_le : (n : ℝ) ≤ C₀ * N := (le_max_right (m : ℝ) (n : ℝ)).trans hmax
  -- Mean identification `𝔼[H_{m,n}] = tiltedMeanPhi μ ν m n 0`.
  obtain ⟨hH_int, hH_mean⟩ := D.integral_inputHeight_eq_tiltedMeanPhi_zero hdom m n
  let μ₀ : ℝ := tiltedMeanPhi μ ν m n 0
  have hHbar_eq : Hbar = fun ω => D.inputHeight ω m n - μ₀ := by
    funext ω; dsimp [Hbar, μ₀]; rw [hH_mean]
  have hΔ₀_eq : cgfImbalance μ ν 0 m n = (m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν] := by
    dsimp [cgfImbalance]
    rw [neg_zero, iteratedDeriv_two_cgf_zero hdom'.1, iteratedDeriv_two_cgf_zero hdom'.2]
  have hΔ₀_abs : |cgfImbalance μ ν 0 m n| ≤ A * N ^ (2 / 3 : ℝ) := by
    rwa [hΔ₀_eq]
  -- Step A: Upper bound and integrability at `δ := 2 * l ∈ [0, δ_up]`.
  let δ : ℝ := 2 * l
  have hδ0 : 0 ≤ δ := mul_nonneg (by norm_num) hl.1
  have hδ_up : δ ≤ δ_up := by
    have h2 : 2 * l ≤ 2 * (δ_up / 2) := mul_le_mul_of_nonneg_left hl.2 (by norm_num)
    have hc : 2 * (δ_up / 2) = δ_up := by ring
    change 2 * l ≤ δ_up
    linarith only [h2, hc]
  have hδ_s₀ : δ ≤ s₀ := hδ_up.trans (min_le_left _ _)
  have hδ_sstar : δ ≤ sstar := hδ_s₀.trans hs₀_le
  have hδ_b : δ ≤ δ_b := hδ_up.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_Cb : δ ≤ 1 / Real.sqrt (2 * C_b) :=
    hδ_up.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht_Cb_le : 2 * C_b * δ ^ 2 ≤ 1 := by
    have hsq : δ ^ 2 ≤ (1 / Real.sqrt (2 * C_b)) ^ 2 := pow_le_pow_left₀ hδ0 hδ_Cb 2
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)] at hsq
    have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * C_b)
    have hc : (2 * C_b) * (1 / (2 * C_b)) = 1 := by field_simp [hCb_pos.ne']
    linarith only [hm, hc]
  -- Upper bound on `rainsMinusCGF μ ν m n δ` for all `N ≥ 1`.
  have hR_up : rainsMinusCGF μ ν m n δ ≤ (A / 2) ^ 3 + (C₃ / 6 + 1) * N * δ ^ 3 := by
    have hd_all : ∀ u ∈ Icc 0 δ, -u ∈ stationaryTiltDomain μ ν := fun u hu =>
      hJ1 ⟨by linarith only [hu.2, hδ_sstar], by linarith only [hu.1, hsstar]⟩
    have h3_up : ∀ u ∈ Icc 0 δ,
        iteratedDeriv 2 (tiltedMeanPhi μ ν m n) (-u) ≤ C₃ * N := by
      intro u hu
      have hnu_mem : -u ∈ Icc (-sstar) sstar :=
        ⟨by linarith only [hu.2, hδ_sstar], by linarith only [hu.1, hsstar]⟩
      have hu_mem : u ∈ Icc (-sstar) sstar :=
        ⟨by linarith only [hu.1, hsstar], by linarith only [hu.2, hδ_sstar]⟩
      rw [iteratedDeriv_two_tiltedMeanPhi m n (hd_all u hu), neg_neg]
      have h1 := (le_abs_self _).trans (hM₃μ (-u) hnu_mem)
      have h2 := (le_abs_self _).trans (hM₃ν u hu_mem)
      have hm1 : (m : ℝ) * iteratedDeriv 3 (cgf id μ) (-u) ≤ (C₀ * N) * |M₃μ| :=
        (mul_le_mul_of_nonneg_left (h1.trans (le_abs_self M₃μ)) (Nat.cast_nonneg m)).trans
          (mul_le_mul_of_nonneg_right hm_le (abs_nonneg M₃μ))
      have hn1 : (n : ℝ) * iteratedDeriv 3 (cgf id ν) u ≤ (C₀ * N) * |M₃ν| :=
        (mul_le_mul_of_nonneg_left (h2.trans (le_abs_self M₃ν)) (Nat.cast_nonneg n)).trans
          (mul_le_mul_of_nonneg_right hn_le (abs_nonneg M₃ν))
      have hextra : 0 ≤ C₀ * N := by positivity
      have hC₃_alg : C₃ * N = (C₀ * N) * |M₃μ| + (C₀ * N) * |M₃ν| + C₀ * N := by
        dsimp [C₃]; ring
      linarith only [hm1, hn1, hextra, hC₃_alg]
    have htay := cubic_taylor_upper_of_thirdDeriv hδ0
      (rainsMinusCGF_zero μ ν m n) (by simp)
      (fun u hu => (hasDerivAt_rainsMinusCGF m n (hd_all u hu)).1)
      (fun u hu => (hasDerivAt_rainsMinusCGF m n (hd_all u hu)).2.1)
      (fun u hu => (hasDerivAt_rainsMinusCGF m n (hd_all u hu)).2.2)
      h3_up
    simp only [neg_zero] at htay
    have hquad_le : (1 / 2) * (-cgfImbalance μ ν 0 m n) * δ ^ 2 ≤
        (A / 2) * δ ^ 2 * N ^ (2 / 3 : ℝ) := by
      have h1 : -cgfImbalance μ ν 0 m n ≤ A * N ^ (2 / 3 : ℝ) :=
        (neg_le_abs _).trans hΔ₀_abs
      have hm := mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)
      linarith only [hm]
    have hy := young_quad_le_cubic (A₁ := A / 2) (η := 1) (by positivity) zero_lt_one hN_pos hδ0
    simp only [one_pow, div_one, one_mul] at hy
    linarith only [htay, hquad_le, hy]
  -- Exit and boundary perturbation upper bound on `∫ exp(δ * D_δ)`.
  obtain ⟨hDδ_int, _, hDδ_bd⟩ := hpert m n hδ0 hδ_b
  have hexit0 := (hexit (s := 0) (by simp [hsstar.le]) hN hmax
    (t := 2 * C_b * δ ^ 2) (by positivity) ht_Cb_le).2
  have hQ_neg0 :
      (fun ω => ∫ p, Real.exp ((2 * C_b * δ ^ 2) * (p.exit.1 : ℝ))
        ∂D.diniPathMeasure hPC.monotoneOnGaps 0 (-0) ω m n) =
      (fun ω => ∫ p, Real.exp ((2 * C_b * δ ^ 2) * (p.exit.1 : ℝ))
        ∂D.diniPathMeasure hPC.monotoneOnGaps 0 0 ω m n) := by
    simp only [neg_zero]
  rw [hQ_neg0] at hexit0
  have ht_32 : (2 * C_b * δ ^ 2) ^ (3 / 2 : ℝ) = (2 * C_b) ^ (3 / 2 : ℝ) * δ ^ 3 := by
    rw [Real.mul_rpow (by positivity) (sq_nonneg δ),
      ← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ0]
    norm_num
  have hds0_le :
      (2 * C_b * δ ^ 2) * max (cgfImbalance μ ν 0 m n / iteratedDeriv 2 (cgf id μ) 0) 0 ≤
        N * δ ^ 3 + A_exit ^ 3 := by
    rw [iteratedDeriv_two_cgf_zero hdom'.1]
    have hmax_le :
        max (cgfImbalance μ ν 0 m n / Var[id; μ]) 0 ≤ (A / Var[id; μ]) * N ^ (2 / 3 : ℝ) := by
      refine max_le ?_ (by positivity)
      calc
        cgfImbalance μ ν 0 m n / Var[id; μ]
          ≤ (A * N ^ (2 / 3 : ℝ)) / Var[id; μ] :=
            div_le_div_of_nonneg_right ((le_abs_self _).trans hΔ₀_abs) hva_pos.le
        _ = (A / Var[id; μ]) * N ^ (2 / 3 : ℝ) := by ring
    have hm := mul_le_mul_of_nonneg_left hmax_le (by positivity : 0 ≤ 2 * C_b * δ ^ 2)
    have heq : (2 * C_b * δ ^ 2) * ((A / Var[id; μ]) * N ^ (2 / 3 : ℝ)) =
        A_exit * δ ^ 2 * N ^ (2 / 3 : ℝ) := by
      dsimp [A_exit]; ring
    rw [heq] at hm
    have hy := young_quad_le_cubic (A₁ := A_exit) (η := 1)
      (by dsimp [A_exit]; positivity) zero_lt_one hN_pos hδ0
    simp only [one_pow, div_one, one_mul] at hy
    linarith only [hm, hy]
  have hexit0_clean :
      (∫ ω, ∫ p, Real.exp ((2 * C_b * δ ^ 2) * (p.exit.1 : ℝ))
        ∂D.diniPathMeasure hPC.monotoneOnGaps 0 0 ω m n ∂uniformInputMeasure) ≤
        C_e * Real.exp (A_exit ^ 3 + (C_e * (2 * C_b) ^ (3 / 2 : ℝ) + 1) * N * δ ^ 3) := by
    refine hexit0.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCe_pos.le)
    rw [ht_32]
    linarith only [hds0_le]
  -- Combine Rains–EJS at `(-δ, 0)` and `D_δ` by Cauchy–Schwarz on `uniformInputMeasure`.
  obtain ⟨hR_int, hR_eq⟩ := D.integrable_and_integral_exp_rainsMinus hJ1 hδ0 hδ_sstar m n
  let f : (InputSite → ℝ) → ℝ :=
    fun ω => Real.exp (l * (D.coupledHeight (-δ) 0 ω m n - μ₀))
  let g : (InputSite → ℝ) → ℝ :=
    fun ω => Real.exp (l * (D.coupledHeight 0 0 ω m n - D.coupledHeight (-δ) 0 ω m n))
  have hf_sq : (fun ω => (f ω) ^ 2) =
      fun ω => Real.exp (δ * (D.coupledHeight (-δ) 0 ω m n - μ₀)) := by
    funext ω; dsimp [f, δ]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hg_sq : (fun ω => (g ω) ^ 2) =
      fun ω => Real.exp (δ * (D.coupledHeight 0 0 ω m n - D.coupledHeight (-δ) 0 ω m n)) := by
    funext ω; dsimp [g, δ]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hf2_int : Integrable (fun ω => (f ω) ^ 2) uniformInputMeasure := by rwa [hf_sq]
  have hg2_int : Integrable (fun ω => (g ω) ^ 2) uniformInputMeasure := by rwa [hg_sq]
  have hf_meas : Measurable f :=
    Real.measurable_exp.comp
      (measurable_const.mul ((D.measurable_coupledHeight (-δ) 0 m n).sub_const μ₀))
  have hg_meas : Measurable g :=
    Real.measurable_exp.comp
      (measurable_const.mul ((D.measurable_coupledHeight 0 0 m n).sub
        (D.measurable_coupledHeight (-δ) 0 m n)))
  have hA_pos : 0 < ∫ ω, (f ω) ^ 2 ∂uniformInputMeasure := by
    rw [hf_sq, hR_eq]; exact Real.exp_pos _
  have hμ_negδ : Integrable (fun x => Real.exp (-δ * x)) μ :=
    interior_subset (s := integrableExpSet id μ)
      ((mem_interior_integrableExpSet_of_mem_stationaryTiltDomain
        (hJ1 ⟨by linarith only [hδ_sstar], by linarith only [hδ0, hsstar]⟩)).1)
  have hB_pos : 0 < ∫ ω, (g ω) ^ 2 ∂uniformInputMeasure := by
    rw [hg_sq]
    have hae1 : ∀ᵐ ω ∂uniformInputMeasure,
        (1 : ℝ) ≤ Real.exp (δ * (D.coupledHeight 0 0 ω m n - D.coupledHeight (-δ) 0 ω m n)) := by
      filter_upwards [D.ae_coupledHeight_neg_zero_le hPC.monotoneOnGaps hδ0 hμ_negδ m n] with ω hle
      exact Real.one_le_exp (mul_nonneg hδ0 (sub_nonneg.mpr hle))
    have hm := integral_mono_ae (integrable_const (1 : ℝ)) hDδ_int hae1
    simp only [integral_const, probReal_univ, one_smul] at hm
    exact zero_lt_one.trans_le hm
  obtain ⟨hfg_int, hfg_cs⟩ := integrable_and_integral_mul_le_sqrt_md hf_meas hg_meas
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    hf2_int hg2_int hA_pos hB_pos
  have hfg_eq : (fun ω => f ω * g ω) =
      fun ω => Real.exp (l * (D.coupledHeight 0 0 ω m n - μ₀)) := by
    funext ω; dsimp [f, g]; rw [← Real.exp_add]; congr 1; ring
  rw [hfg_eq] at hfg_int hfg_cs
  -- Transfer between `coupledHeight 0 0` on `uniformInputMeasure` and `Hbar` on `inputMeasure μ ν`.
  have hmp := measurePreserving_boundaryQuantileEnvironment μ ν
  let φ_l : (InputSite → ℝ) → ℝ := fun z => Real.exp (l * Hbar z)
  have hφ_meas : Measurable φ_l :=
    Real.measurable_exp.comp
      (measurable_const.mul ((D.measurable_inputHeight m n).sub_const _))
  have hcomp_φ :
      (fun ω => Real.exp (l * (D.coupledHeight 0 0 ω m n - μ₀))) =
        φ_l ∘ boundaryQuantileEnvironment μ ν := by
    funext ω
    dsimp [Function.comp_def, φ_l]
    rw [hHbar_eq, D.coupledHeight_zero_zero_eq ω m n]
  have hHbar_exp_int : Integrable φ_l (inputMeasure μ ν) := by
    rw [← hmp.map_eq]
    refine (integrable_map_measure hφ_meas.aestronglyMeasurable hmp.measurable.aemeasurable).mpr ?_
    rwa [← hcomp_φ]
  have hHbar_exp_eq :
      (∫ z, φ_l z ∂inputMeasure μ ν) =
        ∫ ω, Real.exp (l * (D.coupledHeight 0 0 ω m n - μ₀)) ∂uniformInputMeasure := by
    rw [← hmp.hasLaw.integral_comp hφ_meas.aestronglyMeasurable, ← hcomp_φ]
  -- Evaluate the upper bound on `∫ z, φ_l z ∂inputMeasure μ ν`.
  have hupper_final :
      (∫ z, φ_l z ∂inputMeasure μ ν) ≤ C_mgf * Real.exp (C_mgf * N * l ^ 3) := by
    rw [hHbar_exp_eq]
    have hDδ_clean :
        (∫ ω, (g ω) ^ 2 ∂uniformInputMeasure) ≤
          Real.sqrt (2 * C_e) *
            Real.exp ((1 / 2) * (A_exit ^ 3 + (C_e * (2 * C_b) ^ (3 / 2 : ℝ) + 1) * N * δ ^ 3)) := by
      rw [hg_sq]
      calc
        (∫ ω, Real.exp (δ * (D.coupledHeight 0 0 ω m n - D.coupledHeight (-δ) 0 ω m n))
            ∂uniformInputMeasure)
          ≤ Real.sqrt 2 *
              Real.sqrt (C_e * Real.exp (A_exit ^ 3 +
                (C_e * (2 * C_b) ^ (3 / 2 : ℝ) + 1) * N * δ ^ 3)) :=
            hDδ_bd.trans
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hexit0_clean) (Real.sqrt_nonneg 2))
        _ = Real.sqrt (2 * C_e) *
              Real.sqrt (Real.exp (A_exit ^ 3 +
                (C_e * (2 * C_b) ^ (3 / 2 : ℝ) + 1) * N * δ ^ 3)) := by
            rw [Real.sqrt_mul hCe_pos.le, ← mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        _ = Real.sqrt (2 * C_e) *
              Real.exp ((1 / 2) * (A_exit ^ 3 +
                (C_e * (2 * C_b) ^ (3 / 2 : ℝ) + 1) * N * δ ^ 3)) := by
            congr 1
            have hexp_sq :
                Real.exp (A_exit ^ 3 + (C_e * (2 * C_b) ^ (3 / 2 : ℝ) + 1) * N * δ ^ 3) =
                  (Real.exp ((1 / 2) * (A_exit ^ 3 +
                    (C_e * (2 * C_b) ^ (3 / 2 : ℝ) + 1) * N * δ ^ 3))) ^ 2 := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            rw [hexp_sq, Real.sqrt_sq (Real.exp_pos _).le]
    have hprod_le :
        (∫ ω, (f ω) ^ 2 ∂uniformInputMeasure) * (∫ ω, (g ω) ^ 2 ∂uniformInputMeasure) ≤
          Real.sqrt (2 * C_e) * Real.exp (K_up_exp + 2 * K_up_rate * N * δ ^ 3) := by
      rw [hf_sq, hR_eq]
      have hR_exp : Real.exp (rainsMinusCGF μ ν m n δ) ≤
          Real.exp ((A / 2) ^ 3 + (C₃ / 6 + 1) * N * δ ^ 3) :=
        Real.exp_le_exp.mpr hR_up
      calc
        Real.exp (rainsMinusCGF μ ν m n δ) * (∫ ω, (g ω) ^ 2 ∂uniformInputMeasure)
          ≤ Real.exp ((A / 2) ^ 3 + (C₃ / 6 + 1) * N * δ ^ 3) *
              (Real.sqrt (2 * C_e) *
                Real.exp ((1 / 2) * (A_exit ^ 3 +
                  (C_e * (2 * C_b) ^ (3 / 2 : ℝ) + 1) * N * δ ^ 3))) :=
            mul_le_mul hR_exp hDδ_clean hB_pos.le (Real.exp_pos _).le
        _ = Real.sqrt (2 * C_e) *
              Real.exp (((A / 2) ^ 3 + (C₃ / 6 + 1) * N * δ ^ 3) +
                (1 / 2) * (A_exit ^ 3 + (C_e * (2 * C_b) ^ (3 / 2 : ℝ) + 1) * N * δ ^ 3)) := by
            rw [mul_left_comm, ← Real.exp_add]
        _ ≤ Real.sqrt (2 * C_e) * Real.exp (K_up_exp + 2 * K_up_rate * N * δ ^ 3) := by
            apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
            apply Real.exp_le_exp.mpr
            have hA3_nn : 0 ≤ A_exit ^ 3 := by dsimp [A_exit]; positivity
            have hCe_nn : 0 ≤ (C_e * (2 * C_b) ^ (3 / 2 : ℝ) + 1) * N * δ ^ 3 := by positivity
            have hC3_nn : 0 ≤ (C₃ / 6 + 1) * N * δ ^ 3 := by positivity
            have hexp_alg :
                K_up_exp + 2 * K_up_rate * N * δ ^ 3 -
                  (((A / 2) ^ 3 + (C₃ / 6 + 1) * N * δ ^ 3) +
                    (1 / 2) * (A_exit ^ 3 + (C_e * (2 * C_b) ^ (3 / 2 : ℝ) + 1) * N * δ ^ 3)) =
                (1 / 2) * A_exit ^ 3 + (C₃ / 6 + 1) * N * δ ^ 3 +
                  (3 / 2) * ((C_e * (2 * C_b) ^ (3 / 2 : ℝ) + 1) * N * δ ^ 3) := by
              dsimp [K_up_exp, K_up_rate]; ring
            linarith only [hA3_nn, hCe_nn, hC3_nn, hexp_alg]
    have hsqrt_prod :
        Real.sqrt ((∫ ω, (f ω) ^ 2 ∂uniformInputMeasure) * (∫ ω, (g ω) ^ 2 ∂uniformInputMeasure)) ≤
          ((2 * C_e) ^ (1 / 4 : ℝ) * Real.exp (K_up_exp / 2)) *
            Real.exp ((8 * K_up_rate) * N * l ^ 3) := by
      calc
        Real.sqrt ((∫ ω, (f ω) ^ 2 ∂uniformInputMeasure) * (∫ ω, (g ω) ^ 2 ∂uniformInputMeasure))
          ≤ Real.sqrt (Real.sqrt (2 * C_e) * Real.exp (K_up_exp + 2 * K_up_rate * N * δ ^ 3)) :=
            Real.sqrt_le_sqrt hprod_le
        _ = Real.sqrt (Real.sqrt (2 * C_e)) *
              Real.sqrt (Real.exp (K_up_exp + 2 * K_up_rate * N * δ ^ 3)) :=
            Real.sqrt_mul (Real.sqrt_nonneg _) _
        _ = (2 * C_e) ^ (1 / 4 : ℝ) *
              Real.exp ((K_up_exp + 2 * K_up_rate * N * δ ^ 3) / 2) := by
            have h1 : Real.sqrt (Real.sqrt (2 * C_e)) = (2 * C_e) ^ (1 / 4 : ℝ) := by
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
              norm_num
            have h2 :
                Real.exp (K_up_exp + 2 * K_up_rate * N * δ ^ 3) =
                  (Real.exp ((K_up_exp + 2 * K_up_rate * N * δ ^ 3) / 2)) ^ 2 := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            rw [h1, h2, Real.sqrt_sq (Real.exp_pos _).le]
        _ = ((2 * C_e) ^ (1 / 4 : ℝ) * Real.exp (K_up_exp / 2)) *
              Real.exp ((8 * K_up_rate) * N * l ^ 3) := by
            have hexp_split :
                (K_up_exp + 2 * K_up_rate * N * δ ^ 3) / 2 =
                  K_up_exp / 2 + (8 * K_up_rate) * N * l ^ 3 := by
              dsimp [δ]; ring
            rw [hexp_split, Real.exp_add, ← mul_assoc]
    have hC1 : (2 * C_e) ^ (1 / 4 : ℝ) * Real.exp (K_up_exp / 2) ≤ C_mgf := by
      have h1 : (2 * C_e) ^ (1 / 4 : ℝ) * Real.exp (K_up_exp / 2) ≤ C_pre :=
        le_add_of_nonneg_right zero_le_one
      exact h1.trans (le_max_left _ _)
    have hC2 : 8 * K_up_rate ≤ C_mgf :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    have hexp_C2 :
        Real.exp ((8 * K_up_rate) * N * l ^ 3) ≤ Real.exp (C_mgf * N * l ^ 3) := by
      apply Real.exp_le_exp.mpr
      have hNl3_nn : 0 ≤ N * l ^ 3 := mul_nonneg hN_pos.le (pow_nonneg hl.1 3)
      have hm := mul_le_mul_of_nonneg_right hC2 hNl3_nn
      linarith only [hm]
    exact (hfg_cs.trans hsqrt_prod).trans
      (mul_le_mul hC1 hexp_C2 (Real.exp_pos _).le hC_mgf_pos.le)
  -- Step B: Lower bound at `l ∈ [0, l₀]`.
  have hlower_final :
      c_mgf * Real.exp (c_mgf * N * l ^ 3) ≤ ∫ z, φ_l z ∂inputMeasure μ ν := by
    have hc_rate : c_mgf ≤ c₂ / 12 := min_le_left _ _
    have hNl3_nn : 0 ≤ N * l ^ 3 := mul_nonneg hN_pos.le (pow_nonneg hl.1 3)
    have hexp_rate : Real.exp (c_mgf * N * l ^ 3) ≤ Real.exp ((c₂ / 12) * N * l ^ 3) := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_right hc_rate hNl3_nn
      linarith only [hm]
    rcases le_or_gt N₁ N with hN_large | hN_small
    · -- Large `N ≥ N₁`: use `R_-(l)` lower bound and `coupledHeight (-l) 0 ≤ coupledHeight 0 0`.
      rw [hHbar_exp_eq]
      have hl_s₀ : l ≤ s₀ := by
        have hl_le_δ : l ≤ δ := by change l ≤ 2 * l; linarith only [hl.1]
        exact hl_le_δ.trans hδ_s₀
      have hl_sstar : l ≤ sstar := hl_s₀.trans hs₀_le
      obtain ⟨hRl_int, hRl_eq⟩ := D.integrable_and_integral_exp_rainsMinus hJ1 hl.1 hl_sstar m n
      have hμ_negl : Integrable (fun x => Real.exp (-l * x)) μ :=
        interior_subset (s := integrableExpSet id μ)
          ((mem_interior_integrableExpSet_of_mem_stationaryTiltDomain
            (hJ1 ⟨by linarith only [hl_sstar], by linarith only [hl.1, hsstar]⟩)).1)
      have hae_le : ∀ᵐ ω ∂uniformInputMeasure,
          Real.exp (l * (D.coupledHeight (-l) 0 ω m n - μ₀)) ≤
            Real.exp (l * (D.coupledHeight 0 0 ω m n - μ₀)) := by
        filter_upwards [D.ae_coupledHeight_neg_zero_le hPC.monotoneOnGaps hl.1 hμ_negl m n]
          with ω hle
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hle μ₀) hl.1)
      -- Lower bound `rainsMinusCGF μ ν m n l` via `hphi2`.
      have hd_l : ∀ u ∈ Icc 0 l, -u ∈ stationaryTiltDomain μ ν := fun u hu =>
        hJ1 ⟨by linarith only [hu.2, hl_sstar], by linarith only [hu.1, hsstar]⟩
      have h3_low : ∀ u ∈ Icc 0 l,
          c₂ * N ≤ iteratedDeriv 2 (tiltedMeanPhi μ ν m n) (-u) := fun u hu =>
        ((hphi2 hN_large hmin hmax hwin).2 (-u)
          ⟨by linarith only [hu.2, hl_s₀], by linarith only [hu.1, hs₀_pos]⟩).1
      have htay_low := cubic_taylor_lower_of_thirdDeriv hl.1
        (rainsMinusCGF_zero μ ν m n) (by simp)
        (fun u hu => (hasDerivAt_rainsMinusCGF m n (hd_l u hu)).1)
        (fun u hu => (hasDerivAt_rainsMinusCGF m n (hd_l u hu)).2.1)
        (fun u hu => (hasDerivAt_rainsMinusCGF m n (hd_l u hu)).2.2)
        h3_low
      simp only [neg_zero] at htay_low
      have hquad_ge :
          -((A / 2) * l ^ 2 * N ^ (2 / 3 : ℝ)) ≤ (1 / 2) * (-cgfImbalance μ ν 0 m n) * l ^ 2 := by
        have h1 : cgfImbalance μ ν 0 m n ≤ A * N ^ (2 / 3 : ℝ) :=
          (le_abs_self _).trans hΔ₀_abs
        have hm := mul_le_mul_of_nonneg_right h1 (sq_nonneg l)
        linarith only [hm]
      have hy := young_quad_le_cubic (A₁ := A / 2) (η := c₂ / 12)
        (by positivity) (by positivity) hN_pos hl.1
      have hRl_ge : -K_low + (c₂ / 12) * N * l ^ 3 ≤ rainsMinusCGF μ ν m n l := by
        have hK_def : K_low = (A / 2) ^ 3 / (c₂ / 12) ^ 2 := rfl
        rw [hK_def]
        linarith only [htay_low, hquad_ge, hy]
      have hc_pre : c_mgf ≤ Real.exp (-K_low) := (min_le_right _ _).trans (min_le_left _ _)
      calc
        c_mgf * Real.exp (c_mgf * N * l ^ 3)
          ≤ Real.exp (-K_low) * Real.exp ((c₂ / 12) * N * l ^ 3) :=
            mul_le_mul hc_pre hexp_rate (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-K_low + (c₂ / 12) * N * l ^ 3) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (rainsMinusCGF μ ν m n l) := Real.exp_le_exp.mpr hRl_ge
        _ ≤ ∫ ω, Real.exp (l * (D.coupledHeight 0 0 ω m n - μ₀)) ∂uniformInputMeasure := by
            rw [← hRl_eq]
            exact integral_mono_ae hRl_int hfg_int hae_le
    · -- Small `1 ≤ N < N₁`: use `1 + l * Hbar ≤ exp(l * Hbar)` (`𝔼[Hbar] = 0`).
      have hlin_int : Integrable (fun z => 1 + l * Hbar z) (inputMeasure μ ν) := by
        rw [hHbar_eq]
        exact (integrable_const 1).add ((hH_int.sub (integrable_const μ₀)).const_mul l)
      have hlin_mean : (∫ z, (1 + l * Hbar z) ∂inputMeasure μ ν) = 1 := by
        have hHbar_int : Integrable Hbar (inputMeasure μ ν) := by
          rw [hHbar_eq]; exact hH_int.sub (integrable_const μ₀)
        rw [integral_add (integrable_const 1) (hHbar_int.const_mul l),
          integral_const, probReal_univ, one_smul, integral_const_mul]
        have hHbar_zero : ∫ z, Hbar z ∂inputMeasure μ ν = 0 := by
          dsimp [Hbar]
          rw [integral_sub hH_int (integrable_const _), integral_const, probReal_univ, one_smul,
            sub_self]
        rw [hHbar_zero, mul_zero, add_zero]
      have hge1 : 1 ≤ ∫ z, φ_l z ∂inputMeasure μ ν := by
        rw [← hlin_mean]
        exact integral_mono hlin_int hHbar_exp_int fun z => by
          dsimp only [φ_l]
          have he := Real.add_one_le_exp (l * Hbar z)
          linarith only [he]
      have hc_pre : c_mgf ≤ Real.exp (-(c₂ / 12) * N₁ * l₀ ^ 3) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hNl_le : N * l ^ 3 ≤ N₁ * l₀ ^ 3 :=
        mul_le_mul hN_small.le (pow_le_pow_left₀ hl.1 hl.2 3) (pow_nonneg hl.1 3)
          (zero_le_one.trans hN₁_ge)
      calc
        c_mgf * Real.exp (c_mgf * N * l ^ 3)
          ≤ Real.exp (-(c₂ / 12) * N₁ * l₀ ^ 3) * Real.exp ((c₂ / 12) * N * l ^ 3) :=
            mul_le_mul hc_pre hexp_rate (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (-(c₂ / 12) * N₁ * l₀ ^ 3 + (c₂ / 12) * N * l ^ 3) := (Real.exp_add _ _).symm
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by
            have hm := mul_le_mul_of_nonneg_left hNl_le (by positivity : 0 ≤ c₂ / 12)
            linarith only [hm])
        _ ≤ ∫ z, φ_l z ∂inputMeasure μ ν := hge1
  exact ⟨hHbar_exp_int, hlower_final, hupper_final⟩

/-- Theorem `thm:tails` (`eq:upper-tail`): matching upper-tail moderate-deviation bounds for the
centered stationary height `H_{m,n} - 𝔼[H_{m,n}]` throughout the zero-tilt characteristic window
under exact polymer convexity `PC` and `0 ∈ int(𝒟(μ) ∩ 𝒟(ν))` (`eq:0in_interior`). -/
theorem characteristic_upper_tail_moderate_deviations
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hPC : D.PolymerConvexOnGaps)
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν))
    {c₀ C₀ A : ℝ} (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀) (hA : 0 ≤ A) :
    ∃ c > 0, ∃ C > 0,
      ∀ {N : ℝ}, 1 ≤ N →
      ∀ {m n : ℕ},
        c₀ * N ≤ max (m : ℝ) (n : ℝ) →
        max (m : ℝ) (n : ℝ) ≤ C₀ * N →
        |(m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]| ≤ A * N ^ (2 / 3 : ℝ) →
      ∀ {t : ℝ}, 1 ≤ t → t ≤ c * N ^ (2 / 3 : ℝ) →
        let Hbar : (InputSite → ℝ) → ℝ :=
          fun ω => D.inputHeight ω m n - ∫ ω', D.inputHeight ω' m n ∂inputMeasure μ ν
        c * Real.exp (-C * t ^ (3 / 2 : ℝ)) ≤
            (inputMeasure μ ν).real {ω | t * N ^ (1 / 3 : ℝ) ≤ Hbar ω} ∧
          (inputMeasure μ ν).real {ω | t * N ^ (1 / 3 : ℝ) ≤ Hbar ω} ≤
            C * Real.exp (-c * t ^ (3 / 2 : ℝ)) := by
  obtain ⟨u, hu, v, hv, l₀, hl₀, hmgf⟩ :=
    D.characteristic_centered_mgf_bounds hnμ hnν hPC hdom hc₀ hcC hA
  obtain ⟨c, hc, C, hC, htail⟩ := exists_upper_tail_of_cubic_mgf hu hv hl₀
  refine ⟨c, hc, C, hC, ?_⟩
  intro N hN m n hmin hmax hwin t ht1 htc
  exact htail (inputMeasure μ ν)
    (fun ω => D.inputHeight ω m n - ∫ ω', D.inputHeight ω' m n ∂inputMeasure μ ν)
    hN (hmgf hN hmin hmax hwin) ht1 htc

end ConditionalUpdate

end LatticeGrowth
