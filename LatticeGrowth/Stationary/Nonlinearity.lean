module

public import LatticeGrowth.Analysis.ConvexOrthogonality
public import LatticeGrowth.Analysis.PolymerConvexity
public import LatticeGrowth.EW.AffineRegression
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict positivity of the nonlinearity coefficient

This module formalizes the nonlinearity coefficient `C_3(μ, ν)` (`eq:nonlinearity-coefficient`) and
proves Proposition `prop:cumulant-dichotomy`:
1. Under microscopic convexity `(C)`, `0 ≤ C_3(μ, ν)`, and `C_3(μ, ν) = 0` holds if and only if
   every conditional-quantile slice `θ_u` (`u ∈ (0, 1)`) is affine on the attainable gap set `S`
   (`prop:cumulant-dichotomy` (i), `(a) ↔ (b)`).
2. Under approximate polymer convexity `(APC)` (and hence also under `(PC)`), strict positivity
   `0 < C_3(μ, ν)` holds for all nondegenerate boundary laws with finite third absolute moments
   (`prop:cumulant-dichotomy` (ii)).

To exclude the equality case under `(APC)` without importing external Gaussian/gamma
characterization theorems, an affine update `θ_u(v) = A(u) + B(u)(v - d)` is tested directly
against the local `APC` bound at small `r > 0`, forcing binary slopes `B(u) ∈ {0, 1}` on `(0, 1)`.
Product-measure preservation (`prop:resampling` (i)) and zero covariance of the resampled outputs
then force `A(U) = 𝔼[X]` almost surely and `(X' - 𝔼[X])(Y' - 𝔼[Y]) = 0` almost surely,
contradicting independence and nondegeneracy.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LatticeGrowth

/-- Third centered moment (third cumulant) `κ_3(η) = 𝔼[(X - 𝔼[X])^3]` of a real probability law
(`eq:nonlinearity-coefficient`). -/
@[expose] noncomputable def thirdCumulant (η : Measure ℝ) : ℝ :=
  ∫ x, (x - ∫ z, z ∂η) ^ 3 ∂η

/-- Nonlinearity coefficient `C_3(μ, ν) = κ_3(μ) / Var(μ) + κ_3(ν) / Var(ν)`
(`eq:nonlinearity-coefficient`). -/
@[expose] noncomputable def nonlinearityCoeff (μ ν : Measure ℝ) : ℝ :=
  thirdCumulant μ / Var[id; μ] + thirdCumulant ν / Var[id; ν]

section ElementaryBounds

/-- Elementary global cubic lower bound `1 + x + x^2 / 2 + x^3 / 6 ≤ exp x` valid for all `x ∈ ℝ`,
proved by integrating `1 + x ≤ exp x` twice from `0`. -/
private theorem one_add_cubic_le_exp (x : ℝ) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  let g : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2)
  let f : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
  have hsq_base : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := fun t => by
    have hmul : HasDerivAt (fun s : ℝ => s * s) (1 * t + t * 1) t :=
      (hasDerivAt_id t).mul (hasDerivAt_id t)
    convert hmul using 1
    · funext s; ring
    · ring
  have hcb_base : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := fun t => by
    have hmul : HasDerivAt (fun s : ℝ => s ^ 2 * s) (2 * t * t + t ^ 2 * 1) t :=
      (hsq_base t).mul (hasDerivAt_id t)
    convert hmul using 1
    · funext s; ring
    · ring
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp t - (1 + t)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 2) (1 + t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have := (hsq_base t).div_const (2 : ℝ)
        convert this using 1; ring
      have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      exact hlin.add hsq
    exact (Real.hasDerivAt_exp t).sub h1
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (g t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 2 + s ^ 3 / 6) (1 + t + t ^ 2 / 2) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have := (hsq_base t).div_const (2 : ℝ)
        convert this using 1; ring
      have hcb : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
        have := (hcb_base t).div_const (6 : ℝ)
        convert this using 1; ring
      have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      exact (hlin.add hsq).add hcb
    exact (Real.hasDerivAt_exp t).sub h1
  have hg'_nn : ∀ t : ℝ, 0 ≤ Real.exp t - (1 + t) := fun t => by
    linarith [Real.add_one_le_exp t]
  have hg_mono : Monotone g := monotone_of_deriv_nonneg
    (fun t => (hg_deriv t).differentiableAt)
    (fun t => by rw [(hg_deriv t).deriv]; exact hg'_nn t)
  have hg0 : g 0 = 0 := by simp [g]
  have hf0 : f 0 = 0 := by simp [f]
  rcases le_or_gt 0 x with hx | hx
  · have hmono_pos : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hf_deriv t).deriv]
        have : 0 ≤ t := interior_subset (s := Ici (0 : ℝ)) ht
        simpa [hg0] using hg_mono this)
    have hfx : f 0 ≤ f x := hmono_pos (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
    dsimp [f] at hfx hf0
    linarith
  · have hanti_neg : AntitoneOn f (Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hf_deriv t).deriv]
        have : t ≤ 0 := interior_subset (s := Iic (0 : ℝ)) ht
        simpa [hg0] using hg_mono this)
    have hfx : f 0 ≤ f x := hanti_neg hx.le (le_rfl : (0 : ℝ) ∈ Iic 0) hx.le
    dsimp [f] at hfx hf0
    linarith

/-- Elementary upper bound `exp y ≤ 1 + 2 y` for `0 ≤ y ≤ 1 / 2`, deduced from
`1 - y ≤ exp (-y)`. -/
private theorem exp_le_one_add_two_mul {y : ℝ} (_hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    Real.exp y ≤ 1 + 2 * y := by
  have h1 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have hpos : 0 < 1 - y := by linarith
  have hprod : 1 ≤ (1 - y) * (1 + 2 * y) := by nlinarith
  have hexp_mul : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hle : Real.exp y * (1 - y) ≤ 1 := by
    calc
      Real.exp y * (1 - y) ≤ Real.exp y * Real.exp (-y) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le
      _ = 1 := hexp_mul
  calc
    Real.exp y = (Real.exp y * (1 - y)) / (1 - y) := by field_simp [hpos.ne']
    _ ≤ 1 / (1 - y) := div_le_div_of_nonneg_right hle hpos.le
    _ ≤ 1 + 2 * y := (div_le_iff₀ hpos).mpr (by linarith)

/-- A continuous midpoint-affine function on a nontrivial convex subset `S ⊆ ℝ` is globally affine
on `S`. -/
private theorem exists_affine_of_midpoint_eq {S : Set ℝ} (hS : Convex ℝ S)
    (hnt : S.Nontrivial) {f : ℝ → ℝ} (hcont : ContinuousOn f S)
    (hmid : ∀ x ∈ S, ∀ y ∈ S, f ((x + y) / 2) = (f x + f y) / 2) :
    ∃ α β : ℝ, ∀ v ∈ S, f v = α + β * v := by
  have hseg : ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      f ((1 - t) * x + t * y) = (1 - t) * f x + t * f y := by
    intro x hx y hy
    let E : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | f ((1 - t) * x + t * y) = (1 - t) * f x + t * f y}
    have h0E : (0 : ℝ) ∈ E := ⟨⟨le_rfl, zero_le_one⟩, by simp⟩
    have h1E : (1 : ℝ) ∈ E := ⟨⟨zero_le_one, le_rfl⟩, by simp⟩
    have hmidE : ∀ s ∈ E, ∀ t ∈ E, (s + t) / 2 ∈ E := by
      intro s hs t ht
      have hsS : (1 - s) * x + s * y ∈ S :=
        hS hx hy (sub_nonneg.mpr hs.1.2) hs.1.1 (sub_add_cancel 1 s)
      have htS : (1 - t) * x + t * y ∈ S :=
        hS hx hy (sub_nonneg.mpr ht.1.2) ht.1.1 (sub_add_cancel 1 t)
      refine ⟨⟨by linarith [hs.1.1, ht.1.1], by linarith [hs.1.2, ht.1.2]⟩, ?_⟩
      have harg : (1 - (s + t) / 2) * x + (s + t) / 2 * y =
          (((1 - s) * x + s * y) + ((1 - t) * x + t * y)) / 2 := by ring
      rw [harg, hmid _ hsS _ htS, hs.2, ht.2]
      ring
    have hclosedE : IsClosed E := by
      let φ : ℝ → ℝ := fun t => (1 - t) * x + t * y
      have hφ_cont : Continuous φ :=
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      have hφ_maps : MapsTo φ (Icc (0 : ℝ) 1) S := fun t ht =>
        hS hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have hlhs : ContinuousOn (fun t => f (φ t)) (Icc (0 : ℝ) 1) :=
        hcont.comp hφ_cont.continuousOn hφ_maps
      have hrhs : ContinuousOn (fun t : ℝ => (1 - t) * f x + t * f y) (Icc (0 : ℝ) 1) :=
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)).continuousOn
      have heq : E = ({t ∈ Icc (0 : ℝ) 1 | f (φ t) ≤ (1 - t) * f x + t * f y}) ∩
          ({t ∈ Icc (0 : ℝ) 1 | (1 - t) * f x + t * f y ≤ f (φ t)}) := by
        ext t
        simp only [E, φ, mem_inter_iff]
        exact ⟨fun ⟨ht, h⟩ => ⟨⟨ht, h.le⟩, ⟨ht, h.ge⟩⟩,
          fun ⟨⟨ht, h1⟩, ⟨_, h2⟩⟩ => ⟨ht, le_antisymm h1 h2⟩⟩
      rw [heq]
      exact (isClosed_Icc.isClosed_le hlhs hrhs).inter (isClosed_Icc.isClosed_le hrhs hlhs)
    intro t₀ ht₀
    suffices t₀ ∈ E from this.2
    by_contra hnot
    let Lset : Set ℝ := E ∩ Iic t₀
    let Rset : Set ℝ := E ∩ Ici t₀
    have hL_ne : Lset.Nonempty := ⟨0, h0E, ht₀.1⟩
    have hR_ne : Rset.Nonempty := ⟨1, h1E, ht₀.2⟩
    have hL_bdd : BddAbove Lset := ⟨t₀, fun _ h => h.2⟩
    have hR_bdd : BddBelow Rset := ⟨t₀, fun _ h => h.2⟩
    have hL_mem : sSup Lset ∈ Lset := (hclosedE.inter isClosed_Iic).csSup_mem hL_ne hL_bdd
    have hR_mem : sInf Rset ∈ Rset := (hclosedE.inter isClosed_Ici).csInf_mem hR_ne hR_bdd
    let l : ℝ := sSup Lset
    let r : ℝ := sInf Rset
    have hlt : l < t₀ := lt_of_le_of_ne hL_mem.2 fun h => hnot (h ▸ hL_mem.1)
    have hrt : t₀ < r := lt_of_le_of_ne hR_mem.2 fun h => hnot (h.symm ▸ hR_mem.1)
    have hmE : (l + r) / 2 ∈ E := hmidE l hL_mem.1 r hR_mem.1
    rcases le_total ((l + r) / 2) t₀ with hle | hge
    · have : (l + r) / 2 ≤ l := le_csSup hL_bdd ⟨hmE, hle⟩
      linarith
    · have : r ≤ (l + r) / 2 := csInf_le hR_bdd ⟨hmE, hge⟩
      linarith
  obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := hnt
  have hex : ∃ v₀ ∈ S, ∃ v₁ ∈ S, v₀ < v₁ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨x₀, hx₀, x₁, hx₁, hlt⟩
    · exact ⟨x₁, hx₁, x₀, hx₀, hgt⟩
  obtain ⟨v₀, hv₀, v₁, hv₁, hv₀₁⟩ := hex
  let β : ℝ := (f v₁ - f v₀) / (v₁ - v₀)
  let α : ℝ := f v₀ - β * v₀
  have hdiff : 0 < v₁ - v₀ := sub_pos.mpr hv₀₁
  refine ⟨α, β, fun v hv => ?_⟩
  rcases lt_trichotomy v v₀ with hlt0 | rfl | hgt0
  · have hv1v : 0 < v₁ - v := by linarith
    let t : ℝ := (v₀ - v) / (v₁ - v)
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hv1v.le, (div_le_one hv1v).mpr (by linarith)⟩
    have hcomb : (1 - t) * v + t * v₁ = v₀ := by dsimp [t]; field_simp [hv1v.ne']; ring
    have heq := hseg v hv v₁ hv₁ t ht
    rw [hcomb] at heq
    have h1t_pos : 0 < 1 - t := by
      have : 1 - t = (v₁ - v₀) / (v₁ - v) := by dsimp [t]; field_simp [hv1v.ne']; ring
      rw [this]; exact div_pos hdiff hv1v
    have hsolve : (1 - t) * f v = (1 - t) * (α + β * v) := by
      dsimp [α, β, t] at heq ⊢
      field_simp [hv1v.ne', hdiff.ne'] at heq ⊢
      linarith
    exact mul_left_cancel₀ h1t_pos.ne' hsolve
  · dsimp [α]; ring
  · rcases le_or_gt v v₁ with hle1 | hgt1
    · let t : ℝ := (v - v₀) / (v₁ - v₀)
      have ht : t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hdiff.le, (div_le_one hdiff).mpr (by linarith)⟩
      have hcomb : (1 - t) * v₀ + t * v₁ = v := by dsimp [t]; field_simp [hdiff.ne']; ring
      have heq := hseg v₀ hv₀ v₁ hv₁ t ht
      rw [hcomb] at heq
      rw [heq]
      dsimp [α, β, t]
      field_simp [hdiff.ne']
      ring
    · have hvv0 : 0 < v - v₀ := by linarith
      let t : ℝ := (v₁ - v₀) / (v - v₀)
      have ht0 : 0 < t := div_pos hdiff hvv0
      have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, (div_le_one hvv0).mpr (by linarith)⟩
      have hcomb : (1 - t) * v₀ + t * v = v₁ := by dsimp [t]; field_simp [hvv0.ne']; ring
      have heq := hseg v₀ hv₀ v hv t ht
      rw [hcomb] at heq
      have hsolve : t * f v = t * (α + β * v) := by
        dsimp [α, β, t] at heq ⊢
        field_simp [hvv0.ne', hdiff.ne'] at heq ⊢
        linarith
      exact mul_left_cancel₀ ht0.ne' hsolve

/-- Small-`r` APC test on an affine update: if `(1 - p) exp(-r p h) + p exp(r (1 - p) h) ≤ exp(C r^3)`
holds for all `0 < r ≤ r₀` satisfying `-(log (1 / r))^2 ≤ vm`, with `p ∈ [0, 1]` and `h > 0`,
then `p * (1 - p) = 0`. -/
private theorem binary_slope_of_apc_bound {r₀ C_APC vm hstep p : ℝ}
    (hr₀ : 0 < r₀) (hC_nn : 0 ≤ C_APC) (hh_pos : 0 < hstep) (hp_range : p ∈ Icc (0 : ℝ) 1)
    (hapc : ∀ r ∈ Ioc 0 r₀, -(Real.log (1 / r)) ^ 2 ≤ vm →
      (1 - p) * Real.exp (-r * p * hstep) + p * Real.exp (r * (1 - p) * hstep) ≤
        Real.exp (C_APC * r ^ 3)) :
    p * (1 - p) = 0 := by
  have hnn : 0 ≤ p * (1 - p) := mul_nonneg hp_range.1 (sub_nonneg.mpr hp_range.2)
  rcases eq_or_lt_of_le hnn with hzero | hstrict
  · exact hzero.symm
  · exfalso
    let K : ℝ := 2 * C_APC + hstep ^ 3 / 6 + 1
    have hK_pos : 0 < K := by dsimp [K]; positivity
    let r₁ : ℝ := Real.exp (-(Real.sqrt (max (-vm) 0) + 1))
    let r₂ : ℝ := (2 * (C_APC + 1))⁻¹
    let r₃ : ℝ := (p * (1 - p) * hstep ^ 2) / (4 * K)
    obtain ⟨r, hr_pos, hr_le_r₀, hr_le_one, hr_le_r₁, hr_le_r₂, hr_le_r₃⟩ :
        ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ r ≤ 1 ∧ r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ := by
      let r := min (min r₀ 1) (min r₁ (min r₂ r₃))
      have hr₁ : 0 < r₁ := Real.exp_pos _
      have hr₂ : 0 < r₂ := by dsimp [r₂]; positivity
      have hr₃ : 0 < r₃ := div_pos (mul_pos hstrict (pow_pos hh_pos 2)) (by positivity)
      exact ⟨r, by positivity,
        (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hcut : -(Real.log (1 / r)) ^ 2 ≤ vm := by
      have h1r : 1 / r₁ ≤ 1 / r := one_div_le_one_div_of_le hr_pos hr_le_r₁
      have hlog1 : Real.sqrt (max (-vm) 0) + 1 ≤ Real.log (1 / r) := by
        have : Real.log (1 / r₁) ≤ Real.log (1 / r) :=
          Real.log_le_log (one_div_pos.mpr (Real.exp_pos _)) h1r
        have hsimp : Real.log (1 / r₁) = Real.sqrt (max (-vm) 0) + 1 := by
          dsimp [r₁]
          rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
        linarith
      have hsq : max (-vm) 0 ≤ (Real.log (1 / r)) ^ 2 := by
        have hsqrt_nn : 0 ≤ Real.sqrt (max (-vm) 0) := Real.sqrt_nonneg _
        have : (Real.sqrt (max (-vm) 0)) ^ 2 ≤ (Real.log (1 / r)) ^ 2 := by nlinarith
        rwa [Real.sq_sqrt (le_max_right _ _)] at this
      linarith [le_max_left (-vm) 0]
    have hapc_ineq := hapc r ⟨hr_pos, hr_le_r₀⟩ hcut
    have hlow1 := one_add_cubic_le_exp (-r * p * hstep)
    have hlow2 := one_add_cubic_le_exp (r * (1 - p) * hstep)
    have hp0 : 0 ≤ p := hp_range.1
    have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp_range.2
    have hlhs_low :
        1 + (1 / 2) * p * (1 - p) * hstep ^ 2 * r ^ 2 +
          (1 / 6) * p * (1 - p) * (1 - 2 * p) * hstep ^ 3 * r ^ 3 ≤
        (1 - p) * Real.exp (-r * p * hstep) + p * Real.exp (r * (1 - p) * hstep) := by
      have hm1 := mul_le_mul_of_nonneg_left hlow1 hp1
      have hm2 := mul_le_mul_of_nonneg_left hlow2 hp0
      linarith
    have hCr3_nn : 0 ≤ C_APC * r ^ 3 := mul_nonneg hC_nn (pow_nonneg hr_pos.le 3)
    have hCr3_half : C_APC * r ^ 3 ≤ 1 / 2 := by
      have hr3_le_r : r ^ 3 ≤ r := by nlinarith [hr_pos, hr_le_one]
      have hCr_le : C_APC * r ≤ (C_APC + 1) * r₂ := by
        calc
          C_APC * r ≤ (C_APC + 1) * r := by nlinarith [hr_pos]
          _ ≤ (C_APC + 1) * r₂ := mul_le_mul_of_nonneg_left hr_le_r₂ (by positivity)
      have hr₂_val : (C_APC + 1) * r₂ = 1 / 2 := by dsimp [r₂]; field_simp
      nlinarith
    have hrhs_high : Real.exp (C_APC * r ^ 3) ≤ 1 + 2 * C_APC * r ^ 3 := by
      have := exp_le_one_add_two_mul hCr3_nn hCr3_half
      linarith
    have hterm : -(hstep ^ 3 / 6) * r ^ 3 ≤
        (1 / 6) * p * (1 - p) * (1 - 2 * p) * hstep ^ 3 * r ^ 3 := by
      have hp_abs : -1 ≤ p * (1 - p) * (1 - 2 * p) := by nlinarith [hp0, hp1, sq_nonneg p]
      have hr3_nn : 0 ≤ hstep ^ 3 * r ^ 3 := by positivity
      nlinarith
    have hcomb_r : ((1 / 2) * p * (1 - p) * hstep ^ 2) * r ^ 2 ≤ (K * r) * r ^ 2 := by
      have hKr3 : (K * r) * r ^ 2 = 2 * C_APC * r ^ 3 + (hstep ^ 3 / 6) * r ^ 3 + r ^ 3 := by
        dsimp [K]; ring
      have hr3_nn : 0 ≤ r ^ 3 := pow_nonneg hr_pos.le 3
      linarith [hlhs_low, hapc_ineq, hrhs_high, hterm, hKr3]
    have hdiv : (1 / 2) * p * (1 - p) * hstep ^ 2 ≤ K * r :=
      le_of_mul_le_mul_right hcomb_r (pow_pos hr_pos 2)
    have hKr_le : K * r ≤ (1 / 4) * p * (1 - p) * hstep ^ 2 := by
      calc
        K * r ≤ K * r₃ := mul_le_mul_of_nonneg_left hr_le_r₃ hK_pos.le
        _ = (1 / 4) * p * (1 - p) * hstep ^ 2 := by dsimp [r₃]; field_simp [hK_pos.ne']
    have hpos_p : 0 < p * (1 - p) * hstep ^ 2 := mul_pos hstrict (pow_pos hh_pos 2)
    linarith

end ElementaryBounds

section NondegeneracyAndMoments

/-- A nondegenerate probability law on `ℝ` puts strictly positive mass outside every singleton. -/
theorem measure_compl_singleton_pos_of_ne_dirac {η : Measure ℝ} [IsProbabilityMeasure η]
    (hn : ∀ x : ℝ, η ≠ Measure.dirac x) (c : ℝ) :
    0 < η ({c}ᶜ) := by
  rw [pos_iff_ne_zero]
  intro hzero
  apply hn c
  ext s hs
  have hdiff : η (s \ {c}) = 0 := measure_mono_null (fun _ hx => hx.2) hzero
  have hunion : s = (s ∩ {c}) ∪ (s \ {c}) := (inter_union_sdiff s {c}).symm
  have hdisj : Disjoint (s ∩ {c}) (s \ {c}) := disjoint_inf_sdiff
  rw [hunion, measure_union hdisj (hs.diff (measurableSet_singleton c)), hdiff, add_zero,
    ← hunion]
  by_cases hc : c ∈ s
  · have hinter : s ∩ {c} = {c} := inter_eq_right.mpr (singleton_subset_iff.mpr hc)
    have hsing : η {c} = 1 := by
      have htot : η {c} + η ({c}ᶜ) = 1 := by
        rw [measure_add_measure_compl (measurableSet_singleton c), measure_univ]
      simpa [hzero] using htot
    rw [hinter, hsing, Measure.dirac_apply' c hs, Set.indicator_of_mem hc, Pi.one_apply]
  · have hinter : s ∩ {c} = ∅ := by
      ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hxs, rfl⟩; exact hc hxs
    rw [hinter, measure_empty, Measure.dirac_apply' c hs, Set.indicator_of_notMem hc]

/-- A nondegenerate square-integrable real probability law has strictly positive variance. -/
theorem variance_pos_of_ne_dirac {η : Measure ℝ} [IsProbabilityMeasure η]
    (hn : ∀ x : ℝ, η ≠ Measure.dirac x) (hη₂ : MemLp id 2 η) :
    0 < Var[id; η] := by
  rcases eq_or_lt_of_le (variance_nonneg id η) with h0 | hpos
  · exfalso
    let m : ℝ := ∫ x, x ∂η
    have hint_sq : Integrable (fun x : ℝ => (x - m) ^ 2) η :=
      (hη₂.sub (memLp_const m)).integrable_sq
    have hvar : Var[id; η] = ∫ x, (x - m) ^ 2 ∂η := by
      simpa [m] using variance_eq_integral (X := id) aemeasurable_id
    have hint0 : ∫ x, (x - m) ^ 2 ∂η = 0 := hvar.symm.trans h0.symm
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg (x - m))
      hint_sq).mp hint0
    have hae' : ∀ᵐ x ∂η, x = m := hae.mono fun x hx => sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    have hnull : η ({m}ᶜ) = 0 := by
      rw [ae_iff] at hae'
      exact hae'
    exact (measure_compl_singleton_pos_of_ne_dirac hn m).ne' hnull
  · exact hpos

/-- Centered power integrability up to degree `3` from `MemLp id 3 η` on a probability space. -/
private theorem integrable_centered_pow_of_memLp_three {η : Measure ℝ} [IsProbabilityMeasure η]
    (hη₃ : MemLp id 3 η) :
    let m := ∫ z, z ∂η
    MemLp id 2 η ∧ Integrable id η ∧
      ∀ k ≤ 3, Integrable (fun x : ℝ => (x - m) ^ k) η ∧
        Integrable (fun x : ℝ => |x - m| ^ k) η := by
  intro m
  have hη₂ : MemLp id 2 η := hη₃.mono_exponent (by norm_num)
  have hη₁ : Integrable id η := hη₃.integrable (by norm_num)
  have hc₃ : MemLp (fun x : ℝ => x - m) 3 η := hη₃.sub (memLp_const m)
  refine ⟨hη₂, hη₁, fun k hk => ?_⟩
  interval_cases k
  · simp
  · have hi : Integrable (fun x : ℝ => x - m) η := hc₃.integrable (by norm_num)
    simpa using And.intro hi hi.abs
  · have hi : Integrable (fun x : ℝ => (x - m) ^ 2) η :=
      (hc₃.mono_exponent (by norm_num : (2 : ENNReal) ≤ 3)).integrable_sq
    refine ⟨hi, ?_⟩
    simpa [sq_abs] using hi
  · have hnorm : Integrable (fun x : ℝ => ‖x - m‖ ^ 3) η := by
      simpa using hc₃.integrable_norm_rpow (by norm_num) (by norm_num)
    have habs : Integrable (fun x : ℝ => |x - m| ^ 3) η := by
      simpa only [Real.norm_eq_abs] using hnorm
    refine ⟨?_, habs⟩
    refine habs.mono' ((aestronglyMeasurable_id.sub aestronglyMeasurable_const).pow 3)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]

end NondegeneracyAndMoments

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (D : ConditionalUpdate μ ν)

local notation "𝒰" => (volume.restrict (Ioo (0 : ℝ) 1))
local notation "S" => gapSet μ.support ν.support

local instance : IsProbabilityMeasure 𝒰 := ⟨by simp [Real.volume_Ioo]⟩

/-- Uniformly averaged conditional quantile `Θ(v) = ∫_{(0,1)} θ_u(v) du`
(`prop:cumulant-dichotomy`). -/
@[expose] noncomputable def averagedTheta (v : ℝ) : ℝ :=
  ∫ u, D.theta u v ∂𝒰

/-- Normalized convex regression residual `h(v)` in `prop:cumulant-dichotomy`:
`h(v) = (Θ(v) - 𝔼[X]) / Var(X) + (Θ(v) - v - 𝔼[Y]) / Var(Y)`. -/
@[expose] noncomputable def nonlinearityConvexFn (v : ℝ) : ℝ :=
  (D.averagedTheta v - ∫ x, x ∂μ) / Var[id; μ] +
    (D.averagedTheta v - v - ∫ y, y ∂ν) / Var[id; ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- `Θ = D.averagedTheta` is Borel measurable on `ℝ`. -/
theorem measurable_averagedTheta : Measurable D.averagedTheta := by
  have heq : D.averagedTheta = fun v => ∫ x, x ∂D.kernel v :=
    funext D.integral_theta_eq_kernel
  rw [heq]
  exact (stronglyMeasurable_id.integral_kernel (κ := D.kernel)).measurable

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- `h = D.nonlinearityConvexFn` is Borel measurable on `ℝ`. -/
theorem measurable_nonlinearityConvexFn : Measurable D.nonlinearityConvexFn :=
  ((D.measurable_averagedTheta.sub_const _).div_const _).add
    (((D.measurable_averagedTheta.sub measurable_id).sub_const _).div_const _)

/-- Under nondegeneracy and finite second moments, the attainable gap set `S` contains at least two
distinct points. -/
theorem nontrivial_gapSet_of_ne_dirac
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hμ₂ : MemLp id 2 μ) (hν₂ : MemLp id 2 ν) :
    Set.Nontrivial S := by
  have hvpos : 0 < Var[id; gapLaw μ ν] := by
    rw [variance_gapLaw μ ν hμ₂ hν₂]
    exact add_pos (variance_pos_of_ne_dirac hnμ hμ₂) (variance_pos_of_ne_dirac hnν hν₂)
  have hne : Set.Nonempty S := by
    obtain ⟨x, hx⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
    obtain ⟨y, hy⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
    rw [gapSet_eq_image_sub]
    exact ⟨x - y, (x, y), ⟨hx, hy⟩, rfl⟩
  by_contra hnot
  rw [Set.not_nontrivial_iff] at hnot
  obtain ⟨c, hcS⟩ := hne
  have hsub : S ⊆ {c} := fun x hx => mem_singleton_iff.mpr (hnot hx hcS)
  have haeS : ∀ᵐ v ∂gapLaw μ ν, v ∈ S := gapSet_mem_ae_gapLaw μ ν
  have hae : ∀ᵐ v ∂gapLaw μ ν, v = c := haeS.mono fun v hv => hsub hv
  have hnull : (gapLaw μ ν) ({c}ᶜ) = 0 := by
    rw [ae_iff] at hae
    exact hae
  have hn_gap : ∀ z : ℝ, gapLaw μ ν ≠ Measure.dirac z := by
    intro z hz
    rw [hz] at hvpos
    have hdir0 : Var[id; Measure.dirac z] = 0 := by
      rw [variance_eq_integral aemeasurable_id, integral_dirac, integral_dirac]
      simp
    linarith
  exact (measure_compl_singleton_pos_of_ne_dirac hn_gap c).ne' hnull

/-- Under `(M)` and `Integrable id μ`, every slice `u ↦ D.theta u v` (`v ∈ S`) is integrable on
`𝒰 = Unif(0, 1)`. -/
theorem integrable_theta_level (hM : D.MonotoneOnGaps) (hμ₁ : Integrable id μ)
    {v : ℝ} (hv : v ∈ S) :
    Integrable (fun u => D.theta u v) 𝒰 := by
  let Q : Measure (ℝ × ℝ) := Measure.prod 𝒰 (gapLaw μ ν)
  have hpair : MeasurePreserving D.pair Q (μ.prod ν) := ⟨D.measurable_pair, D.map_pair⟩
  have hfst : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have hX : Integrable (fun q : ℝ × ℝ => D.theta q.1 q.2) Q := by
    have : (fun q : ℝ × ℝ => D.theta q.1 q.2) = Prod.fst ∘ D.pair := rfl
    rw [this]
    exact (hfst.comp hpair).integrable_comp_of_integrable hμ₁
  have hae_int : ∀ᵐ v₀ ∂gapLaw μ ν, Integrable (fun u => D.theta u v₀) 𝒰 :=
    hX.prod_left_ae
  have haeS : ∀ᵐ v₀ ∂gapLaw μ ν, v₀ ∈ S := gapSet_mem_ae_gapLaw μ ν
  obtain ⟨v₀, hv₀S, hv₀_int⟩ : ∃ v₀ ∈ S, Integrable (fun u => D.theta u v₀) 𝒰 :=
    (haeS.and hae_int).exists
  have hdiff_int : Integrable (fun u => D.theta u v - D.theta u v₀) 𝒰 := by
    have hm : AEStronglyMeasurable (fun u => D.theta u v - D.theta u v₀) 𝒰 :=
      ((measurable_lowerQuantile (D.kernel v)).sub
        (measurable_lowerQuantile (D.kernel v₀))).aestronglyMeasurable
    refine (integrable_const |v - v₀|).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs]
    have hlip := (hM.lipschitzOnWith hu).dist_le_mul v hv v₀ hv₀S
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hlip
  have heq : (fun u => D.theta u v) = fun u => (D.theta u v - D.theta u v₀) + D.theta u v₀ := by
    funext u; ring
  rw [heq]
  exact hdiff_int.add hv₀_int

/-- Under `(M)` and `MemLp id 2 μ`, every slice `u ↦ (D.theta u v)^2` (`v ∈ S`) is integrable on
`𝒰 = Unif(0, 1)`. -/
theorem integrable_sq_theta_level (hM : D.MonotoneOnGaps) (hμ₂ : MemLp id 2 μ)
    {v : ℝ} (hv : v ∈ S) :
    Integrable (fun u => (D.theta u v) ^ 2) 𝒰 := by
  let Q : Measure (ℝ × ℝ) := Measure.prod 𝒰 (gapLaw μ ν)
  have hpair : MeasurePreserving D.pair Q (μ.prod ν) := ⟨D.measurable_pair, D.map_pair⟩
  have hfst : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have hX2 : Integrable (fun q : ℝ × ℝ => (D.theta q.1 q.2) ^ 2) Q := by
    have : (fun q : ℝ × ℝ => (D.theta q.1 q.2) ^ 2) = (fun x : ℝ => x ^ 2) ∘ (Prod.fst ∘ D.pair) :=
      rfl
    rw [this]
    exact (hfst.comp hpair).integrable_comp_of_integrable hμ₂.integrable_sq
  have hae_int : ∀ᵐ v₀ ∂gapLaw μ ν, Integrable (fun u => (D.theta u v₀) ^ 2) 𝒰 :=
    hX2.prod_left_ae
  have haeS : ∀ᵐ v₀ ∂gapLaw μ ν, v₀ ∈ S := gapSet_mem_ae_gapLaw μ ν
  obtain ⟨v₀, hv₀S, hv₀_int⟩ : ∃ v₀ ∈ S, Integrable (fun u => (D.theta u v₀) ^ 2) 𝒰 :=
    (haeS.and hae_int).exists
  have hm : AEStronglyMeasurable (fun u => (D.theta u v) ^ 2) 𝒰 :=
    ((measurable_lowerQuantile (D.kernel v)).pow_const 2).aestronglyMeasurable
  refine ((hv₀_int.const_mul 2).add (integrable_const (2 * (v - v₀) ^ 2))).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (D.theta u v) ^ 2 ≤ 2 * (D.theta u v₀) ^ 2 + 2 * (v - v₀) ^ 2
  have hlip := (hM.lipschitzOnWith hu).dist_le_mul v hv v₀ hv₀S
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hlip
  have hsq_diff : (D.theta u v - D.theta u v₀) ^ 2 ≤ (v - v₀) ^ 2 := by
    rw [← sq_abs (D.theta u v - D.theta u v₀), ← sq_abs (v - v₀)]
    exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
  have h2 : (D.theta u v) ^ 2 ≤ 2 * (D.theta u v₀) ^ 2 + 2 * (D.theta u v - D.theta u v₀) ^ 2 := by
    nlinarith [sq_nonneg (D.theta u v₀ - (D.theta u v - D.theta u v₀))]
  linarith

/-- Under `(M)` and `Integrable id μ`, `Θ = D.averagedTheta` is `1`-Lipschitz and continuous on
`S`. -/
theorem continuousOn_averagedTheta (hM : D.MonotoneOnGaps) (hμ₁ : Integrable id μ) :
    ContinuousOn D.averagedTheta S := by
  have hlip : ∀ v ∈ S, ∀ w ∈ S, |D.averagedTheta v - D.averagedTheta w| ≤ |v - w| := by
    intro v hv w hw
    unfold averagedTheta
    rw [← integral_sub (D.integrable_theta_level hM hμ₁ hv) (D.integrable_theta_level hM hμ₁ hw)]
    calc
      |∫ u, (D.theta u v - D.theta u w) ∂𝒰|
        ≤ ∫ u, |D.theta u v - D.theta u w| ∂𝒰 := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun u => D.theta u v - D.theta u w)
      _ ≤ ∫ _u, |v - w| ∂𝒰 := by
          refine integral_mono_ae ((D.integrable_theta_level hM hμ₁ hv).sub
            (D.integrable_theta_level hM hμ₁ hw)).abs (integrable_const |v - w|) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have h := (hM.lipschitzOnWith hu).dist_le_mul v hv w hw
          simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h
      _ = |v - w| := by simp
  rw [Metric.continuousOn_iff]
  intro v hv ε hε
  refine ⟨ε, hε, fun w hw hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  exact (hlip w hw v hv).trans_lt hdist

/-- Under `(C)` and `Integrable id μ`, `Θ = D.averagedTheta` is convex on `S`. -/
theorem convexOn_averagedTheta (hC : D.ConvexOnGaps) (hμ₁ : Integrable id μ) :
    ConvexOn ℝ S D.averagedTheta := by
  have hM : D.MonotoneOnGaps := hC.monotoneOnGaps
  have hconvS : Convex ℝ S := (hC (1 / 2) (by constructor <;> norm_num)).1.1
  refine ⟨hconvS, fun v hv w hw a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hvw : a * v + b * w ∈ S := hconvS hv hw ha hb hab
  unfold averagedTheta
  have hint_lhs : Integrable (fun u => D.theta u (a * v + b * w)) 𝒰 :=
    D.integrable_theta_level hM hμ₁ hvw
  have hint_rhs : Integrable (fun u => a * D.theta u v + b * D.theta u w) 𝒰 :=
    ((D.integrable_theta_level hM hμ₁ hv).const_mul a).add
      ((D.integrable_theta_level hM hμ₁ hw).const_mul b)
  calc
    ∫ u, D.theta u (a * v + b * w) ∂𝒰
      ≤ ∫ u, (a * D.theta u v + b * D.theta u w) ∂𝒰 := by
        refine integral_mono_ae hint_lhs hint_rhs ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        simpa only [smul_eq_mul] using (hC u hu).1.2 hv hw ha hb hab
    _ = a * (∫ u, D.theta u v ∂𝒰) + b * (∫ u, D.theta u w ∂𝒰) := by
        rw [integral_add ((D.integrable_theta_level hM hμ₁ hv).const_mul a)
          ((D.integrable_theta_level hM hμ₁ hw).const_mul b),
          integral_const_mul, integral_const_mul]

/-- Under `(C)`, nondegeneracy, and finite second moments, `h = D.nonlinearityConvexFn` is convex
and continuous on `S`. -/
theorem convexOn_and_continuousOn_nonlinearityConvexFn
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hμ₂ : MemLp id 2 μ) (hν₂ : MemLp id 2 ν)
    (hC : D.ConvexOnGaps) :
    ConvexOn ℝ S D.nonlinearityConvexFn ∧ ContinuousOn D.nonlinearityConvexFn S := by
  have hμ₁ : Integrable id μ := hμ₂.integrable (by norm_num)
  have ha : 0 < Var[id; μ] := variance_pos_of_ne_dirac hnμ hμ₂
  have hb : 0 < Var[id; ν] := variance_pos_of_ne_dirac hnν hν₂
  have hθ_conv : ConvexOn ℝ S D.averagedTheta := D.convexOn_averagedTheta hC hμ₁
  have hθ_cont : ContinuousOn D.averagedTheta S := D.continuousOn_averagedTheta hC.monotoneOnGaps hμ₁
  have hconvS : Convex ℝ S := hθ_conv.1
  let c₁ : ℝ := (Var[id; μ])⁻¹ + (Var[id; ν])⁻¹
  let c₀ : ℝ := -((∫ x, x ∂μ) / Var[id; μ] + (∫ y, y ∂ν) / Var[id; ν])
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hform : D.nonlinearityConvexFn = fun v => c₁ * D.averagedTheta v - (Var[id; ν])⁻¹ * v + c₀ := by
    funext v
    dsimp [nonlinearityConvexFn, c₁, c₀]
    field_simp [ha.ne', hb.ne']
    ring
  rw [hform]
  refine ⟨⟨hconvS, fun x hx y hy p q hp hq hpq => ?_⟩,
    ((continuousOn_const.mul hθ_cont).sub (continuousOn_const.mul continuousOn_id)).add
      continuousOn_const⟩
  simp only [smul_eq_mul]
  have hθ_ineq := hθ_conv.2 hx hy hp hq hpq
  simp only [smul_eq_mul] at hθ_ineq
  have hm_ineq : c₁ * D.averagedTheta (p * x + q * y) ≤
      c₁ * (p * D.averagedTheta x + q * D.averagedTheta y) :=
    mul_le_mul_of_nonneg_left hθ_ineq hc₁
  have hlin_eq : -((Var[id; ν])⁻¹ * (p * x + q * y)) + c₀ =
      p * (-((Var[id; ν])⁻¹ * x) + c₀) + q * (-((Var[id; ν])⁻¹ * y) + c₀) := by
    linear_combination -c₀ * hpq
  linarith

/-- Weighted integrability and the three moment identities (`eq:1+V2bd`, `eq:Eh=EVh=0`,
`eq:cumulant-convex-moment`) for `h = D.nonlinearityConvexFn` under `ρ = gapLaw μ ν`. -/
private theorem nonlinearityConvexFn_moments
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hμ₃ : MemLp id 3 μ) (hν₃ : MemLp id 3 ν)
    (hM : D.MonotoneOnGaps) :
    let ρ := gapLaw μ ν
    let h := D.nonlinearityConvexFn
    Integrable (fun v => (1 + v ^ 2) * |h v|) ρ ∧
      (∫ v, h v ∂ρ = 0) ∧
      (∫ v, v * h v ∂ρ = 0) ∧
      (∫ v, v ^ 2 * h v ∂ρ = nonlinearityCoeff μ ν) := by
  intro ρ h
  obtain ⟨hμ₂, hμ₁, hμ_pow⟩ := integrable_centered_pow_of_memLp_three hμ₃
  obtain ⟨hν₂, hν₁, hν_pow⟩ := integrable_centered_pow_of_memLp_three hν₃
  have ha : 0 < Var[id; μ] := variance_pos_of_ne_dirac hnμ hμ₂
  have hb : 0 < Var[id; ν] := variance_pos_of_ne_dirac hnν hν₂
  let mx : ℝ := ∫ x, x ∂μ
  let my : ℝ := ∫ y, y ∂ν
  let a : ℝ := Var[id; μ]
  let b : ℝ := Var[id; ν]
  let d : ℝ := mx - my
  let P : Measure (ℝ × ℝ) := μ.prod ν
  let Q : Measure (ℝ × ℝ) := Measure.prod 𝒰 ρ
  have hmp : MeasurePreserving D.pair Q P := ⟨D.measurable_pair, D.map_pair⟩
  let g : ℝ × ℝ → ℝ := fun p => (p.1 - mx) / a + (p.2 - my) / b
  let Z : ℝ × ℝ → ℝ := fun q => g (D.pair q)
  have hg_meas : Measurable g :=
    ((measurable_fst.sub_const mx).div_const a).add ((measurable_snd.sub_const my).div_const b)
  have hh_eq_int : ∀ v ∈ S, h v = ∫ u, Z (u, v) ∂𝒰 := by
    intro v hv
    have hintθ : Integrable (fun u => D.theta u v) 𝒰 := D.integrable_theta_level hM hμ₁ hv
    have h1 : Integrable (fun u => (D.theta u v - mx) / a) 𝒰 :=
      (hintθ.sub (integrable_const mx)).div_const a
    have hsub_v : Integrable (fun u => D.theta u v - v) 𝒰 :=
      hintθ.sub (integrable_const v)
    have h2 : Integrable (fun u => ((D.theta u v - v) - my) / b) 𝒰 :=
      (hsub_v.sub (integrable_const my)).div_const b
    have hZ_eq : (fun u => Z (u, v)) =
        fun u => (D.theta u v - mx) / a + ((D.theta u v - v) - my) / b := rfl
    rw [hZ_eq, integral_add h1 h2, integral_div, integral_div,
      integral_sub hintθ (integrable_const mx),
      integral_sub hsub_v (integrable_const my),
      integral_sub hintθ (integrable_const v)]
    simp [h, nonlinearityConvexFn, averagedTheta, mx, my, a, b]
  have hmono_abs (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) :
      Integrable (fun p : ℝ × ℝ => |p.1 - mx| ^ i * |p.2 - my| ^ j) P :=
    Integrable.mul_prod (hμ_pow i hi).2 (hν_pow j hj).2
  have hmono (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) :
      Integrable (fun p : ℝ × ℝ => (p.1 - mx) ^ i * (p.2 - my) ^ j) P ∧
        (∫ p, (p.1 - mx) ^ i * (p.2 - my) ^ j ∂P =
          (∫ x, (x - mx) ^ i ∂μ) * (∫ y, (y - my) ^ j ∂ν)) :=
    ⟨Integrable.mul_prod (hμ_pow i hi).1 (hν_pow j hj).1,
      integral_prod_mul (f := fun x => (x - mx) ^ i) (g := fun y => (y - my) ^ j)⟩
  have hμ_m0 : ∫ _x : ℝ, ((1 : ℝ)) ∂μ = 1 := by simp
  have hν_m0 : ∫ _y : ℝ, ((1 : ℝ)) ∂ν = 1 := by simp
  have hμ_m1 : ∫ x, (x - mx) ^ 1 ∂μ = 0 := by
    simp only [pow_one]
    change ∫ x, (id x - mx) ∂μ = 0
    rw [integral_sub hμ₁ (integrable_const mx)]; simp [mx]
  have hν_m1 : ∫ y, (y - my) ^ 1 ∂ν = 0 := by
    simp only [pow_one]
    change ∫ y, (id y - my) ∂ν = 0
    rw [integral_sub hν₁ (integrable_const my)]; simp [my]
  have hμ_m2 : ∫ x, (x - mx) ^ 2 ∂μ = a := by
    simpa [a, mx] using (variance_eq_integral (X := id) (μ := μ) aemeasurable_id).symm
  have hν_m2 : ∫ y, (y - my) ^ 2 ∂ν = b := by
    simpa [b, my] using (variance_eq_integral (X := id) (μ := ν) aemeasurable_id).symm
  have hP_wint : Integrable (fun p : ℝ × ℝ => (1 + (p.1 - p.2) ^ 2) * |g p|) P := by
    let C : ℝ := 1 + 3 * d ^ 2
    let dom : ℝ × ℝ → ℝ := fun p =>
      (C / a) * (|p.1 - mx| ^ 1 * |p.2 - my| ^ 0) +
      (C / b) * (|p.1 - mx| ^ 0 * |p.2 - my| ^ 1) +
      (3 / a) * (|p.1 - mx| ^ 3 * |p.2 - my| ^ 0) +
      (3 / b) * (|p.1 - mx| ^ 2 * |p.2 - my| ^ 1) +
      (3 / a) * (|p.1 - mx| ^ 1 * |p.2 - my| ^ 2) +
      (3 / b) * (|p.1 - mx| ^ 0 * |p.2 - my| ^ 3)
    have hdom_int : Integrable dom P :=
      ((((((hmono_abs 1 0 (by omega) (by omega)).const_mul (C / a)).add
        ((hmono_abs 0 1 (by omega) (by omega)).const_mul (C / b))).add
        ((hmono_abs 3 0 (by omega) (by omega)).const_mul (3 / a))).add
        ((hmono_abs 2 1 (by omega) (by omega)).const_mul (3 / b))).add
        ((hmono_abs 1 2 (by omega) (by omega)).const_mul (3 / a))).add
        ((hmono_abs 0 3 (by omega) (by omega)).const_mul (3 / b))
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => (1 + (p.1 - p.2) ^ 2) * |g p|) P :=
      ((measurable_const.add ((measurable_fst.sub measurable_snd).pow_const 2)).mul
        (continuous_abs.measurable.comp hg_meas)).aestronglyMeasurable
    refine hdom_int.mono' hm (ae_of_all _ fun p => ?_)
    let u := p.1 - mx
    let v := p.2 - my
    have hp_diff : p.1 - p.2 = u - v + d := by dsimp [u, v, d]; ring
    have hsq_le : 1 + (p.1 - p.2) ^ 2 ≤ C + 3 * u ^ 2 + 3 * v ^ 2 := by
      rw [hp_diff]
      dsimp [C]
      nlinarith [sq_nonneg (u + v), sq_nonneg (u - d), sq_nonneg (v + d)]
    have hg_le : |g p| ≤ |u| / a + |v| / b := by
      dsimp [g, u, v]
      calc
        |u / a + v / b| ≤ |u / a| + |v / b| := abs_add_le _ _
        _ = |u| / a + |v| / b := by
          rw [abs_div, abs_div, abs_of_pos ha, abs_of_pos hb]
    have hnn : 0 ≤ (1 + (p.1 - p.2) ^ 2) * |g p| :=
      mul_nonneg (by positivity) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hmul : (1 + (p.1 - p.2) ^ 2) * |g p| ≤
        (C + 3 * u ^ 2 + 3 * v ^ 2) * (|u| / a + |v| / b) :=
      mul_le_mul hsq_le hg_le (abs_nonneg _) (by dsimp [C]; positivity)
    have hdom_eq : (C + 3 * u ^ 2 + 3 * v ^ 2) * (|u| / a + |v| / b) = dom p := by
      dsimp [dom, u, v]
      have hu2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      have hv2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
      rw [hu2, hv2]
      ring
    linarith
  have hpair_gap : ∀ q : ℝ × ℝ, (D.pair q).1 - (D.pair q).2 = q.2 := fun ⟨u, v⟩ => by
    dsimp [ConditionalUpdate.pair, localPair]; ring
  have hQ_wint : Integrable (fun q : ℝ × ℝ => (1 + q.2 ^ 2) * |Z q|) Q := by
    have heq : (fun q : ℝ × ℝ => (1 + q.2 ^ 2) * |Z q|) =
        (fun p : ℝ × ℝ => (1 + (p.1 - p.2) ^ 2) * |g p|) ∘ D.pair := by
      funext q; simp [Z, hpair_gap q]
    rw [heq]
    exact hmp.integrable_comp_of_integrable hP_wint
  have hwint_ρ : Integrable (fun v => (1 + v ^ 2) * |h v|) ρ := by
    have hslice : Integrable (fun v => ∫ u, (1 + v ^ 2) * |Z (u, v)| ∂𝒰) ρ :=
      hQ_wint.integral_prod_right
    have hm : AEStronglyMeasurable (fun v => (1 + v ^ 2) * |h v|) ρ :=
      ((measurable_const.add (measurable_id.pow_const 2)).mul
        (continuous_abs.measurable.comp D.measurable_nonlinearityConvexFn)).aestronglyMeasurable
    have haeS : ∀ᵐ v ∂ρ, v ∈ S := gapSet_mem_ae_gapLaw μ ν
    refine hslice.mono' hm (haeS.mono fun v hv => ?_)
    have hnn : 0 ≤ (1 + v ^ 2) * |h v| := mul_nonneg (by positivity) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, hh_eq_int v hv]
    have habs_int : |∫ u, Z (u, v) ∂𝒰| ≤ ∫ u, |Z (u, v)| ∂𝒰 := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u => Z (u, v))
    calc
      (1 + v ^ 2) * |∫ u, Z (u, v) ∂𝒰|
        ≤ (1 + v ^ 2) * (∫ u, |Z (u, v)| ∂𝒰) :=
          mul_le_mul_of_nonneg_left habs_int (by positivity)
      _ = ∫ u, (1 + v ^ 2) * |Z (u, v)| ∂𝒰 := (integral_const_mul _ _).symm
  -- Helper reducing `∫ v^k * h(v) ∂ρ` to `∫ (x - y)^k * g(x, y) ∂P` for `k ≤ 2`.
  have hmoment_eq (k : ℕ) (hk : k ≤ 2) :
      Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ k * g p) P ∧
        (∫ v, v ^ k * h v ∂ρ = ∫ p, (p.1 - p.2) ^ k * g p ∂P) := by
    have hbound : ∀ p : ℝ × ℝ, |(p.1 - p.2) ^ k * g p| ≤ (1 + (p.1 - p.2) ^ 2) * |g p| := by
      intro p
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      interval_cases k
      · simp [sq_nonneg]
      · simp only [pow_one]
        have : 0 ≤ (|p.1 - p.2| - 1 / 2) ^ 2 := sq_nonneg _
        have hsq : |p.1 - p.2| ^ 2 = (p.1 - p.2) ^ 2 := sq_abs _
        linarith
      · rw [abs_of_nonneg (sq_nonneg _)]
        linarith
    have hP_int : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ k * g p) P := by
      refine hP_wint.mono'
        ((((measurable_fst.sub measurable_snd).pow_const k).mul hg_meas).aestronglyMeasurable)
        (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hbound p)
    have hQ_int : Integrable (fun q : ℝ × ℝ => q.2 ^ k * Z q) Q := by
      have heq : (fun q : ℝ × ℝ => q.2 ^ k * Z q) =
          (fun p : ℝ × ℝ => (p.1 - p.2) ^ k * g p) ∘ D.pair := by
        funext q; simp [Z, hpair_gap q]
      rw [heq]
      exact hmp.integrable_comp_of_integrable hP_int
    refine ⟨hP_int, ?_⟩
    have hae_slice : (fun v => v ^ k * h v) =ᵐ[ρ] (fun v => ∫ u, v ^ k * Z (u, v) ∂𝒰) := by
      filter_upwards [gapSet_mem_ae_gapLaw μ ν] with v hv
      rw [hh_eq_int v hv, ← integral_const_mul]
    rw [integral_congr_ae hae_slice, ← integral_prod_symm _ hQ_int]
    have heq : (fun q : ℝ × ℝ => q.2 ^ k * Z q) =
        (fun p : ℝ × ℝ => (p.1 - p.2) ^ k * g p) ∘ D.pair := by
      funext q; simp [Z, hpair_gap q]
    rw [heq]
    exact hmp.hasLaw.integral_comp
      (((measurable_fst.sub measurable_snd).pow_const k).mul hg_meas).aestronglyMeasurable
  -- Evaluate `k = 0`.
  have hk0 : ∫ v, h v ∂ρ = 0 := by
    have h0 := (hmoment_eq 0 (by omega)).2
    simp only [pow_zero, one_mul] at h0
    rw [h0]
    have heq : g = fun p : ℝ × ℝ =>
        a⁻¹ * ((p.1 - mx) ^ 1 * (p.2 - my) ^ 0) + b⁻¹ * ((p.1 - mx) ^ 0 * (p.2 - my) ^ 1) := by
      funext p; dsimp [g]; ring
    rw [heq, integral_add ((hmono 1 0 (by omega) (by omega)).1.const_mul a⁻¹)
      ((hmono 0 1 (by omega) (by omega)).1.const_mul b⁻¹),
      integral_const_mul, integral_const_mul,
      (hmono 1 0 (by omega) (by omega)).2, (hmono 0 1 (by omega) (by omega)).2,
      hμ_m1, hν_m1]
    simp
  -- Evaluate `k = 1`.
  have hk1 : ∫ v, v * h v ∂ρ = 0 := by
    have h1 := (hmoment_eq 1 (by omega)).2
    simp only [pow_one] at h1
    rw [h1]
    let t10 : ℝ × ℝ → ℝ := fun p => (d / a) * ((p.1 - mx) ^ 1 * (p.2 - my) ^ 0)
    let t01 : ℝ × ℝ → ℝ := fun p => (d / b) * ((p.1 - mx) ^ 0 * (p.2 - my) ^ 1)
    let t20 : ℝ × ℝ → ℝ := fun p => a⁻¹ * ((p.1 - mx) ^ 2 * (p.2 - my) ^ 0)
    let t02 : ℝ × ℝ → ℝ := fun p => (-b⁻¹) * ((p.1 - mx) ^ 0 * (p.2 - my) ^ 2)
    let t11 : ℝ × ℝ → ℝ := fun p => (b⁻¹ - a⁻¹) * ((p.1 - mx) ^ 1 * (p.2 - my) ^ 1)
    have hi10 : Integrable t10 P := (hmono 1 0 (by omega) (by omega)).1.const_mul (d / a)
    have hi01 : Integrable t01 P := (hmono 0 1 (by omega) (by omega)).1.const_mul (d / b)
    have hi20 : Integrable t20 P := (hmono 2 0 (by omega) (by omega)).1.const_mul a⁻¹
    have hi02 : Integrable t02 P := (hmono 0 2 (by omega) (by omega)).1.const_mul (-b⁻¹)
    have hi11 : Integrable t11 P := (hmono 1 1 (by omega) (by omega)).1.const_mul (b⁻¹ - a⁻¹)
    have hi_a : Integrable (fun p => t10 p + t01 p) P := hi10.add hi01
    have hi_b : Integrable (fun p => (t10 p + t01 p) + t20 p) P := hi_a.add hi20
    have hi_c : Integrable (fun p => ((t10 p + t01 p) + t20 p) + t02 p) P := hi_b.add hi02
    have heq : (fun p : ℝ × ℝ => (p.1 - p.2) * g p) =
        fun p => (((t10 p + t01 p) + t20 p) + t02 p) + t11 p := by
      funext p; dsimp [g, t10, t01, t20, t02, t11, d]; ring
    rw [heq,
      integral_add hi_c hi11,
      integral_add hi_b hi02,
      integral_add hi_a hi20,
      integral_add hi10 hi01]
    dsimp only [t10, t01, t20, t02, t11]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul,
      (hmono 1 0 (by omega) (by omega)).2, (hmono 0 1 (by omega) (by omega)).2,
      (hmono 2 0 (by omega) (by omega)).2, (hmono 0 2 (by omega) (by omega)).2,
      (hmono 1 1 (by omega) (by omega)).2,
      hμ_m1, hν_m1, hμ_m2, hν_m2]
    simp only [pow_zero, hμ_m0, hν_m0]
    have ha_ne : a ≠ 0 := ha.ne'
    have hb_ne : b ≠ 0 := hb.ne'
    field_simp [ha_ne, hb_ne]
    ring
  -- Evaluate `k = 2`: center `v` by `d = mx - my` using `hk0` and `hk1`, then expand `(X₀ - Y₀)^2 g`.
  have hk2 : ∫ v, v ^ 2 * h v ∂ρ = nonlinearityCoeff μ ν := by
    have hvh_int : Integrable (fun v => v * h v) ρ :=
      hwint_ρ.mono'
        ((measurable_id.mul D.measurable_nonlinearityConvexFn).aestronglyMeasurable)
        (ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul]
          have : |v| ≤ 1 + v ^ 2 := by
            have := sq_nonneg (|v| - 1 / 2)
            have hsq : |v| ^ 2 = v ^ 2 := sq_abs v
            linarith
          exact mul_le_mul_of_nonneg_right this (abs_nonneg _))
    have hh_int : Integrable h ρ :=
      hwint_ρ.mono' D.measurable_nonlinearityConvexFn.aestronglyMeasurable
        (ae_of_all _ fun v => by
          rw [Real.norm_eq_abs]
          have : 1 ≤ 1 + v ^ 2 := le_add_of_nonneg_right (sq_nonneg v)
          nlinarith [abs_nonneg (h v)])
    have hv2h_int : Integrable (fun v => v ^ 2 * h v) ρ :=
      hwint_ρ.mono' (((measurable_id.pow_const 2).mul
        D.measurable_nonlinearityConvexFn).aestronglyMeasurable)
        (ae_of_all _ fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg v)]
          have : v ^ 2 ≤ 1 + v ^ 2 := le_add_of_nonneg_left zero_le_one
          exact mul_le_mul_of_nonneg_right this (abs_nonneg _))
    have hdiff_ρ : Integrable (fun v => v ^ 2 * h v - (2 * d) * (v * h v)) ρ :=
      hv2h_int.sub (hvh_int.const_mul (2 * d))
    have hcenter_ρ : ∫ v, (v - d) ^ 2 * h v ∂ρ = ∫ v, v ^ 2 * h v ∂ρ := by
      have heq : ∀ v, (v - d) ^ 2 * h v =
          (v ^ 2 * h v - (2 * d) * (v * h v)) + d ^ 2 * h v := fun v => by ring
      simp_rw [heq]
      rw [integral_add hdiff_ρ (hh_int.const_mul (d ^ 2)),
        integral_sub hv2h_int (hvh_int.const_mul (2 * d)),
        integral_const_mul, integral_const_mul, hk1, hk0]
      ring
    -- Also transfer `∫ (v - d)^2 h(v) ∂ρ` to `P = μ.prod ν`.
    have hcenter_P : ∫ v, (v - d) ^ 2 * h v ∂ρ = ∫ p, (p.1 - p.2 - d) ^ 2 * g p ∂P := by
      have heq_ρ : ∀ v, (v - d) ^ 2 * h v =
          (v ^ 2 * h v - (2 * d) * (v * h v)) + d ^ 2 * h v := fun v => by ring
      have heq_P : ∀ p : ℝ × ℝ, (p.1 - p.2 - d) ^ 2 * g p =
          ((p.1 - p.2) ^ 2 * g p - (2 * d) * ((p.1 - p.2) * g p)) +
            d ^ 2 * ((p.1 - p.2) ^ 0 * g p) := fun p => by ring
      have hP0 := hmoment_eq 0 (by omega)
      have hP1 := hmoment_eq 1 (by omega)
      have hP2 := hmoment_eq 2 (by omega)
      simp only [pow_one] at hP1
      have hdiff_P : Integrable (fun p : ℝ × ℝ =>
          (p.1 - p.2) ^ 2 * g p - (2 * d) * ((p.1 - p.2) * g p)) P :=
        hP2.1.sub (hP1.1.const_mul (2 * d))
      simp_rw [heq_P, heq_ρ]
      rw [integral_add hdiff_P (hP0.1.const_mul (d ^ 2)),
        integral_sub hP2.1 (hP1.1.const_mul (2 * d)),
        integral_const_mul, integral_const_mul,
        ← hP2.2, ← hP1.2, ← hP0.2,
        integral_add hdiff_ρ (hh_int.const_mul (d ^ 2)),
        integral_sub hv2h_int (hvh_int.const_mul (2 * d)),
        integral_const_mul, integral_const_mul]
      simp only [pow_zero, one_mul]
    rw [← hcenter_ρ, hcenter_P]
    let s30 : ℝ × ℝ → ℝ := fun p => a⁻¹ * ((p.1 - mx) ^ 3 * (p.2 - my) ^ 0)
    let s21 : ℝ × ℝ → ℝ := fun p => (b⁻¹ - 2 * a⁻¹) * ((p.1 - mx) ^ 2 * (p.2 - my) ^ 1)
    let s12 : ℝ × ℝ → ℝ := fun p => (a⁻¹ - 2 * b⁻¹) * ((p.1 - mx) ^ 1 * (p.2 - my) ^ 2)
    let s03 : ℝ × ℝ → ℝ := fun p => b⁻¹ * ((p.1 - mx) ^ 0 * (p.2 - my) ^ 3)
    have hs30 : Integrable s30 P := (hmono 3 0 (by omega) (by omega)).1.const_mul a⁻¹
    have hs21 : Integrable s21 P := (hmono 2 1 (by omega) (by omega)).1.const_mul (b⁻¹ - 2 * a⁻¹)
    have hs12 : Integrable s12 P := (hmono 1 2 (by omega) (by omega)).1.const_mul (a⁻¹ - 2 * b⁻¹)
    have hs03 : Integrable s03 P := (hmono 0 3 (by omega) (by omega)).1.const_mul b⁻¹
    have hs_a : Integrable (fun p => s30 p + s21 p) P := hs30.add hs21
    have hs_b : Integrable (fun p => (s30 p + s21 p) + s12 p) P := hs_a.add hs12
    have heq : (fun p : ℝ × ℝ => (p.1 - p.2 - d) ^ 2 * g p) =
        fun p => ((s30 p + s21 p) + s12 p) + s03 p := by
      funext p; dsimp [g, s30, s21, s12, s03, d]; ring
    rw [heq,
      integral_add hs_b hs03,
      integral_add hs_a hs12,
      integral_add hs30 hs21]
    dsimp only [s30, s21, s12, s03]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      (hmono 3 0 (by omega) (by omega)).2, (hmono 2 1 (by omega) (by omega)).2,
      (hmono 1 2 (by omega) (by omega)).2, (hmono 0 3 (by omega) (by omega)).2,
      hμ_m1, hν_m1, hμ_m2, hν_m2]
    simp only [pow_zero, hμ_m0, hν_m0, nonlinearityCoeff, thirdCumulant, mx, my, a, b]
    ring
  exact ⟨hwint_ρ, hk0, hk1, hk2⟩

/-- First part of Proposition `prop:cumulant-dichotomy` (i): under microscopic convexity `(C)`,
nondegeneracy, and finite third absolute moments, `0 ≤ C_3(μ, ν)`. -/
theorem nonlinearityCoeff_nonneg
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hμ₃ : MemLp id 3 μ) (hν₃ : MemLp id 3 ν)
    (hC : D.ConvexOnGaps) :
    0 ≤ nonlinearityCoeff μ ν := by
  have hμ₂ : MemLp id 2 μ := hμ₃.mono_exponent (by norm_num)
  have hν₂ : MemLp id 2 ν := hν₃.mono_exponent (by norm_num)
  obtain ⟨hh_conv, _⟩ := D.convexOn_and_continuousOn_nonlinearityConvexFn hnμ hnν hμ₂ hν₂ hC
  obtain ⟨hwint, h0, h1, h2⟩ := D.nonlinearityConvexFn_moments hnμ hnν hμ₃ hν₃ hC.monotoneOnGaps
  rw [← h2]
  exact (convex_moment_orthogonality_id hh_conv.1 hh_conv (gapSet_mem_ae_gapLaw μ ν) hwint h0 h1).1

/-- Equivalence `(a) ↔ (b)` in Proposition `prop:cumulant-dichotomy` (i): under `(C)`,
nondegeneracy, and finite third absolute moments, `C_3(μ, ν) = 0` holds if and only if every
conditional-quantile slice `D.theta u` (`u ∈ (0, 1)`) is affine on `S`. -/
theorem nonlinearityCoeff_eq_zero_iff_affineOnGaps
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hμ₃ : MemLp id 3 μ) (hν₃ : MemLp id 3 ν)
    (hC : D.ConvexOnGaps) :
    nonlinearityCoeff μ ν = 0 ↔
      ∀ u ∈ Ioo (0 : ℝ) 1, ∃ α β : ℝ, ∀ v ∈ S, D.theta u v = α + β * v := by
  have hM : D.MonotoneOnGaps := hC.monotoneOnGaps
  have hμ₂ : MemLp id 2 μ := hμ₃.mono_exponent (by norm_num)
  have hν₂ : MemLp id 2 ν := hν₃.mono_exponent (by norm_num)
  have hμ₁ : Integrable id μ := hμ₃.integrable (by norm_num)
  have ha : 0 < Var[id; μ] := variance_pos_of_ne_dirac hnμ hμ₂
  have hb : 0 < Var[id; ν] := variance_pos_of_ne_dirac hnν hν₂
  have hnt : Set.Nontrivial S := nontrivial_gapSet_of_ne_dirac hnμ hnν hμ₂ hν₂
  obtain ⟨hh_conv, hh_cont⟩ := D.convexOn_and_continuousOn_nonlinearityConvexFn hnμ hnν hμ₂ hν₂ hC
  obtain ⟨hwint, h0, h1, h2⟩ := D.nonlinearityConvexFn_moments hnμ hnν hμ₃ hν₃ hM
  have horth := (convex_moment_orthogonality_id hh_conv.1 hh_conv (gapSet_mem_ae_gapLaw μ ν)
    hwint h0 h1).2
  constructor
  · -- `(a) ⇒ (b)`: `C_3(μ, ν) = 0` forces `h = 0` on `S = supp ρ`, hence `Θ` affine, hence every `θ_u` affine.
    intro hC3
    have hae_h0 : ∀ᵐ v ∂gapLaw μ ν, D.nonlinearityConvexFn v = 0 := horth.mp (h2.trans hC3)
    have hS_supp : S = (gapLaw μ ν).support := hM.gapSet_eq_support
    have hh_zero_on_S : ∀ v ∈ S, D.nonlinearityConvexFn v = 0 := by
      intro v hv
      by_contra hne
      have hpos_dist : 0 < |D.nonlinearityConvexFn v| := abs_pos.mpr hne
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hh_cont v hv _ (half_pos hpos_dist)
      have hv_supp : v ∈ (gapLaw μ ν).support := hS_supp ▸ hv
      rw [Measure.mem_support_iff_forall] at hv_supp
      have hball_meas : 0 < (gapLaw μ ν) (Metric.ball v δ) :=
        hv_supp _ (Metric.ball_mem_nhds v hδ)
      have hae_not : ∀ᵐ w ∂gapLaw μ ν, w ∉ Metric.ball v δ := by
        filter_upwards [gapSet_mem_ae_gapLaw μ ν, hae_h0] with w hwS hw0 hw_ball
        have hlt := hball w hwS hw_ball
        rw [Real.dist_eq, hw0, zero_sub, abs_neg] at hlt
        linarith
      have hnull : (gapLaw μ ν) (Metric.ball v δ) = 0 := by
        rw [ae_iff] at hae_not
        exact measure_mono_null (fun w hw => not_not.mpr hw) hae_not
      exact hball_meas.ne' hnull
    -- Deduce midpoint affinity of `Θ` on `S`.
    have hΘ_mid : ∀ v ∈ S, ∀ w ∈ S,
        D.averagedTheta ((v + w) / 2) = (D.averagedTheta v + D.averagedTheta w) / 2 := by
      intro v hv w hw
      have hvw : (v + w) / 2 ∈ S := by
        have := hh_conv.1 hv hw (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)
        convert this using 1; ring
      have hv0 := hh_zero_on_S v hv
      have hw0 := hh_zero_on_S w hw
      have hvw0 := hh_zero_on_S ((v + w) / 2) hvw
      unfold nonlinearityConvexFn at hv0 hw0 hvw0
      have hc_pos : 0 < (Var[id; μ])⁻¹ + (Var[id; ν])⁻¹ := by positivity
      have hlin : ((Var[id; μ])⁻¹ + (Var[id; ν])⁻¹) *
          (D.averagedTheta ((v + w) / 2) - (D.averagedTheta v + D.averagedTheta w) / 2) = 0 := by
        field_simp [ha.ne', hb.ne'] at hv0 hw0 hvw0 ⊢
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hc_pos.ne')
    -- Fix `u₀ ∈ (0, 1)` and prove midpoint affinity of `D.theta u₀` on `S`, using left continuity in `u`.
    intro u₀ hu₀
    have hθ_mid : ∀ v ∈ S, ∀ w ∈ S,
        D.theta u₀ ((v + w) / 2) = (D.theta u₀ v + D.theta u₀ w) / 2 := by
      intro v hv w hw
      have hvw : (v + w) / 2 ∈ S := by
        have := hh_conv.1 hv hw (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)
        convert this using 1; ring
      let Δ : ℝ → ℝ := fun u => (D.theta u v + D.theta u w) / 2 - D.theta u ((v + w) / 2)
      have hΔ_int : Integrable Δ 𝒰 :=
        (((D.integrable_theta_level hM hμ₁ hv).add
          (D.integrable_theta_level hM hμ₁ hw)).div_const 2).sub
          (D.integrable_theta_level hM hμ₁ hvw)
      have hΔ_nn : ∀ᵐ u ∂𝒰, 0 ≤ Δ u := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hconv_u := (hC u hu).1.2 hv hw (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hconv_u
        have harg : (1 / 2 : ℝ) * v + (1 / 2 : ℝ) * w = (v + w) / 2 := by ring
        rw [harg] at hconv_u
        dsimp [Δ]
        linarith
      have hΔ_int0 : ∫ u, Δ u ∂𝒰 = 0 := by
        have hsum_int : Integrable (fun u => D.theta u v + D.theta u w) 𝒰 :=
          (D.integrable_theta_level hM hμ₁ hv).add (D.integrable_theta_level hM hμ₁ hw)
        have hhalf_int : Integrable (fun u => (D.theta u v + D.theta u w) / 2) 𝒰 :=
          hsum_int.div_const 2
        dsimp only [Δ]
        rw [integral_sub hhalf_int (D.integrable_theta_level hM hμ₁ hvw),
          integral_div, integral_add (D.integrable_theta_level hM hμ₁ hv)
          (D.integrable_theta_level hM hμ₁ hw)]
        change (D.averagedTheta v + D.averagedTheta w) / 2 - D.averagedTheta ((v + w) / 2) = 0
        linarith [hΘ_mid v hv w hw]
      have hae_Δ0 : ∀ᵐ u ∂𝒰, Δ u = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hΔ_nn hΔ_int).mp hΔ_int0
      -- Upgrade from `𝒰`-a.e. to every `u₀ ∈ (0, 1)` by left continuity of lower quantiles.
      have hleft_cont : ContinuousWithinAt Δ (Iio u₀) u₀ :=
        (((continuousWithinAt_lowerQuantile_left (D.kernel v) hu₀).add
          (continuousWithinAt_lowerQuantile_left (D.kernel w) hu₀)).div_const 2).sub
          (continuousWithinAt_lowerQuantile_left (D.kernel ((v + w) / 2)) hu₀)
      suffices Δ u₀ = 0 by dsimp [Δ] at this; linarith
      by_contra hΔ_ne
      have hpos : 0 < |Δ u₀| := abs_pos.mpr hΔ_ne
      have hev : ∀ᶠ u in 𝓝[<] u₀, dist (Δ u) (Δ u₀) < |Δ u₀| / 2 :=
        hleft_cont (Metric.ball_mem_nhds _ (half_pos hpos))
      obtain ⟨r, hru₀, hr_ball⟩ := (nhdsLT_basis u₀).eventually_iff.mp hev
      let l : ℝ := max 0 r
      have hlu₀ : l < u₀ := max_lt hu₀.1 hru₀
      have hsub_Ioo : Ioo l u₀ ⊆ Ioo 0 1 := fun u hu =>
        ⟨(le_max_left 0 r).trans_lt hu.1, hu.2.trans hu₀.2⟩
      have hvol_pos : 0 < 𝒰 (Ioo l u₀) := by
        rw [Measure.restrict_apply' measurableSet_Ioo, inter_eq_left.mpr hsub_Ioo, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu₀)
      have hae_not : ∀ᵐ u ∂𝒰, u ∉ Ioo l u₀ := by
        filter_upwards [hae_Δ0] with u hu0 hu_mem
        have hlt := hr_ball ⟨(le_max_right 0 r).trans_lt hu_mem.1, hu_mem.2⟩
        rw [Real.dist_eq, hu0, zero_sub, abs_neg] at hlt
        linarith
      have hvol_zero : 𝒰 (Ioo l u₀) = 0 := by
        rw [ae_iff] at hae_not
        exact measure_mono_null (fun u hu => not_not.mpr hu) hae_not
      exact hvol_pos.ne' hvol_zero
    exact exists_affine_of_midpoint_eq hh_conv.1 hnt (hC u₀ hu₀).2 hθ_mid
  · -- `(b) ⇒ (a)`: if every `D.theta u` is affine on `S`, then `Θ` and `h` are affine on `S`, forcing `h = 0` a.e.
    intro haff
    obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := hnt
    have hex : ∃ v₀ ∈ S, ∃ v₁ ∈ S, v₀ < v₁ := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨x₀, hx₀, x₁, hx₁, hlt⟩
      · exact ⟨x₁, hx₁, x₀, hx₀, hgt⟩
    obtain ⟨v₀, hv₀, v₁, hv₁, hv₀₁⟩ := hex
    have hdiff_ne : v₁ - v₀ ≠ 0 := (sub_pos.mpr hv₀₁).ne'
    have hθ_sec : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ S,
        D.theta u v = D.theta u v₀ + ((D.theta u v₁ - D.theta u v₀) / (v₁ - v₀)) * (v - v₀) := by
      intro u hu v hv
      obtain ⟨α, β, hαβ⟩ := haff u hu
      rw [hαβ v hv, hαβ v₀ hv₀, hαβ v₁ hv₁]
      field_simp [hdiff_ne]
      ring
    -- Integrate over `u ~ 𝒰` to see `Θ` is affine on `S`.
    let βΘ : ℝ := (D.averagedTheta v₁ - D.averagedTheta v₀) / (v₁ - v₀)
    have hΘ_aff : ∀ v ∈ S, D.averagedTheta v = D.averagedTheta v₀ + βΘ * (v - v₀) := by
      intro v hv
      unfold averagedTheta
      have hae_eq : (fun u => D.theta u v) =ᵐ[𝒰]
          fun u => D.theta u v₀ + ((D.theta u v₁ - D.theta u v₀) / (v₁ - v₀)) * (v - v₀) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact hθ_sec u hu v hv
      rw [integral_congr_ae hae_eq]
      have hi₀ := D.integrable_theta_level hM hμ₁ hv₀
      have hi₁ := D.integrable_theta_level hM hμ₁ hv₁
      have hdiff_i : Integrable (fun u => D.theta u v₁ - D.theta u v₀) 𝒰 := hi₁.sub hi₀
      have hquot_i : Integrable (fun u => (D.theta u v₁ - D.theta u v₀) / (v₁ - v₀)) 𝒰 :=
        hdiff_i.div_const (v₁ - v₀)
      have hmul_i : Integrable
          (fun u => ((D.theta u v₁ - D.theta u v₀) / (v₁ - v₀)) * (v - v₀)) 𝒰 :=
        hquot_i.mul_const (v - v₀)
      rw [integral_add hi₀ hmul_i, integral_mul_const, integral_div, integral_sub hi₁ hi₀]
      rfl
    -- Therefore `h` is affine on `S`: `h v = c₀ + c₁ * v`.
    let c₁ : ℝ := ((Var[id; μ])⁻¹ + (Var[id; ν])⁻¹) * βΘ - (Var[id; ν])⁻¹
    let c₀ : ℝ := (D.averagedTheta v₀ - βΘ * v₀ - ∫ x, x ∂μ) / Var[id; μ] +
      (D.averagedTheta v₀ - βΘ * v₀ - ∫ y, y ∂ν) / Var[id; ν]
    have hh_aff : ∀ v ∈ S, D.nonlinearityConvexFn v = c₀ + c₁ * v := by
      intro v hv
      unfold nonlinearityConvexFn
      rw [hΘ_aff v hv]
      dsimp [c₀, c₁]
      field_simp [ha.ne', hb.ne']
      ring
    -- Orthogonality `∫ h = 0` and `∫ v h = 0` with `Var(V) > 0` forces `c₁ = c₀ = 0`.
    let ρ := gapLaw μ ν
    let mV : ℝ := ∫ v, v ∂ρ
    have hρ_int : Integrable id ρ := by
      have hx : HasLaw Prod.fst μ (μ.prod ν) := measurePreserving_fst.hasLaw
      have hy : HasLaw Prod.snd ν (μ.prod ν) := measurePreserving_snd.hasLaw
      have hdiff_int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (μ.prod ν) :=
        (hx.integrable (hμ₂.integrable (by norm_num))).sub
          (hy.integrable (hν₂.integrable (by norm_num)))
      dsimp only [ρ]
      rw [gapLaw_eq_map μ ν]
      exact (integrable_map_measure aestronglyMeasurable_id
        (measurable_fst.sub measurable_snd).aemeasurable).mpr hdiff_int
    have hρ_sq : Integrable (fun v : ℝ => v ^ 2) ρ := by
      have hx : HasLaw Prod.fst μ (μ.prod ν) := measurePreserving_fst.hasLaw
      have hy : HasLaw Prod.snd ν (μ.prod ν) := measurePreserving_snd.hasLaw
      have hdiff_sq : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (μ.prod ν) :=
        ((hx.memLp hμ₂).sub (hy.memLp hν₂)).integrable_sq
      dsimp only [ρ]
      rw [gapLaw_eq_map μ ν]
      exact (integrable_map_measure (aestronglyMeasurable_id.pow 2)
        (measurable_fst.sub measurable_snd).aemeasurable).mpr hdiff_sq
    have h0_aff : c₀ + c₁ * mV = 0 := by
      have haeS : ∀ᵐ v ∂ρ, v ∈ S := gapSet_mem_ae_gapLaw μ ν
      have hae : D.nonlinearityConvexFn =ᵐ[ρ] fun v => c₀ + c₁ * v :=
        haeS.mono hh_aff
      have hlin_int : Integrable (fun v : ℝ => c₁ * v) ρ := hρ_int.const_mul c₁
      have := h0
      rw [integral_congr_ae hae, integral_add (integrable_const c₀) hlin_int,
        integral_const_mul] at this
      simpa [mV] using this
    have hc₀_eq : c₀ = -c₁ * mV := by linarith
    have h1_aff : c₁ * Var[id; ρ] = 0 := by
      have hae : (fun v => v * D.nonlinearityConvexFn v) =ᵐ[ρ]
          fun v => c₁ * (v ^ 2 - mV * v) := by
        filter_upwards [gapSet_mem_ae_gapLaw μ ν] with v hv
        rw [hh_aff v hv, hc₀_eq]; ring
      have hmv_int : Integrable (fun v : ℝ => mV * v) ρ := hρ_int.const_mul mV
      have h1' := h1
      rw [integral_congr_ae hae, integral_const_mul,
        integral_sub hρ_sq hmv_int, integral_const_mul] at h1'
      have hvar_ρ : Var[id; ρ] = (∫ v, v ^ 2 ∂ρ) - mV ^ 2 := by
        have h2mv_int : Integrable (fun v : ℝ => (2 * mV) * v) ρ := hρ_int.const_mul (2 * mV)
        have hdiff_v : Integrable (fun v : ℝ => v ^ 2 - (2 * mV) * v) ρ :=
          hρ_sq.sub h2mv_int
        have hsub : ∀ v : ℝ, (v - mV) ^ 2 = (v ^ 2 - (2 * mV) * v) + mV ^ 2 := fun v => by ring
        rw [variance_eq_integral aemeasurable_id]
        change (∫ v, (v - mV) ^ 2 ∂ρ) = _
        simp_rw [hsub]
        rw [integral_add hdiff_v (integrable_const (mV ^ 2)),
          integral_sub hρ_sq h2mv_int, integral_const_mul]
        simp only [integral_const, probReal_univ, one_smul]
        change (∫ v, v ^ 2 ∂ρ) - 2 * mV * mV + mV ^ 2 = (∫ v, v ^ 2 ∂ρ) - mV ^ 2
        ring
      rw [hvar_ρ]
      change c₁ * ((∫ v, v ^ 2 ∂ρ) - mV * mV) = 0 at h1'
      linarith
    have hvar_pos : 0 < Var[id; ρ] := by
      rw [variance_gapLaw μ ν hμ₂ hν₂]; exact add_pos ha hb
    have hc₁0 : c₁ = 0 := (mul_eq_zero.mp h1_aff).resolve_right hvar_pos.ne'
    have hc₀0 : c₀ = 0 := by rw [hc₀_eq, hc₁0]; ring
    have hae_h0 : ∀ᵐ v ∂ρ, D.nonlinearityConvexFn v = 0 := by
      filter_upwards [gapSet_mem_ae_gapLaw μ ν] with v hv
      rw [hh_aff v hv, hc₀0, hc₁0]; ring
    exact h2.symm.trans (horth.mpr hae_h0)

/-- Part (ii) of Proposition `prop:cumulant-dichotomy`: under approximate polymer convexity `APC`,
nondegeneracy, and finite third absolute moments, `0 < C_3(μ, ν)`. -/
theorem nonlinearityCoeff_pos
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hμ₃ : MemLp id 3 μ) (hν₃ : MemLp id 3 ν)
    (hAPC : D.ApproxPolymerConvexOnGaps) :
    0 < nonlinearityCoeff μ ν := by
  rcases hAPC with ⟨r₀, C_APC, hAPC⟩
  have hC : D.ConvexOnGaps := hAPC.convexOnGaps
  have hM : D.MonotoneOnGaps := hAPC.monotoneOnGaps
  have hμ₂ : MemLp id 2 μ := hμ₃.mono_exponent (by norm_num)
  have hν₂ : MemLp id 2 ν := hν₃.mono_exponent (by norm_num)
  have hμ₁ : Integrable id μ := hμ₃.integrable (by norm_num)
  have hν₁ : Integrable id ν := hν₃.integrable (by norm_num)
  have hge : 0 ≤ nonlinearityCoeff μ ν := D.nonlinearityCoeff_nonneg hnμ hnν hμ₃ hν₃ hC
  rcases eq_or_lt_of_le hge with heq0 | hpos
  · exfalso
    have haff := (D.nonlinearityCoeff_eq_zero_iff_affineOnGaps hnμ hnν hμ₃ hν₃ hC).mp heq0.symm
    have hnt : Set.Nontrivial S := nontrivial_gapSet_of_ne_dirac hnμ hnν hμ₂ hν₂
    obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := hnt
    have hex : ∃ v₀ ∈ S, ∃ v₁ ∈ S, v₀ < v₁ := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨x₀, hx₀, x₁, hx₁, hlt⟩
      · exact ⟨x₁, hx₁, x₀, hx₀, hgt⟩
    obtain ⟨v₀, hv₀, v₁, hv₁, hv₀₁⟩ := hex
    have hconvS : Convex ℝ S := (hC (1 / 2) (by constructor <;> norm_num)).1.1
    let vm : ℝ := (v₀ + v₁) / 2
    have hvmS : vm ∈ S := by
      have := hconvS hv₀ hv₁ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      convert this using 1; ring
    have hv₀m : v₀ < vm := by dsimp [vm]; linarith
    have hmv₁ : vm < v₁ := by dsimp [vm]; linarith
    let hstep : ℝ := v₁ - vm
    have hh_pos : 0 < hstep := sub_pos.mpr hmv₁
    let mx : ℝ := ∫ x, x ∂μ
    let my : ℝ := ∫ y, y ∂ν
    let d : ℝ := ∫ z, z ∂gapLaw μ ν
    have hd_eq : d = mx - my := integral_gapLaw μ ν hμ₁ hν₁
    -- Measurable affine coefficients `B(u), A(u)` recovered from `v₀` and `v₁`.
    let B : ℝ → ℝ := fun u => (D.theta u v₁ - D.theta u v₀) / (v₁ - v₀)
    let A : ℝ → ℝ := fun u => D.theta u v₀ + B u * (d - v₀)
    have hB_meas : Measurable B :=
      ((measurable_lowerQuantile (D.kernel v₁)).sub
        (measurable_lowerQuantile (D.kernel v₀))).div_const (v₁ - v₀)
    have hA_meas : Measurable A :=
      (measurable_lowerQuantile (D.kernel v₀)).add (hB_meas.mul_const (d - v₀))
    have hdiff_ne : v₁ - v₀ ≠ 0 := (sub_pos.mpr hv₀₁).ne'
    have hθ_aff : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ S, D.theta u v = A u + B u * (v - d) := by
      intro u hu v hv
      obtain ⟨α, β, hαβ⟩ := haff u hu
      dsimp [A, B]
      rw [hαβ v hv, hαβ v₀ hv₀, hαβ v₁ hv₁]
      field_simp [hdiff_ne]
      ring
    -- Step 1: APC at `(vm, v₁)` for small `r > 0` forces `B u * (1 - B u) = 0` for every `u ∈ (0, 1)`.
    have hB_bin : ∀ u ∈ Ioo (0 : ℝ) 1, B u * (1 - B u) = 0 := by
      intro u hu
      have hB_range : B u ∈ Icc (0 : ℝ) 1 := by
        obtain ⟨hl, hr⟩ := hM u hu v₀ hv₀ v₁ hv₁ hv₀₁
        dsimp [B]
        exact ⟨div_nonneg hl (sub_pos.mpr hv₀₁).le, (div_le_one (sub_pos.mpr hv₀₁)).mpr hr⟩
      have hp_eq : (D.diniRoute hM (u, vm)).val = B u := by
        have hM_eq : hC.monotoneOnGaps = hM := Subsingleton.elim _ _
        have hs1 := diniRoute_supporting hC ⟨v₀, hv₀, v₁, hv₁, hv₀₁.ne⟩ hu hvmS hv₁
        have hs0 := diniRoute_supporting hC ⟨v₀, hv₀, v₁, hv₁, hv₀₁.ne⟩ hu hvmS hv₀
        rw [hM_eq, hθ_aff u hu vm hvmS, hθ_aff u hu v₁ hv₁] at hs1
        rw [hM_eq, hθ_aff u hu vm hvmS, hθ_aff u hu v₀ hv₀] at hs0
        have h1 : (D.diniRoute hM (u, vm)).val * (v₁ - vm) ≤ B u * (v₁ - vm) := by linarith
        have h2 : B u * (vm - v₀) ≤ (D.diniRoute hM (u, vm)).val * (vm - v₀) := by linarith
        exact le_antisymm (le_of_mul_le_mul_right h1 (sub_pos.mpr hmv₁))
          (le_of_mul_le_mul_right h2 (sub_pos.mpr hv₀m))
      refine binary_slope_of_apc_bound (vm := vm) hAPC.r0_pos hAPC.nonneg hh_pos hB_range
        fun r hr hcut => ?_
      have hapc_ineq := hAPC.polymerFactor_le hu hr hvmS hv₁ hcut hmv₁.le
      have hpf_eq : D.polymerFactor hM r u vm v₁ =
          (1 - B u) * Real.exp (-r * B u * hstep) + B u * Real.exp (r * (1 - B u) * hstep) := by
        unfold polymerFactor
        rw [hp_eq, hθ_aff u hu vm hvmS, hθ_aff u hu v₁ hv₁]
        dsimp [hstep]
        congr 2
        · congr 1; ring
        · congr 1; ring
      rwa [hpf_eq] at hapc_ineq
    -- Step 2: Sample independent `(U, V) ~ 𝒰.prod ρ` and compute `Cov(X', Y') = 𝔼[A₀(U)^2] = 0`.
    let ρ := gapLaw μ ν
    let Q : Measure (ℝ × ℝ) := Measure.prod 𝒰 ρ
    let P : Measure (ℝ × ℝ) := μ.prod ν
    have hmp : MeasurePreserving D.pair Q P := ⟨D.measurable_pair, D.map_pair⟩
    let A₀ : ℝ → ℝ := fun u => A u - mx
    have hA₀_meas : Measurable A₀ := hA_meas.sub_const mx
    -- Square integrability of `A₀` on `𝒰` from `integrable_sq_theta_level`.
    have hB_sq_int : Integrable (fun u => (B u) ^ 2) 𝒰 := by
      refine (integrable_const (1 : ℝ)).mono' (hB_meas.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rcases mul_eq_zero.mp (hB_bin u hu) with h0 | h1
      · simp [h0]
      · have : B u = 1 := by linarith
        simp [this]
    have hB_int : Integrable B 𝒰 := by
      refine (integrable_const (1 : ℝ)).mono' hB_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs]
      rcases mul_eq_zero.mp (hB_bin u hu) with h0 | h1
      · simp [h0]
      · have : B u = 1 := by linarith
        simp [this]
    have hA₀_int : Integrable A₀ 𝒰 :=
      ((D.integrable_theta_level hM hμ₁ hv₀).add (hB_int.mul_const (d - v₀))).sub
        (integrable_const mx)
    have hA₀_sq_int : Integrable (fun u => (A₀ u) ^ 2) 𝒰 := by
      let c : ℝ := d - v₀
      have hdom : Integrable (fun u => 3 * (D.theta u v₀) ^ 2 + 3 * c ^ 2 * (B u) ^ 2 + 3 * mx ^ 2) 𝒰 :=
        (((D.integrable_sq_theta_level hM hμ₂ hv₀).const_mul 3).add
          (hB_sq_int.const_mul (3 * c ^ 2))).add (integrable_const (3 * mx ^ 2))
      refine hdom.mono' (hA₀_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp [A₀, A, c]
      nlinarith [sq_nonneg (D.theta u v₀ - c * B u), sq_nonneg (D.theta u v₀ + mx),
        sq_nonneg (c * B u + mx)]
    -- Centered gap `W(v) = v - d` is integrable with mean zero under `ρ`.
    have hρ_id_int : Integrable id ρ := by
      have hx : HasLaw Prod.fst μ P := measurePreserving_fst.hasLaw
      have hy : HasLaw Prod.snd ν P := measurePreserving_snd.hasLaw
      have hdiff_int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) P :=
        (hx.integrable hμ₁).sub (hy.integrable hν₁)
      dsimp only [ρ, P]
      rw [gapLaw_eq_map μ ν]
      exact (integrable_map_measure aestronglyMeasurable_id
        (measurable_fst.sub measurable_snd).aemeasurable).mpr hdiff_int
    have hW_int : Integrable (fun v : ℝ => v - d) ρ :=
      hρ_id_int.sub (integrable_const d)
    have hW_mean : ∫ v, (v - d) ∂ρ = 0 := by
      change ∫ v, (id v - d) ∂ρ = 0
      rw [integral_sub hρ_id_int (integrable_const d)]
      simp [d, ρ]
    -- Product of centered outputs integrates to zero on `P = μ.prod ν`, hence on `Q`.
    have hcov_P : ∫ p, (p.1 - mx) * (p.2 - my) ∂P = 0 := by
      rw [integral_prod_mul (f := fun x => x - mx) (g := fun y => y - my)]
      have h1 : ∫ x, (x - mx) ∂μ = 0 := by
        change ∫ x, (id x - mx) ∂μ = 0
        rw [integral_sub hμ₁ (integrable_const mx)]; simp [mx]
      rw [h1, zero_mul]
    have hcov_Q : ∫ q, ((D.pair q).1 - mx) * ((D.pair q).2 - my) ∂Q = 0 := by
      have hm : Measurable (fun p : ℝ × ℝ => (p.1 - mx) * (p.2 - my)) :=
        (measurable_fst.sub_const mx).mul (measurable_snd.sub_const my)
      have := hmp.hasLaw.integral_comp hm.aestronglyMeasurable
      simpa only [Function.comp_def, hcov_P] using this
    -- Expand `((D.pair q).1 - mx) * ((D.pair q).2 - my)` on `Ioo 0 1 ×ˢ S` using `B(1 - B) = 0`.
    have haeU_Q : ∀ᵐ q ∂Q, q.1 ∈ Ioo (0 : ℝ) 1 :=
      (measurePreserving_fst (μ := 𝒰) (ν := ρ)).quasiMeasurePreserving.ae
        (ae_restrict_mem measurableSet_Ioo)
    have haeV_Q : ∀ᵐ q ∂Q, q.2 ∈ S :=
      (measurePreserving_snd (μ := 𝒰) (ν := ρ)).quasiMeasurePreserving.ae
        (gapSet_mem_ae_gapLaw μ ν)
    have hae_prod_Q :
        (fun q : ℝ × ℝ => ((D.pair q).1 - mx) * ((D.pair q).2 - my)) =ᵐ[Q]
          fun q => (A₀ q.1) ^ 2 + (A₀ q.1 * (2 * B q.1 - 1)) * (q.2 - d) := by
      filter_upwards [haeU_Q, haeV_Q] with ⟨u, v⟩ hu hv
      have h1 : (D.pair (u, v)).1 - mx = A₀ u + B u * (v - d) := by
        change D.theta u v - mx = A u - mx + B u * (v - d)
        rw [hθ_aff u hu v hv]; ring
      have h2 : (D.pair (u, v)).2 - my = A₀ u - (1 - B u) * (v - d) := by
        change D.theta u v - v - my = A u - mx - (1 - B u) * (v - d)
        rw [hθ_aff u hu v hv, hd_eq]; ring
      rw [h1, h2]
      have hbin := hB_bin u hu
      linear_combination -(v - d) ^ 2 * hbin
    have hcross_u_int : Integrable (fun u => A₀ u * (2 * B u - 1)) 𝒰 := by
      refine (hA₀_int.abs.const_mul 3).mono'
        (hA₀_meas.mul ((hB_meas.const_mul 2).sub_const 1)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs, abs_mul]
      have h2B : |2 * B u - 1| ≤ 3 := by
        rcases mul_eq_zero.mp (hB_bin u hu) with h0 | h1
        · rw [h0]; norm_num
        · have : B u = 1 := by linarith
          rw [this]; norm_num
      nlinarith [abs_nonneg (A₀ u)]
    have hA₀_sq_zero : ∫ u, (A₀ u) ^ 2 ∂𝒰 = 0 := by
      have hterm1 : Integrable (fun q : ℝ × ℝ => (A₀ q.1) ^ 2 * (1 : ℝ)) Q :=
        Integrable.mul_prod hA₀_sq_int (integrable_const 1)
      have hterm2 : Integrable (fun q : ℝ × ℝ => (A₀ q.1 * (2 * B q.1 - 1)) * (q.2 - d)) Q :=
        Integrable.mul_prod hcross_u_int hW_int
      have hint_eq := hcov_Q
      rw [integral_congr_ae hae_prod_Q] at hint_eq
      have hsimp : ∀ q : ℝ × ℝ,
          (A₀ q.1) ^ 2 + (A₀ q.1 * (2 * B q.1 - 1)) * (q.2 - d) =
            (A₀ q.1) ^ 2 * (1 : ℝ) + (A₀ q.1 * (2 * B q.1 - 1)) * (q.2 - d) := fun q => by ring
      simp_rw [hsimp] at hint_eq
      rw [integral_add hterm1 hterm2,
        integral_prod_mul (f := fun u => (A₀ u) ^ 2) (g := fun _ => (1 : ℝ)),
        integral_prod_mul (f := fun u => A₀ u * (2 * B u - 1)) (g := fun v => v - d),
        hW_mean] at hint_eq
      simpa using hint_eq
    have hae_A₀ : ∀ᵐ u ∂𝒰, A₀ u = 0 := by
      have hae_sq := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun u => sq_nonneg (A₀ u))
        hA₀_sq_int).mp hA₀_sq_zero
      exact hae_sq.mono fun u hu => sq_eq_zero_iff.mp hu
    -- Step 3: Consequently `((D.pair q).1 - mx) * ((D.pair q).2 - my) = 0` `Q`-a.e., hence `P`-a.e.
    have haeA₀_Q : ∀ᵐ q ∂Q, A₀ q.1 = 0 :=
      (measurePreserving_fst (μ := 𝒰) (ν := ρ)).quasiMeasurePreserving.ae hae_A₀
    have hae_zero_Q :
        ∀ᵐ q ∂Q, ((D.pair q).1 - mx) * ((D.pair q).2 - my) = 0 := by
      filter_upwards [haeU_Q, haeA₀_Q, haeV_Q] with ⟨u, v⟩ hu hA0 hv
      have h1 : (D.pair (u, v)).1 - mx = B u * (v - d) := by
        change D.theta u v - mx = B u * (v - d)
        have : A u = mx := sub_eq_zero.mp hA0
        rw [hθ_aff u hu v hv, this]; ring
      have h2 : (D.pair (u, v)).2 - my = -(1 - B u) * (v - d) := by
        change D.theta u v - v - my = -(1 - B u) * (v - d)
        have : A u = mx := sub_eq_zero.mp hA0
        rw [hθ_aff u hu v hv, this, hd_eq]; ring
      rw [h1, h2]
      have hbin := hB_bin u hu
      linear_combination -(v - d) ^ 2 * hbin
    have hae_zero_P : ∀ᵐ p ∂P, (p.1 - mx) * (p.2 - my) = 0 := by
      have hm_set : MeasurableSet {p : ℝ × ℝ | (p.1 - mx) * (p.2 - my) = 0} :=
        measurableSet_eq_fun ((measurable_fst.sub_const mx).mul (measurable_snd.sub_const my))
          measurable_const
      dsimp only [P]
      rw [← D.map_pair]
      exact (ae_map_iff D.measurable_pair.aemeasurable hm_set).mpr hae_zero_Q
    -- `{x ≠ mx} ×ˢ {y ≠ my}` has `P`-measure zero, contradicting `μ({mx}ᶜ) > 0` and `ν({my}ᶜ) > 0`.
    have hprod_zero : P (({mx}ᶜ : Set ℝ) ×ˢ ({my}ᶜ : Set ℝ)) = 0 := by
      rw [ae_iff] at hae_zero_P
      refine measure_mono_null (fun p hp => ?_) hae_zero_P
      rcases hp with ⟨hx, hy⟩
      exact mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)
    rw [Measure.prod_prod] at hprod_zero
    have hμ_pos : 0 < μ ({mx}ᶜ) := measure_compl_singleton_pos_of_ne_dirac hnμ mx
    have hν_pos : 0 < ν ({my}ᶜ) := measure_compl_singleton_pos_of_ne_dirac hnν my
    exact (ENNReal.mul_pos hμ_pos.ne' hν_pos.ne').ne' hprod_zero
  · exact hpos

/-- Immediate specialization of `nonlinearityCoeff_pos` to exact polymer convexity `PC`. -/
theorem nonlinearityCoeff_pos_of_polymerConvex
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hμ₃ : MemLp id 3 μ) (hν₃ : MemLp id 3 ν)
    (hPC : D.PolymerConvexOnGaps) :
    0 < nonlinearityCoeff μ ν :=
  D.nonlinearityCoeff_pos hnμ hnν hμ₃ hν₃ hPC.approxPolymerConvexOnGaps

end ConditionalUpdate

end LatticeGrowth
