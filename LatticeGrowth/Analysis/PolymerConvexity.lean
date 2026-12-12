module

public import LatticeGrowth.Analysis.ConvexMonotonicity
public import LatticeGrowth.Analysis.ConvexSecant
public import LatticeGrowth.Analysis.SupportingSlope
public import LatticeGrowth.Analysis.UpdateSlope
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact and approximate polymer convexity

This module formalizes exact polymer convexity (`PC`, `eq:Phi_def`), the local exponential
comparison factor `ℬ_{r,u}(v, w)` (`eq:defB`) evaluated with the selected upper Dini routing slope
`p_u(v)` from `(M)`, approximate polymer convexity (`APC`), the local exponential comparison bound
`lem:tails-local`, and the convexity hierarchy `PC ⇒ APC ⇒ C` (`lem:convexity-hierarchy`).
-/

public section

open Set Filter MeasureTheory Real
open scoped Topology unitInterval

namespace LatticeGrowth

/-- If `h` is continuous on `[a, b]` and locally nondecreasing to the right at every `t ∈ [a, b)`,
then `h a ≤ h b`. -/
private theorem le_of_continuousOn_eventually_le_nhdsGT {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Icc a b))
    (hstep : ∀ t ∈ Ico a b, ∀ᶠ s in 𝓝[>] t, h t ≤ h s) :
    h a ≤ h b := by
  let E : Set ℝ := {x ∈ Icc a b | h a ≤ h x}
  have haE : a ∈ E := ⟨⟨le_rfl, hab⟩, le_rfl⟩
  have hbd : BddAbove E := ⟨b, fun _ hx => hx.1.2⟩
  let m : ℝ := sSup E
  have ham : a ≤ m := le_csSup hbd haE
  have hmb : m ≤ b := csSup_le ⟨a, haE⟩ fun _ hx => hx.1.2
  have hmI : m ∈ Icc a b := ⟨ham, hmb⟩
  have hm_cl : m ∈ closure E := csSup_mem_closure ⟨a, haE⟩ hbd
  have hclosed : IsClosed E := by
    have heq : E = Icc a b ∩ {x | Ici (h a) (h x)} := rfl
    exact isClosed_Icc.isClosed_le continuousOn_const hcont
  have hmE : m ∈ E := (closure_minimal Subset.rfl hclosed) hm_cl
  rcases hmb.eq_or_lt with h_eq | hlt
  · exact h_eq ▸ hmE.2
  · obtain ⟨u, hmu, hu⟩ := (nhdsGT_basis m).eventually_iff.mp (hstep m ⟨ham, hlt⟩)
    let s : ℝ := min b ((m + u) / 2)
    have hms : m < s := lt_min hlt (by linarith)
    have hsu : s < u := (min_le_right _ _).trans_lt (by linarith)
    have hsb : s ≤ b := min_le_left _ _
    have hsE : s ∈ E := ⟨⟨ham.trans hms.le, hsb⟩, hmE.2.trans (hu ⟨hms, hsu⟩)⟩
    exact (hms.not_ge (le_csSup hbd hsE)).elim

namespace ConditionalUpdate

variable {μ ν : Measure ℝ}

/-- The exponentiated gap domain `ℐ^{(γ)} = exp(γ S) = {exp(γ v) : v ∈ S}` in `eq:Phi_def`. -/
@[expose] noncomputable def polymerDomain (μ ν : Measure ℝ) (γ : ℝ) : Set ℝ :=
  (fun v => Real.exp (γ * v)) '' gapSet μ.support ν.support

/-- The exponentiated update slice `Φ_u^{(γ)}(r) = exp(γ θ_u(γ⁻¹ log r))` in `eq:Phi_def`. -/
@[expose] noncomputable def polymerPhi (D : ConditionalUpdate μ ν) (γ u r : ℝ) : ℝ :=
  Real.exp (γ * D.theta u (γ⁻¹ * Real.log r))

@[simp] theorem polymerPhi_exp (D : ConditionalUpdate μ ν) {γ : ℝ} (hγ : γ ≠ 0) (u v : ℝ) :
    D.polymerPhi γ u (Real.exp (γ * v)) = Real.exp (γ * D.theta u v) := by
  simp [polymerPhi, Real.log_exp, inv_mul_cancel_left₀ hγ]

/-- Polymer convexity `PC` with explicit parameter `γ > 0` (`PC`, `eq:Phi_def`). -/
@[expose] def PolymerConvexWith (D : ConditionalUpdate μ ν) (γ : ℝ) : Prop :=
  0 < γ ∧ D.MonotoneOnGaps ∧
    ∀ u ∈ Ioo (0 : ℝ) 1,
      ConvexOn ℝ (polymerDomain μ ν γ) (D.polymerPhi γ u) ∧
      ContinuousOn (D.polymerPhi γ u) (polymerDomain μ ν γ)

/-- Assumption `PC` (polymer convexity) on the selected conditional update (`PC`, `eq:Phi_def`). -/
@[expose] def PolymerConvexOnGaps (D : ConditionalUpdate μ ν) : Prop :=
  ∃ γ, D.PolymerConvexWith γ

theorem PolymerConvexWith.pos {D : ConditionalUpdate μ ν} {γ : ℝ}
    (hPC : D.PolymerConvexWith γ) : 0 < γ := hPC.1

theorem PolymerConvexWith.monotoneOnGaps {D : ConditionalUpdate μ ν} {γ : ℝ}
    (hPC : D.PolymerConvexWith γ) : D.MonotoneOnGaps := hPC.2.1

theorem PolymerConvexWith.polymerConvexOnGaps {D : ConditionalUpdate μ ν} {γ : ℝ}
    (hPC : D.PolymerConvexWith γ) : D.PolymerConvexOnGaps := ⟨γ, hPC⟩

theorem PolymerConvexOnGaps.monotoneOnGaps {D : ConditionalUpdate μ ν}
    (hPC : D.PolymerConvexOnGaps) : D.MonotoneOnGaps := by
  rcases hPC with ⟨_, h⟩
  exact h.monotoneOnGaps

/-- Under `(M)` and `0 < γ`, continuity of `Φ_u^{(γ)}` on `ℐ^{(γ)}` follows automatically from
the 1-Lipschitz regularity of `θ_u` on `S`, providing a convenient constructor for `PC`
(`PC`, `eq:Phi_def`). -/
theorem PolymerConvexWith.of_convexOn {D : ConditionalUpdate μ ν} {γ : ℝ}
    (hγ : 0 < γ) (hM : D.MonotoneOnGaps)
    (hconv : ∀ u ∈ Ioo (0 : ℝ) 1, ConvexOn ℝ (polymerDomain μ ν γ) (D.polymerPhi γ u)) :
    D.PolymerConvexWith γ := by
  refine ⟨hγ, hM, fun u hu => ⟨hconv u hu, ?_⟩⟩
  let g : ℝ → ℝ := fun r => γ⁻¹ * Real.log r
  have hg_cont : ContinuousOn g (polymerDomain μ ν γ) := by
    refine continuousOn_const.mul fun r hr => ?_
    rcases hr with ⟨v, _, rfl⟩
    exact (Real.continuousAt_log (Real.exp_pos _).ne').continuousWithinAt
  have hg_maps : MapsTo g (polymerDomain μ ν γ) (gapSet μ.support ν.support) := by
    rintro _ ⟨v, hv, rfl⟩
    simpa [g, Real.log_exp, inv_mul_cancel_left₀ hγ.ne'] using hv
  have htheta_cont : ContinuousOn (fun r => D.theta u (g r)) (polymerDomain μ ν γ) :=
    (hM.lipschitzOnWith hu).continuousOn.comp hg_cont hg_maps
  exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul htheta_cont)

/-- Under `PC`, the attainable gap set `S` is an interval (`PC`). -/
theorem PolymerConvexWith.convex_gapSet {D : ConditionalUpdate μ ν} {γ : ℝ}
    (hPC : D.PolymerConvexWith γ) :
    Convex ℝ (gapSet μ.support ν.support) := by
  have hI : OrdConnected (polymerDomain μ ν γ) :=
    convex_iff_ordConnected.mp (hPC.2.2 (1 / 2) (by constructor <;> norm_num)).1.1
  rw [convex_iff_ordConnected]
  refine ⟨fun x hx y hy z hz => ?_⟩
  have hxz : Real.exp (γ * x) ≤ Real.exp (γ * z) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.1 hPC.pos.le)
  have hzy : Real.exp (γ * z) ≤ Real.exp (γ * y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.2 hPC.pos.le)
  obtain ⟨w, hw, heq⟩ := hI.out (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) ⟨hxz, hzy⟩
  have hwz : w = z := mul_left_cancel₀ hPC.pos.ne' (Real.exp_injective heq)
  exact hwz ▸ hw

section Probability

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {D : ConditionalUpdate μ ν}

local notation "S" => gapSet μ.support ν.support

/-- The local exponential comparison factor `ℬ_{r,u}(v, w)` in `eq:defB`, evaluated with the
selected upper Dini routing slope `p_u(v) = (D.diniRoute hD (u, v)).val`. -/
@[expose] noncomputable def polymerFactor (D : ConditionalUpdate μ ν) (hD : D.MonotoneOnGaps)
    (r u v w : ℝ) : ℝ :=
  let p := (D.diniRoute hD (u, v)).val
  (1 - p) * Real.exp (r * (D.theta u v - D.theta u w)) +
    p * Real.exp (r * (D.theta u v - v - D.theta u w + w))

theorem polymerFactor_nonneg (hD : D.MonotoneOnGaps) (r u v w : ℝ) :
    0 ≤ D.polymerFactor hD r u v w := by
  have hp := (D.diniRoute hD (u, v)).property
  unfold polymerFactor
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr hp.2) (Real.exp_pos _).le)
    (mul_nonneg hp.1 (Real.exp_pos _).le)

@[simp] theorem polymerFactor_self (hD : D.MonotoneOnGaps) (r u v : ℝ) :
    D.polymerFactor hD r u v v = 1 := by
  unfold polymerFactor
  simp

/-- Approximate polymer convexity `APC` with explicit parameters `r₀ ∈ (0, exp (-1))` and
`C_APC ≥ 0` (`APC`, `eq:defB`). -/
@[expose] def ApproxPolymerConvexWith (D : ConditionalUpdate μ ν) (r₀ C_APC : ℝ) : Prop :=
  ∃ hM : D.MonotoneOnGaps,
    Convex ℝ (gapSet μ.support ν.support) ∧
    r₀ ∈ Ioo 0 (Real.exp (-1)) ∧
    0 ≤ C_APC ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioc 0 r₀,
      ∀ v ∈ gapSet μ.support ν.support, ∀ w ∈ gapSet μ.support ν.support,
        -(Real.log (1 / r)) ^ 2 ≤ v → v ≤ w →
        D.polymerFactor hM r u v w ≤ Real.exp (C_APC * r ^ 3)

/-- Assumption `APC` (approximate polymer convexity) on the selected conditional update
(`APC`, `eq:defB`). -/
@[expose] def ApproxPolymerConvexOnGaps (D : ConditionalUpdate μ ν) : Prop :=
  ∃ r₀ C_APC, D.ApproxPolymerConvexWith r₀ C_APC

theorem ApproxPolymerConvexWith.monotoneOnGaps {r₀ C_APC : ℝ}
    (hAPC : D.ApproxPolymerConvexWith r₀ C_APC) : D.MonotoneOnGaps :=
  hAPC.1

theorem ApproxPolymerConvexWith.convex_gapSet {r₀ C_APC : ℝ}
    (hAPC : D.ApproxPolymerConvexWith r₀ C_APC) : Convex ℝ S :=
  hAPC.2.1

theorem ApproxPolymerConvexWith.r0_mem {r₀ C_APC : ℝ}
    (hAPC : D.ApproxPolymerConvexWith r₀ C_APC) : r₀ ∈ Ioo 0 (Real.exp (-1)) :=
  hAPC.2.2.1

theorem ApproxPolymerConvexWith.r0_pos {r₀ C_APC : ℝ}
    (hAPC : D.ApproxPolymerConvexWith r₀ C_APC) : 0 < r₀ :=
  hAPC.r0_mem.1

theorem ApproxPolymerConvexWith.nonneg {r₀ C_APC : ℝ}
    (hAPC : D.ApproxPolymerConvexWith r₀ C_APC) : 0 ≤ C_APC :=
  hAPC.2.2.2.1

theorem ApproxPolymerConvexWith.polymerFactor_le {r₀ C_APC : ℝ}
    (hAPC : D.ApproxPolymerConvexWith r₀ C_APC) {u r v w : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioc 0 r₀) (hv : v ∈ S) (hw : w ∈ S)
    (hcut : -(Real.log (1 / r)) ^ 2 ≤ v) (hvw : v ≤ w) :
    D.polymerFactor hAPC.monotoneOnGaps r u v w ≤ Real.exp (C_APC * r ^ 3) :=
  hAPC.2.2.2.2 u hu r hr v hv w hw hcut hvw

theorem ApproxPolymerConvexWith.approxPolymerConvexOnGaps {r₀ C_APC : ℝ}
    (hAPC : D.ApproxPolymerConvexWith r₀ C_APC) : D.ApproxPolymerConvexOnGaps :=
  ⟨r₀, C_APC, hAPC⟩

theorem ApproxPolymerConvexOnGaps.monotoneOnGaps
    (hAPC : D.ApproxPolymerConvexOnGaps) : D.MonotoneOnGaps := by
  rcases hAPC with ⟨_, _, h⟩
  exact h.monotoneOnGaps

/-- At parameter `r = γ`, polymer convexity gives `ℬ_{γ,u}(v, w) ≤ 1` for all `v, w ∈ S`,
respecting the left-derivative convention at a finite greatest gap (`lem:tails-local`). -/
private theorem PolymerConvexWith.polymerFactor_gamma_le_one {γ : ℝ}
    (hPC : D.PolymerConvexWith γ) {u v w : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ S) (hw : w ∈ S) :
    D.polymerFactor hPC.monotoneOnGaps γ u v w ≤ 1 := by
  rcases eq_or_ne v w with rfl | hvw
  · simp
  have hγ : 0 < γ := hPC.pos
  have hM : D.MonotoneOnGaps := hPC.monotoneOnGaps
  have hconvS : OrdConnected S := convex_iff_ordConnected.mp hPC.convex_gapSet
  have hPhi : ConvexOn ℝ (polymerDomain μ ν γ) (D.polymerPhi γ u) := (hPC.2.2 u hu).1
  let e : ℝ → ℝ := fun z => Real.exp (γ * z)
  let r₀ : ℝ := e v
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hr₀_mem : r₀ ∈ polymerDomain μ ν γ := mem_image_of_mem e hv
  have hPhi_r₀ : D.polymerPhi γ u r₀ = Real.exp (γ * D.theta u v) := D.polymerPhi_exp hγ.ne' u v
  have hPhi_pos : 0 < D.polymerPhi γ u r₀ := by rw [hPhi_r₀]; exact Real.exp_pos _
  have hS_nt : (gapSet μ.support ν.support).Nontrivial := ⟨v, hv, w, hw, hvw⟩
  have hsupp : ∀ r' ∈ polymerDomain μ ν γ,
      D.polymerPhi γ u r₀ +
        ((D.diniRoute hM (u, v)).val * D.polymerPhi γ u r₀ / r₀) * (r' - r₀) ≤
          D.polymerPhi γ u r' := by
    classical
    by_cases hmax : IsGreatest S v
    · obtain ⟨y, hy, hne⟩ := hS_nt.exists_ne v
      have hyv : y < v := lt_of_le_of_ne (hmax.2 hy) hne
      have hey_lt : e y < r₀ := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hyv hγ)
      have hb : BddAbove (slope (D.polymerPhi γ u) r₀ '' Ioo (e y) r₀) := by
        refine ⟨D.polymerPhi γ u r₀ / r₀, ?_⟩
        rintro _ ⟨r, hr, rfl⟩
        have hr_pos : 0 < r := (Real.exp_pos _).trans hr.1
        let z : ℝ := γ⁻¹ * Real.log r
        have hrz : e z = r := by
          dsimp [e, z]
          rw [mul_inv_cancel_left₀ hγ.ne', Real.exp_log hr_pos]
        have hyz : y < z := by
          have := Real.log_lt_log (Real.exp_pos _) hr.1
          rw [Real.log_exp] at this
          have h1 := mul_lt_mul_of_pos_left this (inv_pos.mpr hγ)
          simpa [z, inv_mul_cancel_left₀ hγ.ne'] using h1
        have hzv : z < v := by
          have := Real.log_lt_log hr_pos hr.2
          dsimp [r₀, e] at this
          rw [Real.log_exp] at this
          have h1 := mul_lt_mul_of_pos_left this (inv_pos.mpr hγ)
          simpa [z, inv_mul_cancel_left₀ hγ.ne'] using h1
        have hzS : z ∈ S := hconvS.out hy hv ⟨hyz.le, hzv.le⟩
        have hlip := (hM u hu z hzS v hv hzv).2
        have hexp_le : Real.exp (γ * (D.theta u v - v)) ≤ Real.exp (γ * (D.theta u z - z)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hγ.le)
        have hquot : D.polymerPhi γ u r₀ / r₀ ≤ D.polymerPhi γ u r / r := by
          rw [← hrz, D.polymerPhi_exp hγ.ne' u z, hPhi_r₀]
          simpa only [r₀, e, ← Real.exp_sub, mul_sub] using hexp_le
        have hmul : (D.polymerPhi γ u r₀ / r₀) * r ≤ D.polymerPhi γ u r :=
          (le_div_iff₀ hr_pos).mp hquot
        have hcancel : (D.polymerPhi γ u r₀ / r₀) * r₀ = D.polymerPhi γ u r₀ :=
          div_mul_cancel₀ _ hr₀_pos.ne'
        rw [slope_def_field]
        have hneg : r - r₀ < 0 := sub_neg.mpr hr.2
        rw [div_le_iff_of_neg hneg, mul_sub, hcancel]
        linarith
      obtain ⟨q, hq_deriv, hq_supp⟩ :=
        exists_left_supporting_deriv hPhi hr₀_mem (mem_image_of_mem e hy) hey_lt hb
      have he_deriv : HasDerivWithinAt e (γ * r₀) (Iio v) v := by
        simpa [e, r₀, mul_comm] using
          (((hasDerivAt_id v).const_mul γ).exp).hasDerivWithinAt
      have he_maps : MapsTo e (Iio v) (Iio r₀) := fun z hz =>
        Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hz hγ)
      have hcomp1 : HasDerivWithinAt ((D.polymerPhi γ u) ∘ e) (q * (γ * r₀)) (Iio v) v :=
        hq_deriv.comp v he_deriv he_maps
      have hlog : HasDerivAt (fun x => γ⁻¹ * Real.log x) (γ⁻¹ * (D.polymerPhi γ u r₀)⁻¹)
          (D.polymerPhi γ u r₀) :=
        (Real.hasDerivAt_log hPhi_pos.ne').const_mul γ⁻¹
      have hcomp2 : HasDerivWithinAt ((fun x => γ⁻¹ * Real.log x) ∘ ((D.polymerPhi γ u) ∘ e))
          ((γ⁻¹ * (D.polymerPhi γ u r₀)⁻¹) * (q * (γ * r₀))) (Iio v) v :=
        hlog.comp_hasDerivWithinAt v hcomp1
      have hderiv_interp : HasDerivWithinAt (D.interpolatedTheta u)
          (q * r₀ / D.polymerPhi γ u r₀) (Iio v) v := by
        have hval : (γ⁻¹ * (D.polymerPhi γ u r₀)⁻¹) * (q * (γ * r₀)) =
            q * r₀ / D.polymerPhi γ u r₀ := by
          field_simp [hγ.ne', hPhi_pos.ne']
        rw [← hval]
        refine hcomp2.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Ioo_mem_nhdsLT hyv] with z hz
          have hzS : z ∈ S := hconvS.out hy hv ⟨hz.1.le, hz.2.le⟩
          rw [D.interpolatedTheta_eq u hzS]
          dsimp [e]
          rw [D.polymerPhi_exp hγ.ne' u z, Real.log_exp, inv_mul_cancel_left₀ hγ.ne']
        · rw [D.interpolatedTheta_eq u hv]
          dsimp [e]
          rw [D.polymerPhi_exp hγ.ne' u v, Real.log_exp, inv_mul_cancel_left₀ hγ.ne']
      have ht : Tendsto (slope (D.interpolatedTheta u) v) (𝓝[<] v)
          (𝓝 (q * r₀ / D.polymerPhi γ u r₀)) := by
        simpa only [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self
          (show v ∉ Iio v from lt_irrefl _)] using hderiv_interp
      have hp_eq : (D.diniRoute hM (u, v)).val = q * r₀ / D.polymerPhi γ u r₀ := by
        rw [D.diniRoute_at_max hM u hmax]
        simpa only [leftDiniSlope, slope_fun_def_field] using ht.limsup_eq
      have hq_eq : q = (D.diniRoute hM (u, v)).val * D.polymerPhi γ u r₀ / r₀ := by
        rw [hp_eq]
        field_simp [hr₀_pos.ne', hPhi_pos.ne']
      simpa only [hq_eq] using hq_supp
    · obtain ⟨y, hy, hvy⟩ : ∃ y ∈ S, v < y := by
        by_contra! hle
        exact hmax ⟨hv, hle⟩
      have hey_gt : r₀ < e y := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hvy hγ)
      have hb : BddBelow (slope (D.polymerPhi γ u) r₀ '' Ioo r₀ (e y)) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨r, hr, rfl⟩
        have hr_pos : 0 < r := hr₀_pos.trans hr.1
        let z : ℝ := γ⁻¹ * Real.log r
        have hrz : e z = r := by
          dsimp [e, z]
          rw [mul_inv_cancel_left₀ hγ.ne', Real.exp_log hr_pos]
        have hvz : v < z := by
          have := Real.log_lt_log hr₀_pos hr.1
          dsimp [r₀, e] at this
          rw [Real.log_exp] at this
          have h1 := mul_lt_mul_of_pos_left this (inv_pos.mpr hγ)
          simpa [z, inv_mul_cancel_left₀ hγ.ne'] using h1
        have hzy : z < y := by
          have := Real.log_lt_log hr_pos hr.2
          dsimp [e] at this
          rw [Real.log_exp] at this
          have h1 := mul_lt_mul_of_pos_left this (inv_pos.mpr hγ)
          simpa [z, inv_mul_cancel_left₀ hγ.ne'] using h1
        have hzS : z ∈ S := hconvS.out hv hy ⟨hvz.le, hzy.le⟩
        have hmono := (hM u hu v hv z hzS hvz).1
        have hPhi_le : D.polymerPhi γ u r₀ ≤ D.polymerPhi γ u r := by
          rw [← hrz, D.polymerPhi_exp hγ.ne' u z, hPhi_r₀]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_nonneg.mp hmono) hγ.le)
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.mpr hPhi_le) (sub_nonneg.mpr hr.1.le)
      obtain ⟨q, hq_deriv, hq_supp⟩ :=
        exists_right_supporting_deriv hPhi hr₀_mem (mem_image_of_mem e hy) hey_gt hb
      have he_deriv : HasDerivWithinAt e (γ * r₀) (Ioi v) v := by
        simpa [e, r₀, mul_comm] using
          (((hasDerivAt_id v).const_mul γ).exp).hasDerivWithinAt
      have he_maps : MapsTo e (Ioi v) (Ioi r₀) := fun z hz =>
        Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hz hγ)
      have hcomp1 : HasDerivWithinAt ((D.polymerPhi γ u) ∘ e) (q * (γ * r₀)) (Ioi v) v :=
        hq_deriv.comp v he_deriv he_maps
      have hlog : HasDerivAt (fun x => γ⁻¹ * Real.log x) (γ⁻¹ * (D.polymerPhi γ u r₀)⁻¹)
          (D.polymerPhi γ u r₀) :=
        (Real.hasDerivAt_log hPhi_pos.ne').const_mul γ⁻¹
      have hcomp2 : HasDerivWithinAt ((fun x => γ⁻¹ * Real.log x) ∘ ((D.polymerPhi γ u) ∘ e))
          ((γ⁻¹ * (D.polymerPhi γ u r₀)⁻¹) * (q * (γ * r₀))) (Ioi v) v :=
        hlog.comp_hasDerivWithinAt v hcomp1
      have hderiv_interp : HasDerivWithinAt (D.interpolatedTheta u)
          (q * r₀ / D.polymerPhi γ u r₀) (Ioi v) v := by
        have hval : (γ⁻¹ * (D.polymerPhi γ u r₀)⁻¹) * (q * (γ * r₀)) =
            q * r₀ / D.polymerPhi γ u r₀ := by
          field_simp [hγ.ne', hPhi_pos.ne']
        rw [← hval]
        refine hcomp2.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT hvy] with z hz
          have hzS : z ∈ S := hconvS.out hv hy ⟨hz.1.le, hz.2.le⟩
          rw [D.interpolatedTheta_eq u hzS]
          dsimp [e]
          rw [D.polymerPhi_exp hγ.ne' u z, Real.log_exp, inv_mul_cancel_left₀ hγ.ne']
        · rw [D.interpolatedTheta_eq u hv]
          dsimp [e]
          rw [D.polymerPhi_exp hγ.ne' u v, Real.log_exp, inv_mul_cancel_left₀ hγ.ne']
      have ht : Tendsto (slope (D.interpolatedTheta u) v) (𝓝[>] v)
          (𝓝 (q * r₀ / D.polymerPhi γ u r₀)) := by
        simpa only [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self
          (show v ∉ Ioi v from lt_irrefl _)] using hderiv_interp
      have hp_eq : (D.diniRoute hM (u, v)).val = q * r₀ / D.polymerPhi γ u r₀ := by
        rw [D.diniRoute_of_lt hM u hy hvy]
        simpa only [rightDiniSlope, slope_fun_def_field] using ht.limsup_eq
      have hq_eq : q = (D.diniRoute hM (u, v)).val * D.polymerPhi γ u r₀ / r₀ := by
        rw [hp_eq]
        field_simp [hr₀_pos.ne', hPhi_pos.ne']
      simpa only [hq_eq] using hq_supp
  have hw_ineq := hsupp (e w) (mem_image_of_mem e hw)
  have hPhi_ew : D.polymerPhi γ u (e w) = Real.exp (γ * D.theta u w) :=
    D.polymerPhi_exp hγ.ne' u w
  rw [hPhi_r₀, hPhi_ew] at hw_ineq
  dsimp only [r₀, e] at hw_ineq
  let p := (D.diniRoute hM (u, v)).val
  have hexp_w_pos : 0 < Real.exp (γ * D.theta u w) := Real.exp_pos _
  have hw_div :
      (Real.exp (γ * D.theta u v) +
        p * Real.exp (γ * D.theta u v) / Real.exp (γ * v) *
          (Real.exp (γ * w) - Real.exp (γ * v))) / Real.exp (γ * D.theta u w) ≤ 1 :=
    (div_le_one hexp_w_pos).mpr hw_ineq
  have hrewrite :
      (Real.exp (γ * D.theta u v) +
        p * Real.exp (γ * D.theta u v) / Real.exp (γ * v) *
          (Real.exp (γ * w) - Real.exp (γ * v))) / Real.exp (γ * D.theta u w) =
      D.polymerFactor hM γ u v w := by
    unfold polymerFactor
    dsimp only [p]
    have h1 : Real.exp (γ * (D.theta u v - D.theta u w)) =
        Real.exp (γ * D.theta u v) / Real.exp (γ * D.theta u w) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    have h2 : Real.exp (γ * (D.theta u v - v - D.theta u w + w)) =
        Real.exp (γ * D.theta u v) * Real.exp (γ * w) /
          (Real.exp (γ * v) * Real.exp (γ * D.theta u w)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
      congr 1
      ring
    rw [h1, h2]
    field_simp [(Real.exp_pos (γ * v)).ne', hexp_w_pos.ne']
    ring
  linarith [hw_div, hrewrite]

/-- Local exponential comparison (`lem:tails-local`): under `PC` with parameter `γ > 0`,
`ℬ_{r,u}(v, w) ≤ 1` for every `u ∈ (0, 1)`, every `v, w ∈ S`, and every `0 < r ≤ γ`. -/
theorem PolymerConvexWith.polymerFactor_le_one {γ : ℝ}
    (hPC : D.PolymerConvexWith γ) {u r v w : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioc 0 γ) (hv : v ∈ S) (hw : w ∈ S) :
    D.polymerFactor hPC.monotoneOnGaps r u v w ≤ 1 := by
  have hγ : 0 < γ := hPC.pos
  have hM : D.MonotoneOnGaps := hPC.monotoneOnGaps
  have hbase := hPC.polymerFactor_gamma_le_one hu hv hw
  let t : ℝ := r / γ
  have ht0 : 0 ≤ t := div_nonneg hr.1.le hγ.le
  have ht1 : t ≤ 1 := (div_le_one hγ).mpr hr.2
  have hconc := Real.concaveOn_rpow ht0 ht1
  let p : ℝ := (D.diniRoute hM (u, v)).val
  have hp : p ∈ Icc (0 : ℝ) 1 := (D.diniRoute hM (u, v)).property
  let A : ℝ := Real.exp (γ * (D.theta u v - D.theta u w))
  let B : ℝ := Real.exp (γ * (D.theta u v - v - D.theta u w + w))
  have hAt : A ^ t = Real.exp (r * (D.theta u v - D.theta u w)) := by
    dsimp [A, t]
    rw [← Real.exp_mul]
    congr 1
    field_simp [hγ.ne']
  have hBt : B ^ t = Real.exp (r * (D.theta u v - v - D.theta u w + w)) := by
    dsimp [B, t]
    rw [← Real.exp_mul]
    congr 1
    field_simp [hγ.ne']
  have hjensen : (1 - p) * A ^ t + p * B ^ t ≤ ((1 - p) * A + p * B) ^ t := by
    simpa only [smul_eq_mul] using
      hconc.2 (mem_Ici.mpr (Real.exp_pos _).le) (mem_Ici.mpr (Real.exp_pos _).le)
        (sub_nonneg.mpr hp.2) hp.1 (by ring)
  calc
    D.polymerFactor hM r u v w = (1 - p) * A ^ t + p * B ^ t := by
      unfold polymerFactor
      dsimp only [p]
      rw [hAt, hBt]
    _ ≤ ((1 - p) * A + p * B) ^ t := hjensen
    _ = (D.polymerFactor hM γ u v w) ^ t := rfl
    _ ≤ (1 : ℝ) ^ t := Real.rpow_le_rpow (D.polymerFactor_nonneg hM γ u v w) hbase ht0
    _ = 1 := Real.one_rpow t

/-- First implication `PC ⇒ APC` in `lem:convexity-hierarchy`, with explicit parameters
`r₀ = min γ (exp (-2))` and `C_APC = 0`. -/
theorem PolymerConvexWith.approxPolymerConvexWith {γ : ℝ}
    (hPC : D.PolymerConvexWith γ) :
    D.ApproxPolymerConvexWith (min γ (Real.exp (-2))) 0 := by
  refine ⟨hPC.monotoneOnGaps, hPC.convex_gapSet, ?_, le_rfl, ?_⟩
  · refine ⟨lt_min hPC.pos (Real.exp_pos _), ?_⟩
    exact (min_le_right _ _).trans_lt (Real.exp_lt_exp.mpr (by norm_num))
  · intro u hu r hr v hv w hw _ _
    simpa using hPC.polymerFactor_le_one hu ⟨hr.1, hr.2.trans (min_le_left _ _)⟩ hv hw

/-- `PC ⇒ APC` (`lem:convexity-hierarchy`). -/
theorem PolymerConvexOnGaps.approxPolymerConvexOnGaps
    (hPC : D.PolymerConvexOnGaps) : D.ApproxPolymerConvexOnGaps := by
  rcases hPC with ⟨γ, hγ⟩
  exact hγ.approxPolymerConvexWith.approxPolymerConvexOnGaps

/-- Forward supporting-line inequality `eq:supporting-ineq` derived from `APC` by letting
`r ↓ 0` so that `-(log (1 / r)) ^ 2 ≤ v ≤ w`. -/
theorem ApproxPolymerConvexWith.diniRoute_forward_supporting {r₀ C_APC : ℝ}
    (hAPC : D.ApproxPolymerConvexWith r₀ C_APC) {u v w : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ S) (hw : w ∈ S) (hvw : v ≤ w) :
    D.theta u v + (D.diniRoute hAPC.monotoneOnGaps (u, v)).val * (w - v) ≤ D.theta u w := by
  have hM := hAPC.monotoneOnGaps
  let p : ℝ := (D.diniRoute hM (u, v)).val
  have hp : p ∈ Icc (0 : ℝ) 1 := (D.diniRoute hM (u, v)).property
  let δ : ℝ := D.theta u v - D.theta u w + p * (w - v)
  suffices hδ : δ ≤ 0 by
    dsimp [δ, p] at hδ
    linarith
  by_contra! hpos
  let L : ℝ := Real.sqrt (max (-v) 0) + 1
  have hLpos : 0 < L := by positivity
  let r₁ : ℝ := min r₀ (Real.exp (-L))
  have hr₁pos : 0 < r₁ := lt_min hAPC.r0_pos (Real.exp_pos _)
  let r₂ : ℝ := Real.sqrt (δ / (2 * (C_APC + 1)))
  have hC1 : 0 < C_APC + 1 := by linarith [hAPC.nonneg]
  have hr₂pos : 0 < r₂ := Real.sqrt_pos.mpr (by positivity)
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁pos hr₂pos
  have hr_r₀ : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr_exp : r ≤ Real.exp (-L) := (min_le_left _ _).trans (min_le_right _ _)
  have hcut : -(Real.log (1 / r)) ^ 2 ≤ v := by
    have hinv : Real.exp L ≤ 1 / r := by
      rw [le_div_iff₀ hr_pos]
      calc
        Real.exp L * r ≤ Real.exp L * Real.exp (-L) :=
          mul_le_mul_of_nonneg_left hr_exp (Real.exp_pos L).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hlog : L ≤ Real.log (1 / r) := by
      have := Real.log_le_log (Real.exp_pos L) hinv
      simpa [Real.log_exp] using this
    have hsq : L ^ 2 ≤ (Real.log (1 / r)) ^ 2 := by
      nlinarith
    have hL2 : -v ≤ L ^ 2 := by
      have hm : -v ≤ max (-v) 0 := le_max_left _ _
      have hs : (Real.sqrt (max (-v) 0)) ^ 2 = max (-v) 0 := Real.sq_sqrt (le_max_right _ _)
      dsimp [L]
      nlinarith [Real.sqrt_nonneg (max (-v) 0)]
    linarith
  have hB := hAPC.polymerFactor_le hu ⟨hr_pos, hr_r₀⟩ hv hw hcut hvw
  let x₁ : ℝ := r * (D.theta u v - D.theta u w)
  let x₂ : ℝ := r * (D.theta u v - v - D.theta u w + w)
  have hjensen : Real.exp ((1 - p) * x₁ + p * x₂) ≤ D.polymerFactor hM r u v w := by
    simpa only [polymerFactor, smul_eq_mul] using
      convexOn_exp.2 (mem_univ x₁) (mem_univ x₂) (sub_nonneg.mpr hp.2) hp.1 (by ring)
  have hcomb : (1 - p) * x₁ + p * x₂ = r * δ := by
    dsimp [x₁, x₂, δ]
    ring
  rw [hcomb] at hjensen
  have hexp_ineq : r * δ ≤ C_APC * r ^ 3 :=
    Real.exp_le_exp.mp (hjensen.trans hB)
  have hdiv : δ ≤ C_APC * r ^ 2 := by
    have : r * δ ≤ r * (C_APC * r ^ 2) := by
      calc
        r * δ ≤ C_APC * r ^ 3 := hexp_ineq
        _ = r * (C_APC * r ^ 2) := by ring
    exact le_of_mul_le_mul_left this hr_pos
  have hr_sq : r ^ 2 ≤ δ / (2 * (C_APC + 1)) := by
    have hrr₂ : r ≤ r₂ := min_le_right _ _
    calc
      r ^ 2 ≤ r₂ ^ 2 := by nlinarith
      _ = δ / (2 * (C_APC + 1)) := Real.sq_sqrt (by positivity)
  have hsmall : C_APC * r ^ 2 < δ := by
    calc
      C_APC * r ^ 2 ≤ (C_APC + 1) * r ^ 2 := by nlinarith [sq_nonneg r]
      _ ≤ (C_APC + 1) * (δ / (2 * (C_APC + 1))) :=
        mul_le_mul_of_nonneg_left hr_sq hC1.le
      _ = δ / 2 := by field_simp [hC1.ne']
      _ < δ := by linarith
  exact (hdiv.trans_lt hsmall).false

/-- Forward supporting-line inequality `eq:supporting-ineq` under `ApproxPolymerConvexOnGaps`. -/
theorem ApproxPolymerConvexOnGaps.diniRoute_forward_supporting
    (hAPC : D.ApproxPolymerConvexOnGaps) {u v w : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ S) (hw : w ∈ S) (hvw : v ≤ w) :
    D.theta u v + (D.diniRoute hAPC.monotoneOnGaps (u, v)).val * (w - v) ≤ D.theta u w := by
  have hAPC' := hAPC
  obtain ⟨r₀, C_APC, h⟩ := hAPC'
  have hM : hAPC.monotoneOnGaps = h.monotoneOnGaps := Subsingleton.elim _ _
  simpa only [hM] using h.diniRoute_forward_supporting hu hv hw hvw

/-- Second implication `APC ⇒ C` in `lem:convexity-hierarchy`: showing that
`t ↦ (θ_u(w) - θ_u(t)) / (w - t)` is nondecreasing on `[a, b]` for `a < b < w` in `S` proves
that `D.theta u` is convex and continuous on `S`. -/
theorem ApproxPolymerConvexWith.convexOnGaps {r₀ C_APC : ℝ}
    (hAPC : D.ApproxPolymerConvexWith r₀ C_APC) : D.ConvexOnGaps := by
  have hM := hAPC.monotoneOnGaps
  have hconvS := hAPC.convex_gapSet
  have hordS : OrdConnected S := convex_iff_ordConnected.mp hconvS
  intro u hu
  refine ⟨?_, (hM.lipschitzOnWith hu).continuousOn⟩
  refine convexOn_of_slope_mono_adjacent hconvS ?_
  intro a b w ha hw hab hbw
  have haw : a < w := hab.trans hbw
  have hbS : b ∈ S := hordS.out ha hw ⟨hab.le, hbw.le⟩
  let g : ℝ → ℝ := fun t => (D.theta u w - D.theta u t) / (w - t)
  have hg_mono : g a ≤ g b := by
    refine le_of_forall_pos_lt_add fun δ hδ => ?_
    let c : ℝ := δ / (2 * (b - a))
    have hc_pos : 0 < c := div_pos hδ (by linarith)
    let h : ℝ → ℝ := fun t => g t + c * t
    have hsub : Icc a b ⊆ S := fun t ht => hordS.out ha hbS ht
    have hcont_theta : ContinuousOn (D.theta u) (Icc a b) :=
      ((hM.lipschitzOnWith hu).continuousOn).mono hsub
    have hcont_g : ContinuousOn g (Icc a b) := by
      refine (continuousOn_const.sub hcont_theta).div
        (continuousOn_const.sub continuousOn_id) ?_
      intro t ht
      linarith [ht.2, hbw]
    have hcont_h : ContinuousOn h (Icc a b) :=
      hcont_g.add (continuousOn_const.mul continuousOn_id)
    have hloc : ∀ t ∈ Ico a b, ∀ᶠ s in 𝓝[>] t, h t ≤ h s := by
      intro t ht
      have htw : t < w := ht.2.trans hbw
      have htS : t ∈ S := hsub ⟨ht.1, ht.2.le⟩
      let p : ℝ := (D.diniRoute hM (u, t)).val
      have hp_eq : p = rightDiniSlope (D.interpolatedTheta u) t :=
        D.diniRoute_of_lt hM u hw htw
      have hp_supp : p ≤ g t := by
        have hs := hAPC.diniRoute_forward_supporting hu htS hw htw.le
        dsimp [g, p] at hs ⊢
        rw [le_div_iff₀ (sub_pos.mpr htw)]
        linarith
      let ε : ℝ := c * (w - b)
      have hε_pos : 0 < ε := mul_pos hc_pos (sub_pos.mpr hbw)
      have hreg := hM.interpolatedTheta_regular u
      have hsec_bdd : IsBoundedUnder (· ≤ ·) (𝓝[>] t)
          (fun s => (D.interpolatedTheta u s - D.interpolatedTheta u t) / (s - t)) := by
        refine ⟨1, eventually_map.mpr ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        rw [div_le_one (sub_pos.mpr hs)]
        have hdist := hreg.2.dist_le_mul s t
        have hnonneg : 0 ≤ D.interpolatedTheta u s - D.interpolatedTheta u t :=
          sub_nonneg.mpr (hreg.1 hs.le)
        simpa [Real.dist_eq, abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr hs.le)]
          using hdist
      have hlt_limsup : rightDiniSlope (D.interpolatedTheta u) t < p + ε := by
        rw [← hp_eq]
        linarith
      have hev := eventually_lt_of_limsup_lt hlt_limsup hsec_bdd
      filter_upwards [hev, Ioo_mem_nhdsGT ht.2] with s hs_sec hs_Ioo
      have hts : t < s := hs_Ioo.1
      have hsb : s < b := hs_Ioo.2
      have hsw : s < w := hsb.trans hbw
      have hsS : s ∈ S := hsub ⟨ht.1.trans hts.le, hsb.le⟩
      rw [D.interpolatedTheta_eq u hsS, D.interpolatedTheta_eq u htS] at hs_sec
      have hdiff_id : (g s - g t) / (s - t) =
          (g t - (D.theta u s - D.theta u t) / (s - t)) / (w - s) := by
        dsimp [g]
        field_simp [(sub_pos.mpr hts).ne', (sub_pos.mpr htw).ne', (sub_pos.mpr hsw).ne']
        ring
      have hnum : -c * (w - s) < g t - (D.theta u s - D.theta u t) / (s - t) := by
        have h1 : -ε < g t - (D.theta u s - D.theta u t) / (s - t) := by linarith
        have h2 : -c * (w - s) < -ε := by
          dsimp [ε]
          nlinarith
        linarith
      have hquot : -c < (g s - g t) / (s - t) := by
        rw [hdiff_id]
        exact (lt_div_iff₀ (sub_pos.mpr hsw)).mpr (by linarith)
      have hinc : -c * (s - t) < g s - g t :=
        (lt_div_iff₀ (sub_pos.mpr hts)).mp hquot
      dsimp [h]
      linarith
    have hle := le_of_continuousOn_eventually_le_nhdsGT hab.le hcont_h hloc
    have hba : 0 < b - a := sub_pos.mpr hab
    have hc_mul : c * (b - a) = δ / 2 := by
      dsimp [c]
      field_simp [hba.ne']
    dsimp [h] at hle
    linarith
  dsimp [g] at hg_mono
  have hwa : 0 < w - a := sub_pos.mpr haw
  have hwb : 0 < w - b := sub_pos.mpr hbw
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcross : (D.theta u w - D.theta u a) * (w - b) ≤ (D.theta u w - D.theta u b) * (w - a) :=
    (div_le_div_iff₀ hwa hwb).mp hg_mono
  rw [div_le_div_iff₀ hba hwb]
  linarith

/-- `APC ⇒ C` (`lem:convexity-hierarchy`): approximate polymer convexity implies the existing
`ConditionalUpdate.ConvexOnGaps`. -/
theorem ApproxPolymerConvexOnGaps.convexOnGaps
    (hAPC : D.ApproxPolymerConvexOnGaps) : D.ConvexOnGaps := by
  rcases hAPC with ⟨_, _, h⟩
  exact h.convexOnGaps

/-- `PC ⇒ C` (`lem:convexity-hierarchy`). -/
theorem PolymerConvexOnGaps.convexOnGaps
    (hPC : D.PolymerConvexOnGaps) : D.ConvexOnGaps :=
  hPC.approxPolymerConvexOnGaps.convexOnGaps

/-- The full convexity hierarchy `PC ⇒ APC ⇒ C` (`lem:convexity-hierarchy`). -/
theorem convexity_hierarchy (D : ConditionalUpdate μ ν) :
    (D.PolymerConvexOnGaps → D.ApproxPolymerConvexOnGaps) ∧
    (D.ApproxPolymerConvexOnGaps → D.ConvexOnGaps) :=
  ⟨PolymerConvexOnGaps.approxPolymerConvexOnGaps, ApproxPolymerConvexOnGaps.convexOnGaps⟩

end Probability

end ConditionalUpdate

end LatticeGrowth
