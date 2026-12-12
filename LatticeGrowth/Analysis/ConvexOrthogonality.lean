module

public import LatticeGrowth.Analysis.ConvexSecant
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convexity and moment orthogonality

This module proves Lemma `lem:convex-orthogonality`: if a random variable `W` takes values in a
real interval `J`, `f : ℝ → ℝ` is convex on `J`, `𝔼[(1 + W^2) |f(W)|] < ∞`, and
`𝔼[f(W)] = 𝔼[W f(W)] = 0`, then `𝔼[W^2 f(W)] ≥ 0`, with equality if and only if `f(W) = 0` almost
surely.

Because every real convex function on a real interval `J` is continuous on `interior J` and `J`
differs from `interior J` by at most its two endpoints, Borel measurability of `J.indicator f` is
derived automatically from `ConvexOn ℝ J f`, without requiring a separate measurability hypothesis
on `f` or `J`. Endpoint atoms at the two sign-change thresholds are handled explicitly.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace LatticeGrowth

section Measurability

/-- The boundary `J \ interior J` of any convex subset `J ⊆ ℝ` has at most two points (a possible
minimum and a possible maximum of `J`). -/
private theorem finite_diff_interior_of_convex {J : Set ℝ} (hJ : Convex ℝ J) :
    (J \ interior J).Finite := by
  have hord : OrdConnected J := convex_iff_ordConnected.mp hJ
  let mins : Set ℝ := {x ∈ J | ∀ y ∈ J, x ≤ y}
  let maxs : Set ℝ := {x ∈ J | ∀ y ∈ J, y ≤ x}
  have hmin_sub : mins.Subsingleton := fun x hx y hy => le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  have hmax_sub : maxs.Subsingleton := fun x hx y hy => le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
  refine (hmin_sub.finite.union hmax_sub.finite).subset fun x hx => ?_
  rcases hx with ⟨hxJ, hx_not_int⟩
  by_contra hnot
  have h1 : ∃ a ∈ J, a < x := by
    by_contra h
    exact hnot (Or.inl ⟨hxJ, fun y hy => not_lt.mp fun hlt => h ⟨y, hy, hlt⟩⟩)
  have h2 : ∃ b ∈ J, x < b := by
    by_contra h
    exact hnot (Or.inr ⟨hxJ, fun y hy => not_lt.mp fun hlt => h ⟨y, hy, hlt⟩⟩)
  obtain ⟨⟨a, haJ, hax⟩, ⟨b, hbJ, hxb⟩⟩ := h1, h2
  have hsub : Ioo a b ⊆ J := fun z hz => hord.out haJ hbJ ⟨hz.1.le, hz.2.le⟩
  exact hx_not_int (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Ioo_mem_nhds hax hxb) hsub))

/-- Every convex subset of `ℝ` (every real interval) is Borel measurable. -/
theorem measurableSet_of_convex_real {J : Set ℝ} (hJ : Convex ℝ J) : MeasurableSet J := by
  have heq : J = interior J ∪ (J \ interior J) := by
    ext x
    by_cases hx : x ∈ interior J
    · simp [hx, interior_subset hx]
    · simp [hx]
  rw [heq]
  exact isOpen_interior.measurableSet.union (finite_diff_interior_of_convex hJ).measurableSet

/-- Every function convex on `J ⊆ ℝ` is continuous at every point of `interior J`. -/
private theorem continuousOn_interior_of_convexOn_real {J : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ J f) : ContinuousOn f (interior J) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨a', b', ⟨ha'x, hxb'⟩, hIoo⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp hx)
  let a : ℝ := (a' + x) / 2
  let b : ℝ := (x + b') / 2
  have hax : a < x := by dsimp [a]; linarith
  have hxb : x < b := by dsimp [b]; linarith
  have ha'a : a' < a := by dsimp [a]; linarith
  have hbb' : b < b' := by dsimp [b]; linarith
  have haJ : a ∈ J := hIoo ⟨ha'a, hax.trans hxb'⟩
  have hbJ : b ∈ J := hIoo ⟨ha'x.trans hxb, hbb'⟩
  have hxJ : x ∈ J := interior_subset hx
  have hbdd_r : BddBelow (slope f x '' Ioo x b) := by
    refine ⟨slope f a x, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [slope_def_field, slope_def_field]
    exact hf.slope_mono_adjacent haJ (hIoo ⟨ha'x.trans hz.1, hz.2.trans hbb'⟩) hax hz.1
  have hbdd_l : BddAbove (slope f x '' Ioo a x) := by
    refine ⟨slope f x b, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [slope_comm, slope_def_field, slope_def_field]
    exact hf.slope_mono_adjacent (hIoo ⟨ha'a.trans hz.1, hz.2.trans hxb'⟩) hbJ hz.2 hxb
  obtain ⟨pr, hpr, _⟩ := exists_right_supporting_deriv hf hxJ hbJ hxb hbdd_r
  obtain ⟨pl, hpl, _⟩ := exists_left_supporting_deriv hf hxJ haJ hax hbdd_l
  exact continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_Iio_iff_Iic.mp hpl.continuousWithinAt,
      continuousWithinAt_Ioi_iff_Ici.mp hpr.continuousWithinAt⟩

/-- For any `f : ℝ → ℝ` convex on `J ⊆ ℝ`, the zero-extended indicator `J.indicator f` is Borel
measurable. -/
theorem measurable_indicator_of_convexOn_real {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f) :
    Measurable (J.indicator f) := by
  have hcont_int : ContinuousOn f (interior J) := continuousOn_interior_of_convexOn_real hf
  have hmeas_int : Measurable ((interior J).indicator f) := by
    refine measurable_of_isOpen fun V hV => ?_
    have hinter_open : IsOpen (interior J ∩ f ⁻¹' V) :=
      hcont_int.isOpen_inter_preimage isOpen_interior hV
    by_cases h0 : (0 : ℝ) ∈ V
    · have heq : (interior J).indicator f ⁻¹' V = (interior J ∩ f ⁻¹' V) ∪ (interior J)ᶜ := by
        ext x
        by_cases hx : x ∈ interior J <;> simp [hx, h0]
      rw [heq]
      exact hinter_open.measurableSet.union isOpen_interior.measurableSet.compl
    · have heq : (interior J).indicator f ⁻¹' V = interior J ∩ f ⁻¹' V := by
        ext x
        by_cases hx : x ∈ interior J <;> simp [hx, h0]
      rw [heq]
      exact hinter_open.measurableSet
  have hfin : (J \ interior J).Finite := finite_diff_interior_of_convex hf.1
  have hmeas_bd : Measurable ((J \ interior J).indicator f) := by
    refine measurable_of_isOpen fun V _ => ?_
    by_cases h0 : (0 : ℝ) ∈ V
    · have hsub : ((J \ interior J).indicator f ⁻¹' V)ᶜ ⊆ J \ interior J := by
        intro x hx
        by_contra hnot
        exact hx (by simp [hnot, h0])
      exact MeasurableSet.of_compl (hfin.subset hsub).measurableSet
    · have hsub : (J \ interior J).indicator f ⁻¹' V ⊆ J \ interior J := by
        intro x hx
        by_contra hnot
        simp [hnot, h0] at hx
      exact (hfin.subset hsub).measurableSet
  have hsum : J.indicator f = (interior J).indicator f + (J \ interior J).indicator f := by
    ext x
    by_cases hxJ : x ∈ J
    · by_cases hxI : x ∈ interior J
      · have hnot : x ∉ J \ interior J := fun h => h.2 hxI
        simp [hxJ, hxI, hnot]
      · have hmem : x ∈ J \ interior J := ⟨hxJ, hxI⟩
        simp [hxJ, hxI, hmem]
    · have hxI : x ∉ interior J := fun h => hxJ (interior_subset h)
      have hnot : x ∉ J \ interior J := fun h => hxJ h.1
      simp [hxJ, hxI, hnot]
  rw [hsum]
  exact hmeas_int.add hmeas_bd

end Measurability

section MomentOrthogonality

/-- Weighted integrability `(1 + W^2) |f(W)| ∈ L^1(P)` implies integrability of `f(W)`, `W f(W)`,
and `W^2 f(W)` whenever `f` is convex on `J` and `W ∈ J` a.e. (`lem:convex-orthogonality`). -/
theorem integrable_moments_of_convexOn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    {W : Ω → ℝ} (hWm : AEMeasurable W P) (hWJ : ∀ᵐ ω ∂P, W ω ∈ J)
    (hint : Integrable (fun ω => (1 + W ω ^ 2) * |f (W ω)|) P) :
    Integrable (fun ω => f (W ω)) P ∧
      Integrable (fun ω => W ω * f (W ω)) P ∧
      Integrable (fun ω => W ω ^ 2 * f (W ω)) P := by
  have hfW_ae : (fun ω => (J.indicator f) (W ω)) =ᵐ[P] (fun ω => f (W ω)) := by
    filter_upwards [hWJ] with ω hω
    exact indicator_of_mem hω f
  have hfWm : AEStronglyMeasurable (fun ω => f (W ω)) P :=
    ((measurable_indicator_of_convexOn_real hf).comp_aemeasurable hWm).aestronglyMeasurable.congr
      hfW_ae
  have h0 : Integrable (fun ω => f (W ω)) P := by
    refine hint.mono' hfWm (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    have : 1 ≤ 1 + W ω ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    nlinarith [abs_nonneg (f (W ω))]
  have h1 : Integrable (fun ω => W ω * f (W ω)) P := by
    refine hint.mono' (hWm.aestronglyMeasurable.mul hfWm) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have habs : |W ω| ≤ 1 + W ω ^ 2 := by
      have : 0 ≤ (|W ω| - 1 / 2) ^ 2 := sq_nonneg _
      have hsq : |W ω| ^ 2 = W ω ^ 2 := sq_abs (W ω)
      linarith
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have h2 : Integrable (fun ω => W ω ^ 2 * f (W ω)) P := by
    refine hint.mono' ((hWm.pow_const 2).aestronglyMeasurable.mul hfWm) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have : W ω ^ 2 ≤ 1 + W ω ^ 2 := le_add_of_nonneg_left zero_le_one
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  exact ⟨h0, h1, h2⟩

/-- If `g` is integrable with `∫ g = 0` and is not a.e. zero, then `{g < 0}` and `{0 < g}` both
have nonzero measure (so `g` cannot have a constant sign a.e.). -/
private theorem not_ae_nonneg_and_not_ae_nonpos_of_integral_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : Ω → ℝ}
    (hg : Integrable g P) (h0 : ∫ ω, g ω ∂P = 0) (hne : ¬ ∀ᵐ ω ∂P, g ω = 0) :
    (¬ ∀ᵐ ω ∂P, 0 ≤ g ω) ∧ (¬ ∀ᵐ ω ∂P, g ω ≤ 0) := by
  constructor
  · intro hnn
    exact hne ((integral_eq_zero_iff_of_nonneg_ae hnn hg).mp h0)
  · intro hnp
    have hnn : ∀ᵐ ω ∂P, 0 ≤ -g ω := hnp.mono fun _ h => neg_nonneg.mpr h
    have hneg0 : ∫ ω, -g ω ∂P = 0 := by rw [integral_neg, h0, neg_zero]
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hg.neg).mp hneg0
    exact hne (hae.mono fun _ h => neg_eq_zero.mp h)

/-- Helper: if `f` is convex on `J`, `W ∈ J` a.e., `∫ f(W) = ∫ W f(W) = 0`, and `f(W)` is not
a.e. zero, then the strict negative sublevel set `{x ∈ J | f x < 0}` is bounded below. -/
private theorem bddBelow_negSublevel_of_convexOn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    {W : Ω → ℝ} (hWJ : ∀ᵐ ω ∂P, W ω ∈ J)
    (hf_int : Integrable (fun ω => f (W ω)) P)
    (hWf_int : Integrable (fun ω => W ω * f (W ω)) P)
    (h0 : ∫ ω, f (W ω) ∂P = 0)
    (h1 : ∫ ω, W ω * f (W ω) ∂P = 0)
    (hne : ¬ ∀ᵐ ω ∂P, f (W ω) = 0) :
    BddBelow {x ∈ J | f x < 0} := by
  obtain ⟨hnot_nn, hnot_np⟩ := not_ae_nonneg_and_not_ae_nonpos_of_integral_zero hf_int h0 hne
  let I : Set ℝ := {x ∈ J | f x < 0}
  let Pos : Set ℝ := {x ∈ J | 0 < f x}
  have hI_ne : I.Nonempty := by
    by_contra hI_emp
    apply hnot_nn
    filter_upwards [hWJ] with ω hω
    exact not_lt.mp fun hlt => hI_emp ⟨W ω, hω, hlt⟩
  have hPos_ne : Pos.Nonempty := by
    by_contra hP_emp
    apply hnot_np
    filter_upwards [hWJ] with ω hω
    exact not_lt.mp fun hgt => hP_emp ⟨W ω, hω, hgt⟩
  by_contra h_unbdd
  -- Every negative point lies strictly to the left of every positive point if `I` has no lower bound.
  have hsep : ∀ y ∈ I, ∀ z ∈ Pos, y ≤ z := by
    intro y hy z hz
    by_contra hzy
    have hzy' : z < y := not_le.mp hzy
    have hex : ∃ x ∈ I, x < z := by
      by_contra hno
      exact h_unbdd ⟨z, fun x hx => not_lt.mp fun hlt => hno ⟨x, hx, hlt⟩⟩
    obtain ⟨x, hxI, hxz⟩ := hex
    -- `z` is a convex combination of `x < z < y` with `f x < 0` and `f y < 0`.
    let t : ℝ := (z - x) / (y - x)
    have hyx : 0 < y - x := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hyx
    have ht1 : 0 < 1 - t := by
      have : 1 - t = (y - z) / (y - x) := by dsimp [t]; field_simp [hyx.ne']; ring
      rw [this]
      exact div_pos (by linarith) hyx
    have hcomb : (1 - t) * x + t * y = z := by
      dsimp [t]; field_simp [hyx.ne']; ring
    have hfz := hf.2 hxI.1 hy.1 ht1.le ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, hcomb] at hfz
    have hneg : (1 - t) * f x + t * f y < 0 := by
      nlinarith [hxI.2, hy.2]
    linarith [hz.2]
  obtain ⟨y₀, hy₀⟩ := hI_ne
  have hPos_bdd : BddBelow Pos := ⟨y₀, fun z hz => hsep y₀ hy₀ z hz⟩
  let c : ℝ := sInf Pos
  have hsign : ∀ x ∈ J, 0 ≤ (x - c) * f x := by
    intro x hxJ
    rcases lt_trichotomy (f x) 0 with hfx | hfx | hfx
    · have hxc : x ≤ c := le_csInf hPos_ne fun z hz => hsep x ⟨hxJ, hfx⟩ z hz
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxc) hfx.le
    · simp [hfx]
    · have hcx : c ≤ x := csInf_le hPos_bdd ⟨hxJ, hfx⟩
      exact mul_nonneg (sub_nonneg.mpr hcx) hfx.le
  have hlin_int : Integrable (fun ω => (W ω - c) * f (W ω)) P := by
    have heq : (fun ω => (W ω - c) * f (W ω)) = (fun ω => W ω * f (W ω) - c * f (W ω)) := by
      funext ω; ring
    rw [heq]
    exact hWf_int.sub (hf_int.const_mul c)
  have hlin_zero : ∫ ω, (W ω - c) * f (W ω) ∂P = 0 := by
    have heq : (fun ω => (W ω - c) * f (W ω)) = (fun ω => W ω * f (W ω) - c * f (W ω)) := by
      funext ω; ring
    rw [heq, integral_sub hWf_int (hf_int.const_mul c), integral_const_mul, h1, h0]
    ring
  have hae_sign : ∀ᵐ ω ∂P, 0 ≤ (W ω - c) * f (W ω) := hWJ.mono fun ω hω => hsign (W ω) hω
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hae_sign hlin_int).mp hlin_zero
  rcases le_or_gt 0 (f c) with hfc | hfc
  · apply hnot_nn
    filter_upwards [hae_zero] with ω hω
    rcases mul_eq_zero.mp hω with hWc | hf0
    · rw [sub_eq_zero.mp hWc]; exact hfc
    · rw [hf0]
  · apply hnot_np
    filter_upwards [hae_zero] with ω hω
    rcases mul_eq_zero.mp hω with hWc | hf0
    · rw [sub_eq_zero.mp hWc]; exact hfc.le
    · rw [hf0]

/-- Strict positivity core of `lem:convex-orthogonality`: if `f(W)` is not almost surely zero, then
`0 < ∫ W^2 f(W) ∂P`. -/
private theorem integral_sq_mul_pos_of_not_ae_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Set ℝ} (_hJ : Convex ℝ J) {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    {W : Ω → ℝ} (hWm : AEMeasurable W P) (hWJ : ∀ᵐ ω ∂P, W ω ∈ J)
    (hint : Integrable (fun ω => (1 + W ω ^ 2) * |f (W ω)|) P)
    (h0 : ∫ ω, f (W ω) ∂P = 0)
    (h1 : ∫ ω, W ω * f (W ω) ∂P = 0)
    (hne : ¬ ∀ᵐ ω ∂P, f (W ω) = 0) :
    0 < ∫ ω, W ω ^ 2 * f (W ω) ∂P := by
  obtain ⟨hf_int, hWf_int, hW2f_int⟩ := integrable_moments_of_convexOn hf hWm hWJ hint
  obtain ⟨hnot_nn, hnot_np⟩ := not_ae_nonneg_and_not_ae_nonpos_of_integral_zero hf_int h0 hne
  let I : Set ℝ := {x ∈ J | f x < 0}
  have hI_low : BddBelow I := bddBelow_negSublevel_of_convexOn hf hWJ hf_int hWf_int h0 h1 hne
  -- Apply the same lower-bound lemma to the reflected interval and variable `-W` to get `BddAbove I`.
  have hI_high : BddAbove I := by
    let J' : Set ℝ := (fun x : ℝ => -x) ⁻¹' J
    let f' : ℝ → ℝ := fun x => f (-x)
    have hf' : ConvexOn ℝ J' f' := hf.comp_linearMap (-LinearMap.id)
    have hW'J : ∀ᵐ ω ∂P, -W ω ∈ J' := hWJ.mono fun _ h => by simpa [J'] using h
    have hf'_int : Integrable (fun ω => f' (-W ω)) P := by simpa [f'] using hf_int
    have hW'f_int : Integrable (fun ω => (-W ω) * f' (-W ω)) P := by
      have heq : (fun ω => (-W ω) * f' (-W ω)) = (fun ω => -(W ω * f (W ω))) := by
        funext ω; simp [f']
      rw [heq]; exact hWf_int.neg
    have h0' : ∫ ω, f' (-W ω) ∂P = 0 := by simpa [f'] using h0
    have h1' : ∫ ω, (-W ω) * f' (-W ω) ∂P = 0 := by
      have heq : (fun ω => (-W ω) * f' (-W ω)) = (fun ω => -(W ω * f (W ω))) := by
        funext ω; simp [f']
      rw [heq, integral_neg, h1, neg_zero]
    have hne' : ¬ ∀ᵐ ω ∂P, f' (-W ω) = 0 := by simpa [f'] using hne
    obtain ⟨B, hB⟩ := bddBelow_negSublevel_of_convexOn hf' hW'J hf'_int hW'f_int h0' h1' hne'
    refine ⟨-B, fun x hx => ?_⟩
    have : B ≤ -x := hB ⟨by simpa [J'] using hx.1, by simpa [f'] using hx.2⟩
    linarith
  -- Both `I` and `{x ∈ J | 0 < f x}` are nonempty, and convexity produces two distinct points in `I`.
  obtain ⟨x_neg, hx_neg⟩ : I.Nonempty := by
    by_contra hI_emp
    apply hnot_nn
    filter_upwards [hWJ] with ω hω
    exact not_lt.mp fun hlt => hI_emp ⟨W ω, hω, hlt⟩
  obtain ⟨x_pos, hx_posJ, hx_pos⟩ : ∃ x ∈ J, 0 < f x := by
    by_contra hP_emp
    apply hnot_np
    filter_upwards [hWJ] with ω hω
    exact not_lt.mp fun hgt => hP_emp ⟨W ω, hω, hgt⟩
  let a : ℝ := sInf I
  let b : ℝ := sSup I
  have hab : a < b := by
    have hne_pts : x_neg ≠ x_pos := fun h => by linarith [hx_neg.2, h ▸ hx_pos]
    let t : ℝ := (-f x_neg) / (2 * (f x_pos - f x_neg))
    have hdiff : 0 < f x_pos - f x_neg := by linarith [hx_neg.2]
    have ht0 : 0 < t := div_pos (by linarith [hx_neg.2]) (by positivity)
    have ht1 : t < 1 := (div_lt_one (by positivity)).mpr (by linarith [hx_neg.2, hx_pos])
    have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    let xt : ℝ := (1 - t) * x_neg + t * x_pos
    have hxtJ : xt ∈ J := hf.1 hx_neg.1 hx_posJ ht1' ht0.le (sub_add_cancel 1 t)
    have hfxt : f xt < 0 := by
      have hconv := hf.2 hx_neg.1 hx_posJ ht1' ht0.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconv
      change f xt ≤ (1 - t) * f x_neg + t * f x_pos at hconv
      have hval : (1 - t) * f x_neg + t * f x_pos = f x_neg / 2 := by
        dsimp [t]; field_simp [hdiff.ne']; ring
      linarith [hx_neg.2]
    have hxtI : xt ∈ I := ⟨hxtJ, hfxt⟩
    have hxt_ne : xt ≠ x_neg := by
      intro h
      have : t * (x_pos - x_neg) = 0 := by dsimp [xt] at h; linarith
      rcases mul_eq_zero.mp this with ht | hsub
      · linarith
      · exact hne_pts (sub_eq_zero.mp hsub).symm
    rcases lt_or_gt_of_ne hxt_ne with hlt | hgt
    · exact (csInf_le hI_low hxtI).trans_lt (hlt.trans_le (le_csSup hI_high hx_neg))
    · exact (csInf_le hI_low hx_neg).trans_lt (hgt.trans_le (le_csSup hI_high hxtI))
  -- Convexity of `I` ensures `(x - a) * (x - b) * f x ≥ 0` on `J`.
  have hI_ord : OrdConnected I := by
    refine ⟨fun u hu v hv z hz => ⟨(convex_iff_ordConnected.mp hf.1).out hu.1 hv.1 hz, ?_⟩⟩
    rcases eq_or_lt_of_le hz.1 with rfl | huz
    · exact hu.2
    · rcases eq_or_lt_of_le hz.2 with rfl | hzv
      · exact hv.2
      · have hvu : 0 < v - u := by linarith
        let s : ℝ := (z - u) / (v - u)
        have hs0 : 0 < s := div_pos (by linarith) hvu
        have hs1 : 0 < 1 - s := by
          have : 1 - s = (v - z) / (v - u) := by dsimp [s]; field_simp [hvu.ne']; ring
          rw [this]; exact div_pos (by linarith) hvu
        have hcomb : (1 - s) * u + s * v = z := by
          dsimp [s]; field_simp [hvu.ne']; ring
        have hfz := hf.2 hu.1 hv.1 hs1.le hs0.le (sub_add_cancel 1 s)
        simp only [smul_eq_mul, hcomb] at hfz
        nlinarith [hu.2, hv.2]
  have hprod_nonneg : ∀ x ∈ J, 0 ≤ (x - a) * (x - b) * f x := by
    intro x hxJ
    rcases lt_trichotomy (f x) 0 with hfx | hfx | hfx
    · have hax : a ≤ x := csInf_le hI_low ⟨hxJ, hfx⟩
      have hxb : x ≤ b := le_csSup hI_high ⟨hxJ, hfx⟩
      have h12 : (x - a) * (x - b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hax) (sub_nonpos.mpr hxb)
      exact mul_nonneg_of_nonpos_of_nonpos h12 hfx.le
    · simp [hfx]
    · by_cases hax : x ≤ a
      · have hxb : x ≤ b := hax.trans hab.le
        have h12 : 0 ≤ (x - a) * (x - b) :=
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hax) (sub_nonpos.mpr hxb)
        exact mul_nonneg h12 hfx.le
      · have hax' : a < x := not_le.mp hax
        have hbx : b ≤ x := by
          by_contra hxb
          have hxb' : x < b := not_le.mp hxb
          obtain ⟨u, huI, hux⟩ := exists_lt_of_csInf_lt ⟨x_neg, hx_neg⟩ hax'
          obtain ⟨v, hvI, hxv⟩ := exists_lt_of_lt_csSup ⟨x_neg, hx_neg⟩ hxb'
          have hxI : x ∈ I := hI_ord.out huI hvI ⟨hux.le, hxv.le⟩
          linarith [hxI.2]
        have h12 : 0 ≤ (x - a) * (x - b) :=
          mul_nonneg (sub_nonneg.mpr hax'.le) (sub_nonneg.mpr hbx)
        exact mul_nonneg h12 hfx.le
  let g : Ω → ℝ := fun ω => (W ω - a) * (W ω - b) * f (W ω)
  have hg_eq : ∀ ω, g ω = (W ω ^ 2 * f (W ω) - (a + b) * (W ω * f (W ω))) + (a * b) * f (W ω) := by
    intro ω; dsimp [g]; ring
  have hdiff_int : Integrable (fun ω => W ω ^ 2 * f (W ω) - (a + b) * (W ω * f (W ω))) P :=
    hW2f_int.sub (hWf_int.const_mul (a + b))
  have hg_int : Integrable g P := by
    have : g = fun ω => (W ω ^ 2 * f (W ω) - (a + b) * (W ω * f (W ω))) + (a * b) * f (W ω) :=
      funext hg_eq
    rw [this]
    exact hdiff_int.add (hf_int.const_mul (a * b))
  have hg_integral : ∫ ω, g ω ∂P = ∫ ω, W ω ^ 2 * f (W ω) ∂P := by
    simp_rw [hg_eq]
    rw [integral_add hdiff_int (hf_int.const_mul (a * b)),
      integral_sub hW2f_int (hWf_int.const_mul (a + b)), integral_const_mul, integral_const_mul,
      h1, h0]
    ring
  have hg_ae_nn : ∀ᵐ ω ∂P, 0 ≤ g ω := hWJ.mono fun ω hω => hprod_nonneg (W ω) hω
  have hge : 0 ≤ ∫ ω, W ω ^ 2 * f (W ω) ∂P := by
    rw [← hg_integral]
    exact integral_nonneg_of_ae hg_ae_nn
  rcases eq_or_lt_of_le hge with heq0 | hgt
  · exfalso
    have hg_zero : ∫ ω, g ω ∂P = 0 := hg_integral.trans heq0.symm
    have hg_ae_zero := (integral_eq_zero_iff_of_nonneg_ae hg_ae_nn hg_int).mp hg_zero
    -- Outside `{a, b}`, `f(W) = 0` a.e.
    have h_three : ∀ᵐ ω ∂P, W ω = a ∨ W ω = b ∨ f (W ω) = 0 := by
      filter_upwards [hg_ae_zero] with ω hω
      dsimp [g] at hω
      rcases mul_eq_zero.mp hω with hab0 | hf0
      · rcases mul_eq_zero.mp hab0 with ha0 | hb0
        · exact Or.inl (sub_eq_zero.mp ha0)
        · exact Or.inr (Or.inl (sub_eq_zero.mp hb0))
      · exact Or.inr (Or.inr hf0)
    -- Eliminate possible atom at `a` using `∫ (W - b) f(W) = 0`.
    have hWb_int : Integrable (fun ω => (W ω - b) * f (W ω)) P := by
      have : (fun ω => (W ω - b) * f (W ω)) = fun ω => W ω * f (W ω) - b * f (W ω) := by
        funext ω; ring
      rw [this]; exact hWf_int.sub (hf_int.const_mul b)
    have hWb_zero : ∫ ω, (W ω - b) * f (W ω) ∂P = 0 := by
      have : (fun ω => (W ω - b) * f (W ω)) = fun ω => W ω * f (W ω) - b * f (W ω) := by
        funext ω; ring
      rw [this, integral_sub hWf_int (hf_int.const_mul b), integral_const_mul, h1, h0]; ring
    have hWb_ae : ∀ᵐ ω ∂P, (W ω - b) * f (W ω) = 0 := by
      rcases le_or_gt 0 ((a - b) * f a) with hsign_a | hsign_a
      · have hnn : ∀ᵐ ω ∂P, 0 ≤ (W ω - b) * f (W ω) := by
          filter_upwards [h_three] with ω hω
          rcases hω with hWa | hWb | hf0
          · rw [hWa]; exact hsign_a
          · simp [hWb]
          · simp [hf0]
        exact (integral_eq_zero_iff_of_nonneg_ae hnn hWb_int).mp hWb_zero
      · have hnn : ∀ᵐ ω ∂P, 0 ≤ -((W ω - b) * f (W ω)) := by
          filter_upwards [h_three] with ω hω
          rcases hω with hWa | hWb | hf0
          · rw [hWa]; linarith
          · simp [hWb]
          · simp [hf0]
        have hneg0 : ∫ ω, -((W ω - b) * f (W ω)) ∂P = 0 := by
          rw [integral_neg, hWb_zero, neg_zero]
        exact ((integral_eq_zero_iff_of_nonneg_ae hnn hWb_int.neg).mp hneg0).mono
          fun _ h => neg_eq_zero.mp h
    have h_two : ∀ᵐ ω ∂P, W ω = b ∨ f (W ω) = 0 := by
      filter_upwards [h_three, hWb_ae] with ω hω hWb
      rcases hω with hWa | hWb' | hf0
      · rw [hWa] at hWb
        have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab.ne
        exact Or.inr (by rw [hWa]; exact (mul_eq_zero.mp hWb).resolve_left hab_ne)
      · exact Or.inl hWb'
      · exact Or.inr hf0
    -- Eliminate possible atom at `b` using `∫ (W - a) f(W) = 0`.
    have hWa_int : Integrable (fun ω => (W ω - a) * f (W ω)) P := by
      have : (fun ω => (W ω - a) * f (W ω)) = fun ω => W ω * f (W ω) - a * f (W ω) := by
        funext ω; ring
      rw [this]; exact hWf_int.sub (hf_int.const_mul a)
    have hWa_zero : ∫ ω, (W ω - a) * f (W ω) ∂P = 0 := by
      have : (fun ω => (W ω - a) * f (W ω)) = fun ω => W ω * f (W ω) - a * f (W ω) := by
        funext ω; ring
      rw [this, integral_sub hWf_int (hf_int.const_mul a), integral_const_mul, h1, h0]; ring
    have hWa_ae : ∀ᵐ ω ∂P, (W ω - a) * f (W ω) = 0 := by
      rcases le_or_gt 0 ((b - a) * f b) with hsign_b | hsign_b
      · have hnn : ∀ᵐ ω ∂P, 0 ≤ (W ω - a) * f (W ω) := by
          filter_upwards [h_two] with ω hω
          rcases hω with hWb | hf0
          · rw [hWb]; exact hsign_b
          · simp [hf0]
        exact (integral_eq_zero_iff_of_nonneg_ae hnn hWa_int).mp hWa_zero
      · have hnn : ∀ᵐ ω ∂P, 0 ≤ -((W ω - a) * f (W ω)) := by
          filter_upwards [h_two] with ω hω
          rcases hω with hWb | hf0
          · rw [hWb]; linarith
          · simp [hf0]
        have hneg0 : ∫ ω, -((W ω - a) * f (W ω)) ∂P = 0 := by
          rw [integral_neg, hWa_zero, neg_zero]
        exact ((integral_eq_zero_iff_of_nonneg_ae hnn hWa_int.neg).mp hneg0).mono
          fun _ h => neg_eq_zero.mp h
    apply hne
    filter_upwards [h_two, hWa_ae] with ω hω hWa
    rcases hω with hWb | hf0
    · rw [hWb] at hWa ⊢
      have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      exact (mul_eq_zero.mp hWa).resolve_left hba_ne
    · exact hf0
  · exact hgt

/-- Nonnegativity half of Lemma `lem:convex-orthogonality`: if `W` takes values a.e. in a real
interval `J`, `f` is convex on `J`, `(1 + W^2) |f(W)|` is integrable, and
`𝔼[f(W)] = 𝔼[W f(W)] = 0`, then `0 ≤ 𝔼[W^2 f(W)]`. -/
theorem integral_sq_mul_nonneg_of_convexOn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    {W : Ω → ℝ} (hWm : AEMeasurable W P) (hWJ : ∀ᵐ ω ∂P, W ω ∈ J)
    (hint : Integrable (fun ω => (1 + W ω ^ 2) * |f (W ω)|) P)
    (h0 : ∫ ω, f (W ω) ∂P = 0)
    (h1 : ∫ ω, W ω * f (W ω) ∂P = 0) :
    0 ≤ ∫ ω, W ω ^ 2 * f (W ω) ∂P := by
  by_cases hne : ∀ᵐ ω ∂P, f (W ω) = 0
  · have hzero : ∫ ω, W ω ^ 2 * f (W ω) ∂P = 0 := by
      refine integral_eq_zero_of_ae (hne.mono fun ω h => ?_)
      simp [h]
    exact hzero.ge
  · exact (integral_sq_mul_pos_of_not_ae_zero hJ hf hWm hWJ hint h0 h1 hne).le

/-- Equality characterization in Lemma `lem:convex-orthogonality`: under the convex moment
orthogonality hypotheses, `𝔼[W^2 f(W)] = 0` holds if and only if `f(W) = 0` almost surely
(including atomic distributions with possible atoms at the sign-change endpoints). -/
theorem integral_sq_mul_eq_zero_iff_of_convexOn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    {W : Ω → ℝ} (hWm : AEMeasurable W P) (hWJ : ∀ᵐ ω ∂P, W ω ∈ J)
    (hint : Integrable (fun ω => (1 + W ω ^ 2) * |f (W ω)|) P)
    (h0 : ∫ ω, f (W ω) ∂P = 0)
    (h1 : ∫ ω, W ω * f (W ω) ∂P = 0) :
    ∫ ω, W ω ^ 2 * f (W ω) ∂P = 0 ↔ ∀ᵐ ω ∂P, f (W ω) = 0 := by
  constructor
  · intro heq
    by_contra hne
    exact (integral_sq_mul_pos_of_not_ae_zero hJ hf hWm hWJ hint h0 h1 hne).ne' heq
  · intro hae
    exact integral_eq_zero_of_ae (hae.mono fun ω h => by simp [h])

/-- Complete statement of Lemma `lem:convex-orthogonality` combining nonnegativity of
`𝔼[W^2 f(W)]` and the almost-sure zero equality characterization. -/
theorem convex_moment_orthogonality
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    {W : Ω → ℝ} (hWm : AEMeasurable W P) (hWJ : ∀ᵐ ω ∂P, W ω ∈ J)
    (hint : Integrable (fun ω => (1 + W ω ^ 2) * |f (W ω)|) P)
    (h0 : ∫ ω, f (W ω) ∂P = 0)
    (h1 : ∫ ω, W ω * f (W ω) ∂P = 0) :
    0 ≤ ∫ ω, W ω ^ 2 * f (W ω) ∂P ∧
      (∫ ω, W ω ^ 2 * f (W ω) ∂P = 0 ↔ ∀ᵐ ω ∂P, f (W ω) = 0) :=
  ⟨integral_sq_mul_nonneg_of_convexOn hJ hf hWm hWJ hint h0 h1,
    integral_sq_mul_eq_zero_iff_of_convexOn hJ hf hWm hWJ hint h0 h1⟩

/-- Direct scalar specialization of `lem:convex-orthogonality` to a real measure `η : Measure ℝ`
supported a.e. on a convex set `J ⊆ ℝ`. -/
theorem convex_moment_orthogonality_id
    {η : Measure ℝ} {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ} (hf : ConvexOn ℝ J f)
    (hηJ : ∀ᵐ x ∂η, x ∈ J)
    (hint : Integrable (fun x => (1 + x ^ 2) * |f x|) η)
    (h0 : ∫ x, f x ∂η = 0)
    (h1 : ∫ x, x * f x ∂η = 0) :
    0 ≤ ∫ x, x ^ 2 * f x ∂η ∧
      (∫ x, x ^ 2 * f x ∂η = 0 ↔ ∀ᵐ x ∂η, f x = 0) :=
  convex_moment_orthogonality hJ hf aemeasurable_id hηJ hint h0 h1

end MomentOrthogonality

end LatticeGrowth
