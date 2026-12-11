module

public import LatticeGrowth.Analysis.ConvexSecant
public import LatticeGrowth.Analysis.ConvexMonotonicity
public import LatticeGrowth.Analysis.UpdateSlope

/-! # Supporting slopes of the microscopic convex update -/

public section

open Set Filter MeasureTheory
open scoped Topology Classical

namespace LatticeGrowth

private theorem abs_slope_le_one {g : ℝ → ℝ} (hL : LipschitzWith 1 g) (x z : ℝ) :
    |slope g x z| ≤ 1 := by
  rcases eq_or_ne z x with rfl | hz
  · simp
  rw [slope_def_field, abs_div, div_le_one (abs_pos.mpr (sub_ne_zero.mpr hz))]
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hL.dist_le_mul z x

/-- The selected upper Dini slope of a convex, unit-Lipschitz function on its
interval of attainable gaps is an ordinary one-sided derivative and supports
the function throughout that interval (`lem:convex-supporting-slopes`). -/
theorem upperDiniSlopeOn_supports {S : Set ℝ} {g : ℝ → ℝ} (hc : ConvexOn ℝ S g)
    (hL : LipschitzWith 1 g) (hS : S.Nontrivial) {x : ℝ} (hx : x ∈ S) :
    let p := upperDiniSlopeOn S g x
    HasDerivWithinAt g p (if IsGreatest S x then Iio x else Ioi x) x ∧
      ∀ w ∈ S, g x + p * (w-x) ≤ g w := by
  classical
  by_cases hmax : IsGreatest S x
  · obtain ⟨y, hy, hne⟩ := hS.exists_ne x
    have hlt : y < x := lt_of_le_of_ne (hmax.2 hy) hne
    obtain ⟨p, hp, hs⟩ := exists_left_supporting_deriv hc hx hy hlt
      ⟨1, fun _ ⟨z, _, he⟩ => he ▸ (le_abs_self _).trans (abs_slope_le_one hL x z)⟩
    have ht : Tendsto (slope g x) (𝓝[<] x) (𝓝 p) := by
      simpa only [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self
        (show x ∉ Iio x from lt_irrefl _)] using hp
    have he : leftDiniSlope g x = p := by simpa only [leftDiniSlope, slope_fun_def_field] using ht.limsup_eq
    simpa only [upperDiniSlopeOn_at_max g hmax, ite_eq_left hmax, he] using And.intro hp hs
  · obtain ⟨y, hy, hlt⟩ : ∃ y ∈ S, x < y := by
      by_contra! h
      exact hmax ⟨hx, h⟩
    obtain ⟨p, hp, hs⟩ := exists_right_supporting_deriv hc hx hy hlt
      ⟨-1, fun _ ⟨z, _, he⟩ => he ▸ (abs_le.mp (abs_slope_le_one hL x z)).1⟩
    have ht : Tendsto (slope g x) (𝓝[>] x) (𝓝 p) := by
      simpa only [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self
        (show x ∉ Ioi x from lt_irrefl _)] using hp
    have he : rightDiniSlope g x = p := by simpa only [rightDiniSlope, slope_fun_def_field] using ht.limsup_eq
    simpa only [upperDiniSlopeOn_of_lt g hy hlt, ite_eq_right hmax, he] using And.intro hp hs

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ConditionalUpdate μ ν}
local notation "S" => gapSet μ.support ν.support

private theorem diniRoute_deriv_and_support (hM : D.MonotoneOnGaps) (hC : D.ConvexOnGaps)
    (hS : (gapSet μ.support ν.support).Nontrivial) {u v : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ S) :
    let p := (D.diniRoute hM (u,v)).val
    HasDerivWithinAt (D.interpolatedTheta u) p (if IsGreatest S v then Iio v else Ioi v) v ∧
      ∀ w ∈ S, D.theta u v + p * (w-v) ≤ D.theta u w := by
  have hc := (hC u hu).1.congr (fun w hw => (D.interpolatedTheta_eq u hw).symm)
  obtain ⟨hd,hs⟩ := upperDiniSlopeOn_supports hc (hM.interpolatedTheta_regular u).2 hS hv
  refine ⟨hd, fun w hw => ?_⟩
  simpa only [diniRoute, D.interpolatedTheta_eq u hv, D.interpolatedTheta_eq u hw] using hs w hw

/-- The selected Dini slope is the ordinary derivative from the manuscript's
chosen side, including the left derivative at a finite maximum
(`lem:convex-supporting-slopes`). -/
theorem hasDerivWithinAt_diniRoute (hC : D.ConvexOnGaps)
    (hS : (gapSet μ.support ν.support).Nontrivial) {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ S) :
    HasDerivWithinAt (D.interpolatedTheta u) (D.diniRoute hC.monotoneOnGaps (u,v)).val
      (if IsGreatest S v then Iio v else Ioi v) v :=
  (diniRoute_deriv_and_support hC.monotoneOnGaps hC hS hu hv).1

/-- The selected quantile itself has the specified ordinary one-sided derivative
at every attainable gap (`lem:convex-supporting-slopes`). Convexity ensures the
inward interval belongs to the gap set, where the interpolation equals the quantile. -/
theorem hasDerivWithinAt_theta (hC : D.ConvexOnGaps)
    (hS : (gapSet μ.support ν.support).Nontrivial) {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ S) :
    HasDerivWithinAt (D.theta u) (D.diniRoute hC.monotoneOnGaps (u,v)).val
      (if IsGreatest S v then Iio v else Ioi v) v := by
  apply (hasDerivWithinAt_diniRoute hC hS hu hv).congr_of_eventuallyEq _ (D.interpolatedTheta_eq u hv).symm
  have hc := convex_iff_ordConnected.mp (hC u hu).1.1
  by_cases h : IsGreatest S v
  · obtain ⟨y, hy, hne⟩ := hS.exists_ne v
    rw [ite_eq_left h]
    filter_upwards [Ioo_mem_nhdsLT (lt_of_le_of_ne (h.2 hy) hne)] with z hz
    exact (D.interpolatedTheta_eq u (hc.out hy hv ⟨hz.1.le, hz.2.le⟩)).symm
  · obtain ⟨y, hy, hlt⟩ : ∃ y ∈ S, v < y := by
      by_contra! hle
      exact h ⟨hv, hle⟩
    rw [ite_eq_right h]
    filter_upwards [Ioo_mem_nhdsGT hlt] with z hz
    exact (D.interpolatedTheta_eq u (hc.out hv hy ⟨hz.1.le, hz.2.le⟩)).symm

/-- The selected conditional quantile lies above the line with its upper Dini
slope at every attainable base point (`eq:path-supporting-inequality`). -/
theorem diniRoute_supporting (hC : D.ConvexOnGaps)
    (hS : (gapSet μ.support ν.support).Nontrivial) {u v w : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ S) (hw : w ∈ S) :
    D.theta u v + (D.diniRoute hC.monotoneOnGaps (u,v)).val * (w-v) ≤ D.theta u w :=
  (diniRoute_deriv_and_support hC.monotoneOnGaps hC hS hu hv).2 w hw

/-- Monotonicity of the selected slope on the whole gap set, including its
greatest point, as required for `prop:path-tilt-monotonicity`. -/
theorem diniRoute_monotoneOn (hC : D.ConvexOnGaps) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    MonotoneOn (fun v => D.diniRoute hC.monotoneOnGaps (u,v)) S := by
  intro v hv w hw h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · have hs : (gapSet μ.support ν.support).Nontrivial := ⟨v,hv,w,hw,h.ne⟩
    have h₁ := diniRoute_supporting hC hs hu hv hw
    have h₂ := diniRoute_supporting hC hs hu hw hv
    apply (le_of_mul_le_mul_right (a := w-v) _ (sub_pos.mpr h) :
      (D.diniRoute hC.monotoneOnGaps (u,v)).val ≤ (D.diniRoute hC.monotoneOnGaps (u,w)).val)
    linarith only [h₁, h₂]

end ConditionalUpdate
end LatticeGrowth
