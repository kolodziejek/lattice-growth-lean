module

public import LatticeGrowth.Analysis.EndpointSlope
public import LatticeGrowth.Analysis.GapInterpolation
public import LatticeGrowth.Model.ClosedGaps
public import Mathlib.Topology.UnitInterval

/-! # The measurable upper Dini routing rule of the chosen conditional update -/

public section

open Set MeasureTheory
open scoped unitInterval

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} {D E : ConditionalUpdate μ ν}
local notation "S" => gapSet μ.support ν.support

/-- The gap interpolant of the chosen quantile in `def:upper-differential`.
The constant continuations on exterior rays make it a function on all reals. -/
@[expose] noncomputable def interpolatedTheta (D : ConditionalUpdate μ ν) (u : ℝ) : ℝ → ℝ :=
  gapInterpolate S (D.theta u)

@[simp] theorem interpolatedTheta_eq (D : ConditionalUpdate μ ν) (u : ℝ) {v : ℝ} (hv : v ∈ S) :
    D.interpolatedTheta u v = D.theta u v := gapInterpolate_eq_of_mem _ hv

private theorem theta_regularity (hD : D.MonotoneOnGaps) (u : ℝ) :
    MonotoneOn (D.theta u) S ∧ LipschitzOnWith 1 (D.theta u) S := by
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · refine ⟨?_, hD.lipschitzOnWith hu⟩
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | h
    · exact le_rfl
    · exact sub_nonneg.mp (hD u hu x hx y hy h).1
  · have hz : D.theta u = fun _ => 0 :=
      funext fun v => lowerQuantile_of_notMem (D.kernel v) hu
    rw [hz]
    exact ⟨fun _ _ _ _ _ => le_rfl, (LipschitzWith.const 0).weaken (by simp) |>.lipschitzOnWith⟩

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem nonempty_gaps : (gapSet μ.support ν.support).Nonempty := by
  obtain ⟨x, hx⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨y, hy⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  rw [gapSet_eq_image_sub]
  exact ⟨x-y, (x,y), ⟨hx,hy⟩, rfl⟩

theorem MonotoneOnGaps.interpolatedTheta_regular (hD : D.MonotoneOnGaps) (u : ℝ) :
    Monotone (D.interpolatedTheta u) ∧ LipschitzWith 1 (D.interpolatedTheta u) :=
  monotone_lipschitzWith_gapInterpolate hD.isClosed_gapSet nonempty_gaps
    (theta_regularity hD u).1 (theta_regularity hD u).2

theorem MonotoneOnGaps.measurable_interpolatedTheta (hD : D.MonotoneOnGaps) :
    Measurable (Function.uncurry D.interpolatedTheta) :=
  measurable_gapInterpolate hD.isClosed_gapSet nonempty_gaps D.theta
    (fun _ _ => D.measurable_theta.comp (measurable_id.prodMk measurable_const))
    (fun u => (theta_regularity hD u).2.continuousOn)

/-- The selected upper Dini derivative as a unit-interval-valued routing rule
(`eq:def-p`). Its side choice uses membership as the greatest attainable gap.
On an unbounded support this always selects right secants. -/
@[expose] noncomputable def diniRoute (D : ConditionalUpdate μ ν) (hD : D.MonotoneOnGaps)
    (z : ℝ × ℝ) : I :=
  ⟨upperDiniSlopeOn S (D.interpolatedTheta z.1) z.2,
    upperDiniSlopeOn_mem_Icc _ (hD.interpolatedTheta_regular _).1
      (hD.interpolatedTheta_regular _).2 _⟩

theorem measurable_diniRoute (hD : D.MonotoneOnGaps) : Measurable (D.diniRoute hD) :=
  (measurable_upperDiniSlopeOn S hD.measurable_interpolatedTheta
    (fun u => (hD.interpolatedTheta_regular u).1)
    (fun u => (hD.interpolatedTheta_regular u).2)).subtype_mk

theorem diniRoute_of_lt (hD : D.MonotoneOnGaps) (u : ℝ) {v w : ℝ} (hw : w ∈ S) (h : v < w) :
    (D.diniRoute hD (u,v)).val = rightDiniSlope (D.interpolatedTheta u) v :=
  upperDiniSlopeOn_of_lt _ hw h

theorem diniRoute_at_max (hD : D.MonotoneOnGaps) (u : ℝ) {v : ℝ} (hv : IsGreatest S v) :
    (D.diniRoute hD (u,v)).val = leftDiniSlope (D.interpolatedTheta u) v :=
  upperDiniSlopeOn_at_max _ hv

/-- Two genuine versions satisfying M give pointwise identical routing rules
(`eq:def-p`), including at exceptional attainable gaps and a finite maximum. -/
theorem diniRoute_eq_of_monotoneOnGaps (hD : D.MonotoneOnGaps) (hE : E.MonotoneOnGaps) :
    D.diniRoute hD = E.diniRoute hE := by
  funext z
  apply Subtype.ext
  apply congrArg (fun g => upperDiniSlopeOn S g z.2)
  apply gapInterpolate_congr hD.isClosed_gapSet nonempty_gaps
  by_cases hu : z.1 ∈ Ioo (0 : ℝ) 1
  · exact theta_eqOn_of_monotoneOnGaps hD hE hu
  · intro v _
    simp [theta, lowerQuantile_of_notMem _ hu]

end LatticeGrowth.ConditionalUpdate
