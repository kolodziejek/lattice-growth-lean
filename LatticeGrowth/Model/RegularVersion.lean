module

public import LatticeGrowth.Model.Update
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Uniqueness of regular conditional-quantile versions -/

public section

open Set MeasureTheory

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} {D E : ConditionalUpdate μ ν}

/-- Assumption `M`: on each admissible pair of gaps the selected quantile is nondecreasing
and its increment is bounded by the gap increment. -/
@[expose] def MonotoneOnGaps (D : ConditionalUpdate μ ν) : Prop :=
  ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ gapSet μ.support ν.support, ∀ w ∈ gapSet μ.support ν.support,
    v < w → 0 ≤ D.theta u w - D.theta u v ∧ D.theta u w - D.theta u v ≤ w - v

/-- Each slice of a version satisfying `M` is 1-Lipschitz on the attainable gaps. -/
theorem MonotoneOnGaps.lipschitzOnWith (hD : D.MonotoneOnGaps) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : LipschitzOnWith 1 (D.theta u) (gapSet μ.support ν.support) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro v hv w hw
  simp only [one_mul, NNReal.coe_one, Real.dist_eq]
  rcases lt_trichotomy v w with h | rfl | h
  · obtain ⟨hn, hb⟩ := hD u hu v hv w hw h
    simpa [abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hn)), abs_of_nonpos (sub_nonpos.mpr h.le)]
      using hb
  · simp
  · obtain ⟨hn, hb⟩ := hD u hu w hw v hv h
    simpa [abs_of_nonneg hn, abs_of_nonneg (sub_nonneg.mpr h.le)] using hb

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- At every interior level, any two versions satisfying `M` agree even on null fibers. -/
theorem theta_eqOn_of_monotoneOnGaps (hD : D.MonotoneOnGaps) (hE : E.MonotoneOnGaps)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    EqOn (D.theta u) (E.theta u) (gapSet μ.support ν.support) :=
  D.theta_eqOn_of_continuousOn E u (hD.lipschitzOnWith hu).continuousOn
    (hE.lipschitzOnWith hu).continuousOn

/-- The same admissible boundary values and uniform levels produce exactly the same
deterministic height field under any two versions satisfying `M`. -/
theorem height_eq_of_monotoneOnGaps (hD : D.MonotoneOnGaps) (hE : E.MonotoneOnGaps)
    (bottom left : ℕ → ℝ) (U : ℕ → ℕ → ℝ) (hb : ∀ i, bottom i ∈ μ.support)
    (hl : ∀ j, left j ∈ ν.support) (hU : ∀ i j, U i j ∈ Ioo (0 : ℝ) 1) :
    height bottom left (fun i j => D.theta (U i j)) =
      height bottom left (fun i j => E.theta (U i j)) := by
  apply height_eq_of_rule_eq_on bottom left _ _ hb hl (D.preservesEdges U hU)
  intro i j x y hx hy
  apply theta_eqOn_of_monotoneOnGaps hD hE (hU i j)
  rw [gapSet_eq_image_sub]
  exact ⟨(x,y), ⟨hx,hy⟩, rfl⟩

end LatticeGrowth.ConditionalUpdate
