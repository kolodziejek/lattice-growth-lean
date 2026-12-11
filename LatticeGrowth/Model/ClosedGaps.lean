module

public import LatticeGrowth.Model.RegularVersion

/-! # Closedness of the attainable gaps under a Lipschitz update -/

public section

open MeasureTheory Set
open scoped NNReal

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} {D : ConditionalUpdate μ ν}

/-- A single Lipschitz conditional-quantile slice makes the set of attainable
gaps closed (`rem:closed-gap-support`). The two support constraints extend to
limits through any continuous extension of this slice. -/
theorem isClosed_gapSet_of_lipschitz {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {K : ℝ≥0}
    (h : LipschitzOnWith K (D.theta u) (gapSet μ.support ν.support)) :
    IsClosed (gapSet μ.support ν.support) := by
  obtain ⟨g, hg, he⟩ := h.extend_real
  have eq : gapSet μ.support ν.support =
      g ⁻¹' μ.support ∩ (fun v => g v - v) ⁻¹' ν.support := by
    ext v
    constructor
    · intro hv
      have hs : D.theta u v ∈ μ.support ∧ D.theta u v - v ∈ ν.support :=
        D.pair_mem_supports hu hv
      simpa only [mem_inter_iff, mem_preimage, ← he hv] using hs
    · rintro ⟨hx, hy⟩
      rw [gapSet_eq_image_sub]
      exact ⟨(g v, g v - v), ⟨hx,hy⟩, by simp⟩
  rw [eq]
  exact (μ.isClosed_support.preimage hg.continuous).inter
    (ν.isClosed_support.preimage (hg.continuous.sub continuous_id))

/-- Assumption M identifies the attainable gaps with a closed set, even when
the difference of the two boundary supports is unbounded on both sides. -/
theorem MonotoneOnGaps.isClosed_gapSet (hD : D.MonotoneOnGaps) :
    IsClosed (gapSet μ.support ν.support) :=
  isClosed_gapSet_of_lipschitz (u := 1/2) (by constructor <;> norm_num)
    (hD.lipschitzOnWith (u := 1/2) (by constructor <;> norm_num))

/-- Under M, every point of the topological gap support is attained by actual
boundary increments (`rem:closed-gap-support`). -/
theorem MonotoneOnGaps.gapSet_eq_support [SFinite ν] (hD : D.MonotoneOnGaps) :
    gapSet μ.support ν.support = (gapLaw μ ν).support :=
  hD.isClosed_gapSet.closure_eq.symm.trans (closure_gapSet_eq_support_gapLaw μ ν)

end LatticeGrowth.ConditionalUpdate
