module

public import LatticeGrowth.Probability.GapKernel

/-! # The attainable gaps and the support of the gap law -/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace LatticeGrowth

variable (μ ν : Measure ℝ)

/-- The gap lies in the actual difference of the two closed supports almost surely
(`subsec:theta-map`), even when that difference is not closed. -/
theorem gapSet_mem_ae_gapLaw : gapSet μ.support ν.support ∈ ae (gapLaw μ ν) := by
  rw [gapLaw_eq_map]
  apply (mem_ae_map_iff (measurable_fst.sub measurable_snd).aemeasurable
    (measurableSet_gapSet μ.isClosed_support ν.isClosed_support)).2
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae μ.support_mem_ae,
    Measure.quasiMeasurePreserving_snd.ae ν.support_mem_ae] with p hx hy
  rw [gapSet_eq_image_sub]
  exact ⟨p, ⟨hx,hy⟩, rfl⟩

/-- Each attainable gap belongs to the topological support of its law. Every neighborhood
of such a gap pulls back to a set containing a positive-mass product rectangle. -/
theorem gapSet_subset_support_gapLaw [SFinite ν] : gapSet μ.support ν.support ⊆ (gapLaw μ ν).support := by
  rw [gapSet_eq_image_sub, gapLaw_eq_map]
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  apply (Measure.mem_support_iff_forall _).mpr
  intro s hs
  have hc : Continuous (fun p : ℝ × ℝ => p.1 - p.2) := continuous_fst.sub continuous_snd
  have hpre : (fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' s ∈ 𝓝 (x, y) :=
    hc.continuousAt.preimage_mem_nhds hs
  obtain ⟨A, hA, B, hB, hrect⟩ := mem_nhds_prod_iff.mp hpre
  refine lt_of_lt_of_le ?_ ((measure_mono hrect).trans (Measure.le_map_apply hc.measurable.aemeasurable s))
  rw [Measure.prod_prod]
  exact pos_iff_ne_zero.mpr (mul_ne_zero
    ((Measure.mem_support_iff_forall _).mp hx A hA).ne'
    ((Measure.mem_support_iff_forall _).mp hy B hB).ne')

/-- The support identity preceding the choice of conditional law in `eq:sigma-v`. -/
theorem closure_gapSet_eq_support_gapLaw [SFinite ν] :
    closure (gapSet μ.support ν.support) = (gapLaw μ ν).support :=
  Set.Subset.antisymm
    (closure_minimal (gapSet_subset_support_gapLaw μ ν) Measure.isClosed_support)
    (Measure.support_subset_of_isClosed isClosed_closure
      (Filter.mem_of_superset (gapSet_mem_ae_gapLaw μ ν) subset_closure))

end LatticeGrowth
