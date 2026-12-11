module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Lower quantiles of real laws

The open interval of uniform levels excludes both endpoints. We extend its lower
quantile by zero outside the interval to use ordinary real-valued random variables.
-/

public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace LatticeGrowth

/-- The lower quantile in `eq:def-quantile`, extended by zero off the open unit interval. -/
noncomputable def lowerQuantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then sInf {x : ℝ | u ≤ cdf μ x} else 0

/-- The total representative uses zero at every level outside the sampling interval. -/
theorem lowerQuantile_of_notMem (μ : Measure ℝ) {u : ℝ} (hu : u ∉ Ioo (0 : ℝ) 1) :
    lowerQuantile μ u = 0 := by simp [lowerQuantile, hu]

/-- Threshold characterization in `eq:def-quantile`; atoms need no special convention. -/
theorem lowerQuantile_le_iff (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    lowerQuantile μ u ≤ x ↔ u ≤ cdf μ x := by
  let s := {y : ℝ | u ≤ cdf μ y}
  obtain ⟨hi, hhi⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt hu.2).exists
  obtain ⟨lo, hlo⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const hu.1).exists
  have hne : s.Nonempty := ⟨hi, hhi.le⟩
  have hb : BddBelow s := ⟨lo, fun y hy ↦ le_of_not_gt fun h ↦
    (not_lt_of_ge hy) (((monotone_cdf μ) h.le).trans_lt hlo)⟩
  have hq : u ≤ cdf μ (sInf s) := by
    apply ge_of_tendsto (((cdf μ).right_continuous (sInf s)).mono Ioi_subset_Ici_self)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (sInf s))] with y hy
    obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hne hy
    exact hz.trans ((monotone_cdf μ) hzy.le)
  change (if u ∈ Ioo (0 : ℝ) 1 then sInf s else 0) ≤ x ↔ _
  simp only [hu, ↓reduceIte]
  exact ⟨fun h ↦ hq.trans ((monotone_cdf μ) h), fun h ↦ csInf_le hb h⟩

/-- Raising the level of a lower quantile increases its value on the sampling interval. -/
theorem monotoneOn_lowerQuantile (μ : Measure ℝ) :
    MonotoneOn (lowerQuantile μ) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  exact (lowerQuantile_le_iff μ hu _).2 (huv.trans ((lowerQuantile_le_iff μ hv _).1 le_rfl))

/-- The lower quantile is left-continuous in its level, including at a jump of the inverse
CDF. This is used to extend almost-everywhere identities in the level in
`prop:cumulant-dichotomy`. -/
theorem continuousWithinAt_lowerQuantile_left (μ : Measure ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : ContinuousWithinAt (lowerQuantile μ) (Iio u) u := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hc : cdf μ a < u := lt_of_not_ge fun h ↦
      ha.not_ge ((lowerQuantile_le_iff μ hu a).2 h)
    filter_upwards [Ioo_mem_nhdsLT hc, Ioo_mem_nhdsLT hu.1] with v hv hv'
    exact lt_of_not_ge fun h ↦ hv.1.not_ge ((lowerQuantile_le_iff μ ⟨hv'.1, hv'.2.trans hu.2⟩ a).1 h)
  · intro b hb
    filter_upwards [Ioo_mem_nhdsLT hu.1] with v hv
    exact ((monotoneOn_lowerQuantile μ) ⟨hv.1, hv.2.trans hu.2⟩ hu hv.2.le).trans_lt hb

private theorem measurable_lowerQuantile_family {α : Type*} [MeasurableSpace α]
    (laws : α → Measure ℝ) {level : α → ℝ} (hl : Measurable level)
    (hc : ∀ x : ℝ, Measurable (fun a ↦ cdf (laws a) x)) :
    Measurable fun a ↦ lowerQuantile (laws a) (level a) := by
  apply measurable_of_Iic
  intro x
  let good := level ⁻¹' Ioo (0 : ℝ) 1
  have hg : MeasurableSet good := hl measurableSet_Ioo
  have heq : (fun a ↦ lowerQuantile (laws a) (level a)) ⁻¹' Iic x =
      (good ∩ {a | level a ≤ cdf (laws a) x}) ∪ (goodᶜ ∩ Set.ofPred (fun _ : α ↦ 0 ≤ x)) := by
    ext a
    by_cases h : level a ∈ Ioo (0 : ℝ) 1
    · simp [good, h, lowerQuantile_le_iff _ h]
    · have hzero : lowerQuantile (laws a) (level a) = 0 := by simp only [lowerQuantile, h, ↓reduceIte]
      simp [good, h, hzero]
  rw [heq]
  exact (hg.inter (measurableSet_le hl (hc x))).union (hg.compl.inter (MeasurableSet.const _))

theorem measurable_lowerQuantile (μ : Measure ℝ) : Measurable (lowerQuantile μ) :=
  measurable_lowerQuantile_family (fun _ ↦ μ) measurable_id (fun _ ↦ measurable_const)

/-- Joint measurability of the uniform level and parameter of a conditional law in
`def:theta`. The first product coordinate is the uniform level. -/
theorem measurable_kernelLowerQuantile {α : Type*} [MeasurableSpace α] (K : Kernel α ℝ)
    [IsMarkovKernel K] :
    Measurable (fun p : ℝ × α ↦ lowerQuantile (K p.2) p.1) := by
  apply measurable_lowerQuantile_family _ measurable_fst
  intro x
  simp only [cdf_eq_real, measureReal_def]
  exact ((K.measurable_coe measurableSet_Iic).comp measurable_snd).ennreal_toReal

/-- Inverse-transform sampling in `prop:resampling`(i). -/
theorem map_lowerQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (lowerQuantile μ) = μ := by
  have hf := measurable_lowerQuantile μ
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hf measurableSet_Iic, Measure.restrict_apply (hf measurableSet_Iic)]
  have heq : lowerQuantile μ ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 =
      Iic (cdf μ x) ∩ Ioo 0 1 := by
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp [hu, lowerQuantile_le_iff μ hu]
    · simp [hu]
  rw [heq, ← ofReal_cdf μ x]
  calc
    volume (Iic (cdf μ x) ∩ Ioo 0 1) = volume (Iic (cdf μ x) ∩ Ioc 0 1) := by
      apply measure_congr
      filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)] with y hy
      change (_ ∧ _) = (_ ∧ _)
      rw [show (y ∈ Ioo (0 : ℝ) 1) = (y ∈ Ioc (0 : ℝ) 1) from hy]
    _ = ENNReal.ofReal (cdf μ x) := by rw [Iic_inter_Ioc_of_le (cdf_le_one μ x), Real.volume_Ioc, sub_zero]

/-- Every interior quantile lies in the support. Positive mass in any neighborhood of the
quantile follows by comparing its CDF with that at a strictly smaller point. -/
theorem lowerQuantile_mem_support (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : lowerQuantile μ u ∈ μ.support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  have ha : cdf μ a < u := lt_of_not_ge fun h ↦ hab.1.not_ge ((lowerQuantile_le_iff μ hu a).2 h)
  have hq := (lowerQuantile_le_iff μ hu _).1 le_rfl
  have hpos : 0 < μ (Ioc a (lowerQuantile μ u)) := by
    calc
      0 < ENNReal.ofReal (cdf μ (lowerQuantile μ u) - cdf μ a) :=
        ENNReal.ofReal_pos.mpr (sub_pos.mpr (ha.trans_le hq))
      _ = μ (Ioc a (lowerQuantile μ u)) := by rw [← StieltjesFunction.measure_Ioc, measure_cdf]
  exact hpos.trans_le (measure_mono (fun _ hy ↦ hsub ⟨hy.1, hy.2.trans_lt hab.2⟩))

/-- Pointwise closed-fiber support of quantiles, as needed in `eq:update-supports`. -/
theorem lowerQuantile_mem_of_isClosed (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : Set ℝ}
    (hs : IsClosed s) (hμ : ∀ᵐ x ∂μ, x ∈ s) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    lowerQuantile μ u ∈ s :=
  Measure.support_subset_of_isClosed hs hμ (lowerQuantile_mem_support μ hu)

/-- A point-mass conditional law returns its support point at every interior level. -/
@[simp] theorem lowerQuantile_dirac (a : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    lowerQuantile (Measure.dirac a) u = a :=
  lowerQuantile_mem_of_isClosed (Measure.dirac a) (s := {a}) isClosed_singleton (by simp) hu

/-- Translating the sampled value translates every interior lower quantile. Applied to
the first marginal of a gap fiber, this yields the second quantile in `eq:G12_diff`. -/
theorem lowerQuantile_map_sub_const (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    lowerQuantile (μ.map (fun x ↦ x - v)) u = lowerQuantile μ u - v := by
  apply eq_of_forall_ge_iff
  intro x
  rw [lowerQuantile_le_iff _ hu, sub_le_iff_le_add, lowerQuantile_le_iff μ hu]
  have preimage : (fun y : ℝ ↦ y - v) ⁻¹' Iic x = Iic (x + v) := by
    ext y
    exact sub_le_iff_le_add
  have hm : Measurable (fun x : ℝ ↦ x - v) := measurable_id.sub_const v
  rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic,
    preimage, cdf_eq_real]

end LatticeGrowth
