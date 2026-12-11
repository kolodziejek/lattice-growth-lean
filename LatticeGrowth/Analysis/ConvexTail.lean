module

public import LatticeGrowth.Model.Update
public import LatticeGrowth.Analysis.GapTailDomination

/-! # Conditional quantiles on the two tails of the gap law

The product law recovered by the conditional-quantile update allows the level
and the gap to be sampled independently. If a tail contained no small quantile
at level `u`, monotonicity in the level would confine the joint event to levels
below `u`. The tail domination from independence contradicts that mass bound.
-/

public section

open Set Filter MeasureTheory ProbabilityTheory

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : ConditionalUpdate μ ν)

private theorem exists_small_quantile_on (coord : ℝ × ℝ → ℝ) (hc : Measurable coord)
    (hmono : ∀ v, MonotoneOn (fun s => coord (D.pair (s,v))) (Ioo (0:ℝ) 1))
    {u c : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) {T : Set ℝ} (hT : MeasurableSet T)
    (hmass : ENNReal.ofReal u * gapLaw μ ν T <
      (μ.prod ν) {p | p.1-p.2 ∈ T ∧ coord p ≤ c}) :
    ∃ v ∈ gapSet μ.support ν.support, v ∈ T ∧ coord (D.pair (u,v)) ≤ c := by
  let σ := volume.restrict (Ioo (0:ℝ) 1)
  let ρ := gapLaw μ ν
  let A : Set (ℝ × ℝ) := {p | p.1-p.2 ∈ T ∧ coord p ≤ c}
  have hA : MeasurableSet A := (hT.preimage (measurable_fst.sub measurable_snd)).inter
    (measurableSet_le hc measurable_const)
  by_contra hn
  have inv : ((σ.prod ρ).map D.pair) A = (μ.prod ν) A := by rw [D.map_pair]
  rw [Measure.map_apply D.measurable_pair hA] at inv
  have hs : ∀ᵐ p ∂σ.prod ρ, p.1 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hv : ∀ᵐ p ∂σ.prod ρ, p.2 ∈ gapSet μ.support ν.support :=
    Measure.quasiMeasurePreserving_snd.ae (gapSet_mem_ae_gapLaw μ ν)
  have hsub : D.pair ⁻¹' A ≤ᵐ[σ.prod ρ] Ioo 0 u ×ˢ T := by
    filter_upwards [hs, hv] with p hs hv hp
    obtain ⟨ht,hc'⟩ := hp
    have ht' : p.2 ∈ T := by simpa only [pair, localPair_gap] using ht
    refine ⟨⟨hs.1, lt_of_not_ge (fun h => ?_)⟩, ht'⟩
    exact hn ⟨p.2, hv, ht', (hmono p.2 hu hs h).trans hc'⟩
  apply hmass.not_ge
  calc
    (μ.prod ν) A = (σ.prod ρ) (D.pair ⁻¹' A) := inv.symm
    _ ≤ (σ.prod ρ) (Ioo 0 u ×ˢ T) := measure_mono_ae hsub
    _ = σ (Ioo 0 u) * ρ T := Measure.prod_prod _ _
    _ ≤ volume (Ioo 0 u) * ρ T := mul_le_mul_left (Measure.restrict_le_self _) _
    _ = ENNReal.ofReal u * gapLaw μ ν T := by rw [Real.volume_Ioo, sub_zero]

omit [IsProbabilityMeasure μ] in
private theorem gap_open_pos {T : Set ℝ} (ht : IsOpen T)
    (hne : ∃ v ∈ gapSet μ.support ν.support, v ∈ T) : 0 < gapLaw μ ν T := by
  obtain ⟨v,hv,htv⟩ := hne
  exact (Measure.mem_support_iff_forall _).mp (gapSet_subset_support_gapLaw μ ν hv) T
    (ht.mem_nhds htv)

/-- Above each nonempty gap cutoff, the vertical conditional quantile is at most
one fixed finite bound depending only on the level and the vertical law.
This is the probabilistic step of `lem:convexity-implies-monotonicity`. -/
theorem exists_gap_tail_le {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ∃ y : ℝ, ∀ t : ℝ, (∃ v ∈ gapSet μ.support ν.support, t < v) →
      ∃ v ∈ gapSet μ.support ν.support, t < v ∧ D.theta u v - v ≤ y := by
  obtain ⟨y,hy⟩ := ((tendsto_cdf_atTop ν).eventually_const_lt hu.2).exists
  refine ⟨y, fun t ht => ?_⟩
  refine exists_small_quantile_on D Prod.snd measurable_snd ?_ hu (T := Ioi t) measurableSet_Ioi ?_
  · intro v s hs w hw hsw
    exact sub_le_sub_right (monotoneOn_lowerQuantile (D.kernel v) hs hw hsw) v
  · have hy' : ENNReal.ofReal u < ν (Iic y) := by
      rw [← ofReal_cdf]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.1.le).mpr hy
    exact (ENNReal.mul_lt_mul_left (gap_open_pos isOpen_Ioi ht).ne' (measure_ne_top _ _) hy').trans_le
      (gap_tail_domination μ ν t y)

/-- Below each nonempty gap cutoff, the horizontal conditional quantile is at most
one fixed finite bound, the left-tail counterpart in `lem:convexity-implies-monotonicity`. -/
theorem exists_gap_left_tail_le {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ∃ x : ℝ, ∀ t : ℝ, (∃ v ∈ gapSet μ.support ν.support, v < t) →
      ∃ v ∈ gapSet μ.support ν.support, v < t ∧ D.theta u v ≤ x := by
  obtain ⟨x,hx⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt hu.2).exists
  refine ⟨x, fun t ht => ?_⟩
  refine exists_small_quantile_on D Prod.fst measurable_fst ?_ hu (T := Iio t) measurableSet_Iio ?_
  · exact fun v => monotoneOn_lowerQuantile (D.kernel v)
  · have hx' : ENNReal.ofReal u < μ (Iic x) := by
      rw [← ofReal_cdf]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.1.le).mpr hx
    exact (ENNReal.mul_lt_mul_left (gap_open_pos isOpen_Iio ht).ne' (measure_ne_top _ _) hx').trans_le
      (gap_left_tail_domination μ ν t x)

end LatticeGrowth.ConditionalUpdate
