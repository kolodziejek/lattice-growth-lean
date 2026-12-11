module

public import LatticeGrowth.Probability.Quantile
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-!
# The scalar randomized probability integral transform

In `prop:resampling`(ii), an independent uniform spreads the mass of each atom over its
CDF jump. We work on the product of the original law and open-interval Lebesgue measure.
-/

public section

open Set Filter MeasureTheory ProbabilityTheory

namespace LatticeGrowth

local notation "𝒰" => (volume.restrict (Ioo (0 : ℝ) 1))

local instance : IsProbabilityMeasure 𝒰 := ⟨by simp [Real.volume_Ioo]⟩

/-- The randomized rank in `prop:resampling`(ii), using both sides of the CDF jump. -/
@[expose] noncomputable def randomizedRank (μ : Measure ℝ) (x u : ℝ) : ℝ :=
  μ.real (Iio x) + u * (μ.real (Iic x) - μ.real (Iio x))

/-- The open-ray mass is the left limit of the CDF in the manuscript formula. -/
theorem cdf_leftLim_eq_real_Iio (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Function.leftLim (cdf μ) x = μ.real (Iio x) := by
  have hn : 0 ≤ Function.leftLim (cdf μ) x :=
    (cdf_nonneg μ (x - 1)).trans ((monotone_cdf μ).le_leftLim (by linarith : x - 1 < x))
  rw [measureReal_def, ← measure_cdf μ, StieltjesFunction.measure_Iio _ (tendsto_cdf_atBot μ),
    sub_zero, ENNReal.toReal_ofReal hn, measure_cdf]

/-- Equality with the CDF left-limit formula of `prop:resampling`(ii). -/
theorem randomizedRank_eq_cdf_leftLim (μ : Measure ℝ) [IsProbabilityMeasure μ] (x u : ℝ) :
    randomizedRank μ x u =
      Function.leftLim (cdf μ) x + u * (cdf μ x - Function.leftLim (cdf μ) x) := by
  rw [randomizedRank, cdf_leftLim_eq_real_Iio, cdf_eq_real]

theorem measurable_randomizedRank (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (fun p : ℝ × ℝ => randomizedRank μ p.1 p.2) := by
  have hlo : Monotone (fun x : ℝ => μ.real (Iio x)) :=
    fun _ _ h => measureReal_mono (Iio_subset_Iio h)
  have hhi : Monotone (fun x : ℝ => μ.real (Iic x)) :=
    fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
  exact (hlo.measurable.comp measurable_fst).add (measurable_snd.mul
    ((hhi.measurable.comp measurable_fst).sub (hlo.measurable.comp measurable_fst)))

private theorem rank_bounds (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    μ.real (Iio x) ≤ randomizedRank μ x u ∧ randomizedRank μ x u ≤ μ.real (Iic x) := by
  have hj : 0 ≤ μ.real (Iic x) - μ.real (Iio x) :=
    sub_nonneg.mpr (measureReal_mono Iio_subset_Iic_self)
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hu.1.le hj)
  · unfold randomizedRank
    linarith [mul_le_mul_of_nonneg_right hu.2.le hj]

private theorem uniform_Iio {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (𝒰).real (Iio r) = r := by
  rw [measureReal_restrict_apply measurableSet_Iio, Iio_inter_Ioo, min_eq_left h1,
    Real.volume_real_Ioo, sub_zero, max_eq_left h0]

private theorem leftMass_quantile_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : μ.real (Iio (lowerQuantile μ t)) ≤ t := by
  let q := lowerQuantile μ t
  calc
    μ.real (Iio q) = ((𝒰).map (lowerQuantile μ)).real (Iio q) := by rw [map_lowerQuantile]
    _ = (𝒰).real ((lowerQuantile μ) ⁻¹' Iio q) := map_measureReal_apply
      (measurable_lowerQuantile μ) measurableSet_Iio
    _ ≤ (𝒰).real (Iio t) := by
      rw [measureReal_restrict_apply ((measurable_lowerQuantile μ) measurableSet_Iio),
        measureReal_restrict_apply measurableSet_Iio]
      refine measureReal_mono ?_ (measure_ne_top_of_subset inter_subset_right
        (by simp [Real.volume_Ioo]))
      rintro u ⟨hu, hunit⟩
      exact ⟨lt_of_not_ge fun h => (not_lt_of_ge
        (monotoneOn_lowerQuantile μ ht hunit h)) hu, hunit⟩
    _ = t := uniform_Iio ht.1.le ht.2.le

private theorem ae_uniform_coordinate (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ p ∂(μ.prod 𝒰), p.2 ∈ Ioo (0 : ℝ) 1 :=
  (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := 𝒰)).tendsto_ae (ae_restrict_mem measurableSet_Ioo)

/-- The strict CDF of the randomized rank at every interior level. -/
theorem measureReal_randomizedRank_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (μ.prod 𝒰).real {p : ℝ × ℝ | randomizedRank μ p.1 p.2 < t} = t := by
  let q := lowerQuantile μ t
  let l := μ.real (Iio q)
  let d := μ.real (Iic q) - l
  let r := (t - l) / d
  have hlt : l ≤ t := leftMass_quantile_le μ ht
  have hrt : t ≤ μ.real (Iic q) := by
    rw [← cdf_eq_real]
    exact (lowerQuantile_le_iff μ ht q).mp le_rfl
  have hd : 0 ≤ d := sub_nonneg.mpr (measureReal_mono Iio_subset_Iic_self)
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hlt) hd
  have hr1 : r ≤ 1 := by
    rcases hd.eq_or_lt with h | h
    · simp [r, ← h]
    · apply (div_le_iff₀ h).mpr
      dsimp [d]
      linarith
  have hdr : d * r = t - l := by
    rcases hd.eq_or_lt with h | h
    · have heq : t = l := by dsimp [d] at h; linarith
      simp [← h, heq]
    · dsimp [r]
      field_simp
  have hatom : μ.real {q} = d := by
    dsimp [d, l]
    rw [← Iio_union_right (a := q),
      measureReal_union (by simp [Set.disjoint_singleton_right]) (measurableSet_singleton q)]
    abel
  have hsets : {p : ℝ × ℝ | randomizedRank μ p.1 p.2 < t} =ᵐ[μ.prod 𝒰]
      (Iio q ×ˢ univ) ∪ ({q} ×ˢ Iio r) := by
    filter_upwards [ae_uniform_coordinate μ] with p hp
    apply propext
    change randomizedRank μ p.1 p.2 < t ↔ (p.1 < q ∧ True) ∨ (p.1 = q ∧ p.2 < r)
    rcases lt_trichotomy p.1 q with h | h | h
    · have hhi : μ.real (Iic p.1) < t := by
        rw [← cdf_eq_real, lt_iff_not_ge, ← lowerQuantile_le_iff μ ht]
        exact not_le.mpr h
      simp [h, ((rank_bounds μ _ hp).2.trans_lt hhi)]
    · rw [h]
      simp only [lt_irrefl, false_and, false_or, true_and]
      change l + p.2 * d < t ↔ p.2 < r
      rcases hd.eq_or_lt with hd0 | hdpos
      · have heq : t = l := by linarith [hdr, hd0]
        simp [← hd0, heq, r, hp.1.le.not_gt]
      · rw [show t = l + r * d by linarith [mul_comm d r], add_lt_add_iff_left,
          mul_lt_mul_iff_left₀ hdpos]
    · have hleft := measureReal_mono (μ := μ) (Iic_subset_Iio.mpr h)
      have ht' := (hrt.trans hleft).trans (rank_bounds μ _ hp).1
      simp [h.not_gt, h.ne', ht'.not_gt]
  rw [measureReal_congr hsets, measureReal_union, measureReal_prod_prod, measureReal_prod_prod,
    hatom, uniform_Iio hr0 hr1]
  · simpa [l] using (show l + d * r = t by linarith)
  · apply Set.disjoint_left.mpr
    rintro ⟨x, u⟩ ⟨hx, _⟩ ⟨hx', _⟩
    exact hx.ne hx'
  · exact (measurableSet_singleton q).prod measurableSet_Iio

/-- A monotone CDF agreeing with the uniform CDF on the open interval has determined
values on both tails, including the endpoints. -/
private theorem extend_unit_cdf {f : ℝ → ℝ} (hm : Monotone f) (hr : ∀ x, f x ∈ Icc 0 1)
    (hi : ∀ t ∈ Ioo (0 : ℝ) 1, f t = t) (t : ℝ) : f t = min (max t 0) 1 := by
  have hz : f 0 = 0 := by
    apply le_antisymm _ (hr 0).1
    by_contra! h
    have hu : f 0 / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [(hr 0).2]⟩
    have ha := hm hu.1.le
    rw [hi _ hu] at ha
    linarith
  have ho : f 1 = 1 := by
    apply le_antisymm (hr 1).2
    by_contra! h
    have hu : (1 + f 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [(hr 1).1], by linarith⟩
    have ha := hm hu.2.le
    rw [hi _ hu] at ha
    linarith
  rcases le_or_gt t 0 with ht | h0
  · rw [max_eq_right ht, min_eq_left zero_le_one]
    exact ((hm ht).trans hz.le).antisymm (hr t).1
  rcases le_or_gt 1 t with ht | h1
  · rw [max_eq_left h0.le, min_eq_right ht]
    exact (hr t).2.antisymm (ho.ge.trans (hm ht))
  · simpa [max_eq_left h0.le, min_eq_left h1.le] using hi t ⟨h0, h1⟩

/-- Scalar randomized probability integral transform with arbitrary atoms,
the distributional assertion behind `prop:resampling`(ii). -/
theorem map_randomizedRank (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (μ.prod 𝒰).map (fun p => randomizedRank μ p.1 p.2) = 𝒰 := by
  let R : ℝ × ℝ → ℝ := fun p => randomizedRank μ p.1 p.2
  have hR : Measurable R := measurable_randomizedRank μ
  let P := (μ.prod 𝒰).map R
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  have strict (η : Measure ℝ) [IsProbabilityMeasure η]
      (hint : ∀ t ∈ Ioo (0 : ℝ) 1, η.real (Iio t) = t) (t : ℝ) :
      η.real (Iio t) = min (max t 0) 1 :=
    extend_unit_cdf (f := fun x => η.real (Iio x))
      (fun _ _ h => measureReal_mono (Iio_subset_Iio h))
      (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩) hint t
  have hp (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : P.real (Iio t) = t := by
    rw [show P = (μ.prod 𝒰).map R from rfl, map_measureReal_apply hR measurableSet_Iio]
    exact measureReal_randomizedRank_lt μ ht
  change P = 𝒰
  apply Measure.ext_of_Ici
  intro t
  apply (measureReal_eq_measureReal_iff (measure_ne_top P _) (measure_ne_top (𝒰) _)).mp
  rw [← compl_Iio, measureReal_compl measurableSet_Iio, measureReal_compl measurableSet_Iio,
    strict P hp, strict 𝒰 (fun _ h => uniform_Iio h.1.le h.2.le)]
  simp

/-- An independent uniform in the CDF jump reconstructs the original sample by the lower
quantile, including at atoms and across CDF plateaus (`prop:resampling`(ii)). -/
theorem ae_lowerQuantile_randomizedRank (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ p ∂(μ.prod 𝒰), lowerQuantile μ (randomizedRank μ p.1 p.2) = p.1 := by
  let R : ℝ × ℝ → ℝ := fun p => randomizedRank μ p.1 p.2
  let Z := lowerQuantile μ ∘ R
  let P := μ.prod 𝒰
  have hR : Measurable R := measurable_randomizedRank μ
  have hZ : Measurable Z := (measurable_lowerQuantile μ).comp hR
  have hrmap : P.map R = 𝒰 := map_randomizedRank μ
  have hzmap : P.map Z = μ := by
    rw [show Z = lowerQuantile μ ∘ R from rfl, ← Measure.map_map (measurable_lowerQuantile μ) hR,
      hrmap, map_lowerQuantile]
  have hfst : P.map Prod.fst = μ := measurePreserving_fst.map_eq
  have hRin : ∀ᵐ p ∂P, R p ∈ Ioo (0 : ℝ) 1 := by
    apply (Measure.tendsto_ae_map hR.aemeasurable).eventually
    rw [hrmap]
    exact ae_restrict_mem measurableSet_Ioo
  have hle : ∀ᵐ p ∂P, Z p ≤ p.1 := by
    filter_upwards [hRin, ae_uniform_coordinate μ] with p hr hu
    apply (lowerQuantile_le_iff μ hr p.1).mpr
    rw [cdf_eq_real]
    exact (rank_bounds μ _ hu).2
  have cuts (q : ℚ) : (Prod.fst ⁻¹' Iic (q : ℝ)) =ᵐ[P] (Z ⁻¹' Iic (q : ℝ)) := by
    apply ae_eq_of_ae_subset_of_measure_ge
    · filter_upwards [hle] with p hp
      exact fun h => hp.trans h
    · rw [← Measure.map_apply hZ measurableSet_Iic, ← Measure.map_apply measurable_fst measurableSet_Iic,
        hzmap, hfst]
    · exact (measurable_fst measurableSet_Iic).nullMeasurableSet
    · exact measure_ne_top _ _
  filter_upwards [hle, ae_all_iff.mpr cuts] with p hp hc
  change Z p = p.1
  apply hp.antisymm
  by_contra! h
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h
  have hmem : p ∈ Z ⁻¹' Iic (q : ℝ) := hq₁.le
  have hmem' : p ∈ Prod.fst ⁻¹' Iic (q : ℝ) := (Iff.of_eq (hc q)).mpr hmem
  exact hq₂.not_ge hmem'

end LatticeGrowth
