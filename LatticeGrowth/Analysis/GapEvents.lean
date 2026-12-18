module

public import LatticeGrowth.Analysis.ConvexMonotonicity
public import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Tactic.Linarith

/-! # Gap events used in the two exponential moment proofs

Swapping the increments reflects the gap and translates the selected kernel
even on exceptional fibers. A rectangle of positive mass witnesses the
dependence of a nonconstant increment on the gap without any moment assumptions.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ProbabilityTheory Topology

namespace LatticeGrowth.ConditionalUpdate

/-! ## Reflection of the selected update -/

section

theorem gapSet_swap {A B : Set ℝ} {v : ℝ} (hv : v ∈ gapSet A B) : -v ∈ gapSet B A := by
  rw [gapSet_eq_image_sub] at hv ⊢
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hv
  exact ⟨(y, x), ⟨hy, hx⟩, by simp⟩

variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)

private noncomputable def swappedKernel : Kernel ℝ ℝ where
  toFun v := (D.kernel (-v)).map (fun x => x - -v)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h := (Kernel.measurable_kernel_prodMk_left (κ := D.kernel)
      ((measurable_snd.sub measurable_fst) hs)).comp measurable_neg
    convert! h using 1
    ext v
    exact Measure.map_apply (by fun_prop) hs

private instance : IsMarkovKernel D.swappedKernel := by
  constructor
  intro v
  change IsProbabilityMeasure ((D.kernel (-v)).map (fun x => x - -v))
  infer_instance

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem gapLaw_swap :
    gapLaw ν μ = (gapLaw μ ν).map Neg.neg := by
  rw [gapLaw_eq_map, gapLaw_eq_map, ← Measure.prod_swap (μ := μ) (ν := ν),
    Measure.map_map (by fun_prop) measurable_swap,
    Measure.map_map measurable_neg (by fun_prop)]
  simp [Function.comp_def]

private theorem swappedKernel_disintegrates : IsGapKernel ν μ D.swappedKernel := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1, p.2 - p.1)
  have hf : Measurable f := by unfold f; fun_prop
  calc
    _ = (gapLaw μ ν ⊗ₘ D.kernel).map f := by
      rw [← D.disintegrates, ← Measure.prod_swap (μ := μ) (ν := ν),
        Measure.map_map (by fun_prop) measurable_swap, Measure.map_map hf (by fun_prop)]
      simp [Function.comp_def, f]
    _ = gapLaw ν μ ⊗ₘ D.swappedKernel := by
      ext s hs
      rw [Measure.map_apply hf hs, Measure.compProd_apply (hf hs), Measure.compProd_apply hs,
        gapLaw_swap (μ := μ) (ν := ν),
        lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := D.swappedKernel) hs) measurable_neg]
      apply lintegral_congr
      intro v
      change _ = (D.kernel (- -v)).map (fun x => x - - -v) (Prod.mk (-v) ⁻¹' s)
      rw [neg_neg, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
      rfl

/-- Swap the increments, using the translated law from the original kernel
even on exceptional attainable gaps (`prop:symmetries`, part (i)). -/
noncomputable def swap : ConditionalUpdate ν μ where
  kernel := D.swappedKernel
  markov := inferInstance
  disintegrates := D.swappedKernel_disintegrates
  fiber v hv := by
    change ∀ᵐ y ∂(D.kernel (-v)).map (fun x => x - -v), y ∈ ν.support ∧ y - v ∈ μ.support
    apply (ae_map_iff (measurable_id.sub_const (-v)).aemeasurable
      (ν.isClosed_support.measurableSet.inter
        (μ.isClosed_support.measurableSet.preimage (measurable_id.sub_const v)))).2
    filter_upwards [D.fiber (-v) (gapSet_swap hv)] with x hx
    exact ⟨hx.2, by simpa using hx.1⟩

theorem swap_theta {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (v : ℝ) :
    D.swap.theta u v = D.theta u (-v) + v := by
  change lowerQuantile ((D.kernel (-v)).map (fun x => x - -v)) u =
    lowerQuantile (D.kernel (-v)) u + v
  rw [lowerQuantile_map_sub_const _ _ hu, sub_neg_eq_add]

variable {D}

theorem ConvexOnGaps.swap (hC : D.ConvexOnGaps) : D.swap.ConvexOnGaps := by
  intro u hu
  have he : gapSet ν.support μ.support = (fun v : ℝ => -v) ⁻¹' gapSet μ.support ν.support := by
    ext v
    exact ⟨gapSet_swap, fun hv => by simpa using gapSet_swap (v := -v) hv⟩
  have hc : ConvexOn ℝ (gapSet ν.support μ.support) (fun v => D.theta u (-v)) := by
    rw [he]
    exact (hC u hu).1.comp_linearMap (-LinearMap.id)
  rw [show D.swap.theta u = fun v => D.theta u (-v) + v from funext (D.swap_theta hu)]
  exact ⟨hc.add (convexOn_id hc.1),
    ((hC u hu).2.comp continuous_neg.continuousOn (fun _ hv => gapSet_swap hv)).add
      continuousOn_id⟩

end

/-! ## Comparisons between events in the two product spaces -/

section

local notation "𝒰" => (volume.restrict (Ioo (0 : ℝ) 1))
local instance : IsProbabilityMeasure 𝒰 := ⟨by simp [Real.volume_Ioo]⟩

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : ConditionalUpdate μ ν)

local notation "S" => gapSet μ.support ν.support

/-- Bound an event of the resampled pair by a rectangle of levels and gaps. -/
theorem pair_event_le_rect {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    {A B : Set ℝ} (h : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ S, D.pair (u, v) ∈ E → u ∈ A ∧ v ∈ B) :
    (μ.prod ν).real E ≤ (𝒰).real A * (gapLaw μ ν).real B := by
  rw [← measureReal_prod_prod, ← D.map_pair, Measure.real_def,
    Measure.map_apply D.measurable_pair hE]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))),
    Measure.quasiMeasurePreserving_snd.ae (gapSet_mem_ae_gapLaw μ ν)] with p hu hv hp
  exact h p.1 hu p.2 hv hp

/-- A rectangle of inputs forcing an output event gives a lower bound on its mass. -/
theorem rect_le_pair_event {A B : Set ℝ} {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (h : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ S, u ∈ A → v ∈ B → D.pair (u, v) ∈ E) :
    (𝒰).real A * (gapLaw μ ν).real B ≤ (μ.prod ν).real E := by
  rw [← measureReal_prod_prod, ← D.map_pair, Measure.real_def, Measure.real_def,
    Measure.map_apply D.measurable_pair hE]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))),
    Measure.quasiMeasurePreserving_snd.ae (gapSet_mem_ae_gapLaw μ ν)] with p hu hv hp
  exact h p.1 hu p.2 hv hp.1 hp.2

private theorem level_mass_Ioc {a b : ℝ} (hab : a ≤ b) : (𝒰).real (Ioc a b) ≤ b - a := by
  rw [measureReal_restrict_apply measurableSet_Ioc]
  exact (measureReal_mono inter_subset_left (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).trans
    (by rw [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab)])

theorem level_mass_Ioo {a b : ℝ} (hab : a ≤ b) : (𝒰).real (Ioo a b) ≤ b - a := by
  rw [measureReal_restrict_apply measurableSet_Ioo]
  exact (measureReal_mono inter_subset_left (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).trans
    (by rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab)])

private theorem gap_cdf_eq_event (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t : ℝ) : (gapLaw μ ν).real (Iic t) =
      (μ.prod ν).real {p | p.1 - p.2 ≤ t} := by
  rw [Measure.real_def, gapLaw_eq_map, Measure.map_apply
    (show Measurable (fun p : ℝ × ℝ => p.1 - p.2) by fun_prop) measurableSet_Iic]
  rfl

end

/-! ## A strict conditional tail bound -/

section

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem support_pair (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) :
    ∃ c ∈ μ.support, ∃ d ∈ μ.support, c < d := by
  obtain ⟨x, hx⟩ := (show ∀ᵐ x ∂μ, x ∈ μ.support from μ.support_mem_ae).exists
  have : ∃ y ∈ μ.support, y ≠ x := by
    by_contra! h
    have hc : id =ᵐ[μ] fun _ => x := by
      filter_upwards [μ.support_mem_ae] with y hy
      exact h y hy
    exact hnμ x (by simpa using (hasLaw_dirac_of_ae_eq hc).map_eq)
  obtain ⟨y, hy, hne⟩ := this
  rcases hne.lt_or_gt with h | h
  · exact ⟨y, hy, x, hx, h⟩
  · exact ⟨x, hx, y, hy, h⟩

private theorem mass_pos {x : ℝ} {S : Set ℝ} (hx : x ∈ μ.support) (hs : S ∈ 𝓝 x) :
    0 < μ.real S :=
  ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hx S hs).ne' (measure_ne_top μ S)

/-- Split the gap event at `X = x`. Below this threshold it contains the
rectangle `Y ≥ x - t` and an additional positive rectangle. Above the threshold
it requires `Y ≥ x - t`. -/
private theorem strict_low_gap (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) :
    ∃ x t : ℝ, μ.real (Iic x) * (gapLaw μ ν).real (Iic t) <
      (μ.prod ν).real {p | p.1 ≤ x ∧ p.1 - p.2 ≤ t} := by
  obtain ⟨c, hc, d, hd, hcd⟩ := support_pair hnμ
  obtain ⟨y, hy⟩ := (show ∀ᵐ y ∂ν, y ∈ ν.support from ν.support_mem_ae).exists
  obtain ⟨x, hcx, hxd⟩ := exists_between hcd
  obtain ⟨a, hca, hax⟩ := exists_between hcx
  let t := (a + x) / 2 - y
  let A : Set (ℝ × ℝ) := {p | p.1 ≤ x ∧ p.1 - p.2 ≤ t}
  let B : Set (ℝ × ℝ) := {p | x < p.1 ∧ p.1 - p.2 ≤ t}
  let R := Iic x ×ˢ Ici (x - t)
  let E := Iio a ×ˢ Ioo (a - t) (x - t)
  have he : 0 < (μ.prod ν).real E := by
    rw [measureReal_prod_prod]
    exact mul_pos (mass_pos hc (Iio_mem_nhds hca))
      (mass_pos hy (Ioo_mem_nhds (by dsimp [t]; linarith) (by dsimp [t]; linarith)))
  have ha : μ.real (Iic x) * ν.real (Ici (x - t)) < (μ.prod ν).real A := by
    have hdj : Disjoint R E := Set.disjoint_left.mpr fun _ hr he => he.2.2.not_ge hr.2
    have hsub : R ∪ E ⊆ A := by
      rintro p (⟨hu, hv⟩ | ⟨hu, hv, -⟩)
      · change p.1 ≤ x at hu
        change x - t ≤ p.2 at hv
        exact ⟨hu, by linarith⟩
      · change p.1 < a at hu
        change a - t < p.2 at hv
        exact ⟨(hu.trans hax).le, by linarith⟩
    have h := measureReal_mono (μ := μ.prod ν) hsub
    rw [measureReal_union hdj (measurableSet_Iio.prod measurableSet_Ioo),
      measureReal_prod_prod] at h
    exact (lt_add_of_pos_right _ he).trans_le h
  have hb : (μ.prod ν).real B ≤ μ.real (Ioi x) * ν.real (Ici (x - t)) := by
    rw [← measureReal_prod_prod]
    refine measureReal_mono ?_
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    change x < u at hu
    change u - v ≤ t at hv
    exact ⟨hu, by change x - t ≤ v; linarith⟩
  have hu : (gapLaw μ ν).real (Iic t) ≤ (μ.prod ν).real A + (μ.prod ν).real B := by
    rw [gap_cdf_eq_event]
    refine le_trans (measureReal_mono ?_) (measureReal_union_le A B)
    intro p hp
    exact (le_or_gt p.1 x).imp (fun h => ⟨h, hp⟩) (fun h => ⟨h, hp⟩)
  have hdpos : 0 < μ.real (Ioi x) := mass_pos hd (Ioi_mem_nhds hxd)
  have hcompl : μ.real (Ioi x) = 1 - μ.real (Iic x) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  refine ⟨x, t, ?_⟩
  have hmul := mul_lt_mul_of_pos_left ha hdpos
  rw [hcompl] at hmul hb
  linarith only [hmul, mul_le_mul_of_nonneg_left hb (measureReal_nonneg (μ := μ) (s := Iic x)),
    mul_le_mul_of_nonneg_left hu (measureReal_nonneg (μ := μ) (s := Iic x))]

/-- At one attainable gap the conditional upper tail of `X` lies strictly
below its marginal value. This supplies the threshold used in both
`lem:convexity-implies-exponential-moments` and `lem:pc-implies-bi`. -/
theorem exists_gap_threshold (D : ConditionalUpdate μ ν) (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) :
    ∃ x u v : ℝ, u ∈ Ioo (0 : ℝ) 1 ∧ v ∈ gapSet μ.support ν.support ∧ D.theta u v ≤ x ∧
      1 - u < μ.real (Ioi x) := by
  obtain ⟨x, t, h⟩ := strict_low_gap ν hnμ
  by_contra! hn
  apply h.not_ge
  have he : MeasurableSet {p : ℝ × ℝ | p.1 ≤ x ∧ p.1 - p.2 ≤ t} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (measurable_fst.sub measurable_snd) measurable_const)
  refine (D.pair_event_le_rect (A := Ioc 0 (μ.real (Iic x))) (B := Iic t) he ?_).trans
    (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  · intro u hu v hv hp
    obtain ⟨hx, ht⟩ := hp
    have h' := hn x u v hu hv hx
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic] at h'
    exact ⟨⟨hu.1, by change u ≤ μ.real (Iic x); linarith⟩, by simpa [pair, localPair_gap] using ht⟩
  · simpa only [sub_zero] using level_mass_Ioc (measureReal_nonneg (μ := μ) (s := Iic x))

/-- At some level the vertical increment takes values on both sides of a
threshold whose marginal upper tail exceeds the mass of higher levels. -/
theorem exists_vertical_drop (D : ConditionalUpdate μ ν) (hnν : ∀ x : ℝ, ν ≠ Measure.dirac x) :
    ∃ y w a b : ℝ, w ∈ Ioo (0 : ℝ) 1 ∧ a ∈ gapSet μ.support ν.support ∧
      b ∈ gapSet μ.support ν.support ∧ D.theta w b - b ≤ y ∧
      y < D.theta w a - a ∧ 1 - w < ν.real (Ioi y) := by
  obtain ⟨y, w, b, hw, hb, hy, hmass⟩ := D.swap.exists_gap_threshold hnν
  rw [D.swap_theta hw] at hy
  have : ∃ a ∈ gapSet μ.support ν.support, y < D.theta w a - a := by
    by_contra! h
    have hbound := D.pair_event_le_rect (E := univ ×ˢ Ioi y)
      (MeasurableSet.univ.prod measurableSet_Ioi) (A := Ioo w 1) (B := univ) (by
        intro u hu v hv hp
        refine ⟨⟨lt_of_not_ge (fun huw => ?_), hu.2⟩, mem_univ _⟩
        have hmono : D.theta u v ≤ D.theta w v := monotoneOn_lowerQuantile (D.kernel v) hu hw huw
        exact (lt_irrefl y) (lt_of_lt_of_le hp.2 ((sub_le_sub_right hmono v).trans (h v hv))))
    rw [measureReal_prod_prod, probReal_univ, one_mul, probReal_univ, mul_one] at hbound
    exact hmass.not_ge (hbound.trans (level_mass_Ioo hw.2.le))
  obtain ⟨a, ha, hya⟩ := this
  exact ⟨y, w, a, -b, hw, ha, gapSet_swap hb, by simpa using hy, hya, hmass⟩

end

/-- Convexity of the Laplace domain turns two one-sided estimates into
a neighborhood of zero. -/
theorem interior_of_two_exp_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : -a ∈ integrableExpSet X P) (hr : b ∈ integrableExpSet X P) :
    (0 : ℝ) ∈ interior (integrableExpSet X P) :=
  mem_interior_iff_mem_nhds.mpr (mem_of_superset (Ioo_mem_nhds (neg_neg_of_pos ha) hb)
    (Ioo_subset_Icc_self.trans (convex_integrableExpSet.ordConnected.out hl hr)))

end LatticeGrowth.ConditionalUpdate
