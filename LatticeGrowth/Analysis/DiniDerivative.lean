module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Algebra.Group.Order
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # One-sided upper Dini slopes

The slopes in `eq:def-p` are one-sided limsups of real secants. For monotone
1-Lipschitz slices, each lies in the unit interval. The joint measurability proof
tests local secant bounds on a countable dense set.
-/

public section

open Set Filter MeasureTheory
open scoped Topology Pointwise

namespace LatticeGrowth

/-- Upper Dini slope of the secants from the right, as in `eq:def-p`. -/
@[expose] noncomputable def rightDiniSlope (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  limsup (fun w => (f w - f v) / (w - v)) (𝓝[>] v)

/-- Upper Dini slope of the secants from the left, used at a finite right endpoint. -/
@[expose] noncomputable def leftDiniSlope (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  limsup (fun w => (f w - f v) / (w - v)) (𝓝[<] v)

private theorem eventually_secant_mem {f : ℝ → ℝ} (hm : Monotone f) (hL : LipschitzWith 1 f)
    (v : ℝ) : ∀ᶠ w in 𝓝[>] v, (f w - f v) / (w - v) ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin] with w (hw : v < w)
  have hfv := sub_nonneg.mpr (hm hw.le)
  have hdist := hL.dist_le_mul w v
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg hfv,
    abs_of_nonneg (sub_nonneg.mpr hw.le)] at hdist
  exact ⟨div_nonneg hfv (sub_nonneg.mpr hw.le), (div_le_one (sub_pos.mpr hw)).mpr hdist⟩

theorem rightDiniSlope_mem_Icc {f : ℝ → ℝ} (hm : Monotone f) (hL : LipschitzWith 1 f)
    (v : ℝ) : rightDiniSlope f v ∈ Icc (0 : ℝ) 1 := by
  have he := eventually_secant_mem hm hL v
  have lo := he.mono (fun _ hw => hw.1)
  have hi := he.mono (fun _ hw => hw.2)
  exact ⟨le_limsup_of_frequently_le lo.frequently ⟨1, hi⟩,
    limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ lo) hi⟩

private theorem leftDiniSlope_reflect (f : ℝ → ℝ) (v : ℝ) :
    leftDiniSlope f v = rightDiniSlope (fun x => -f (-x)) (-v) := by
  have he : map (fun w : ℝ => -w) (𝓝[>] (-v)) = 𝓝[<] v := by
    change -(𝓝[>] (-v)) = _
    simp
  rw [leftDiniSlope, rightDiniSlope, ← he, ← limsup_comp]
  congr 1
  funext w
  simp only [Function.comp_apply, neg_neg, neg_sub_neg]
  rw [← neg_div_neg_eq]
  simp [add_comm]

private theorem reflected_monotone {f : ℝ → ℝ} (hm : Monotone f) :
    Monotone (fun x => -f (-x)) := fun _ _ h => neg_le_neg (hm (neg_le_neg h))

private theorem reflected_lipschitz {f : ℝ → ℝ} (hL : LipschitzWith 1 f) :
    LipschitzWith 1 (fun x => -f (-x)) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hL.dist_le_mul (-x) (-y)

theorem leftDiniSlope_mem_Icc {f : ℝ → ℝ} (hm : Monotone f) (hL : LipschitzWith 1 f)
    (v : ℝ) : leftDiniSlope f v ∈ Icc (0 : ℝ) 1 := by
  rw [leftDiniSlope_reflect]
  exact rightDiniSlope_mem_Icc (reflected_monotone hm) (reflected_lipschitz hL) _

/-- A strict upper bound on the right limsup has rational witnesses for the
secant bound and the size of its neighborhood. Continuity extends its rational
tests to all points in the open interval. -/
private theorem rightDiniSlope_lt_iff {f : ℝ → ℝ} (hm : Monotone f) (hL : LipschitzWith 1 f)
    (v a : ℝ) : rightDiniSlope f v < a ↔
      ∃ r q : ℚ, (r : ℝ) < a ∧ v < (q : ℝ) ∧ ∀ t : ℚ,
        v < (t : ℝ) → (t : ℝ) < q → f t - f v ≤ r * ((t : ℝ) - v) := by
  have he := eventually_secant_mem hm hL v
  constructor
  · intro h
    obtain ⟨r, hr, hra⟩ := exists_rat_btwn h
    have hu := eventually_lt_of_limsup_lt (u := fun w => (f w - f v) / (w - v))
      hr ⟨1, he.mono fun _ hw => hw.2⟩
    obtain ⟨b, hvb, hb⟩ := (nhdsGT_basis v).eventually_iff.mp hu
    obtain ⟨q, hvq, hqb⟩ := exists_rat_btwn hvb
    refine ⟨r, q, hra, hvq, fun t hvt htq => ?_⟩
    exact (div_le_iff₀ (sub_pos.mpr hvt)).mp (hb ⟨hvt, htq.trans hqb⟩).le
  · rintro ⟨r, q, hra, hvq, htest⟩
    apply lt_of_le_of_lt (b := (r : ℝ)) _ hra
    apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (he.mono fun _ hw => hw.1))
    apply (nhdsGT_basis v).eventually_iff.mpr
    refine ⟨q, hvq, fun w hw => (div_le_iff₀ (sub_pos.mpr hw.1)).mpr ?_⟩
    by_contra! h
    have hopen : IsOpen (Ioo v (q : ℝ) ∩ {x : ℝ | r * (x - v) < f x - f v}) :=
      isOpen_Ioo.inter (isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const))
        (hL.continuous.sub continuous_const))
    obtain ⟨t, htr⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨w, hw, h⟩
    exact (htest t htr.1.1 htr.1.2).not_gt htr.2

variable {ι : Type*} [MeasurableSpace ι] {F : ι → ℝ → ℝ}

/-- Joint measurability in the family parameter and the base point of the right secant. -/
theorem measurable_rightDiniSlope (hF : Measurable (Function.uncurry F))
    (hm : ∀ i, Monotone (F i)) (hL : ∀ i, LipschitzWith 1 (F i)) :
    Measurable (fun z : ι × ℝ => rightDiniSlope (F z.1) z.2) := by
  apply measurable_of_Iio
  intro a
  change MeasurableSet {z : ι × ℝ | rightDiniSlope (F z.1) z.2 < a}
  simp only [rightDiniSlope_lt_iff (hm _) (hL _)]
  apply Measurable.setOf
  apply Measurable.exists; intro r
  apply Measurable.exists; intro q
  refine measurable_const.and ((measurable_snd.lt measurable_const).and ?_)
  apply Measurable.forall; intro t
  refine (measurable_snd.lt measurable_const).imp (measurable_const.imp ?_)
  exact ((hF.comp (measurable_fst.prodMk measurable_const)).sub hF).le'
    (measurable_const.mul (measurable_const.sub measurable_snd))

/-- Joint measurability of the left upper Dini slope. -/
theorem measurable_leftDiniSlope (hF : Measurable (Function.uncurry F))
    (hm : ∀ i, Monotone (F i)) (hL : ∀ i, LipschitzWith 1 (F i)) :
    Measurable (fun z : ι × ℝ => leftDiniSlope (F z.1) z.2) := by
  let G (i : ι) (x : ℝ) := -F i (-x)
  have hflip : Measurable (fun z : ι × ℝ => (z.1, -z.2)) := measurable_fst.prodMk measurable_snd.neg
  have hG : Measurable (Function.uncurry G) := (hF.comp hflip).neg
  have hright := measurable_rightDiniSlope hG (fun i => reflected_monotone (hm i))
    (fun i => reflected_lipschitz (hL i))
  have heq : (fun z : ι × ℝ => leftDiniSlope (F z.1) z.2) =
      (fun z : ι × ℝ => rightDiniSlope (G z.1) z.2) ∘ (fun z => (z.1, -z.2)) :=
    funext fun z => leftDiniSlope_reflect _ _
  exact heq ▸ hright.comp hflip

end LatticeGrowth
