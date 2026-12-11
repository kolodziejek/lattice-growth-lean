module

public import LatticeGrowth.Analysis.DiniDerivative
public import LatticeGrowth.Analysis.GapInterpolation
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One-sided slopes at gaps and accumulation points

Near a right-accumulation point, every sufficiently near complementary interval
is trapped between two nearby support points. An affine upper bound on the
endpoint values extends across the interval. From the left the same argument
uses an affine lower bound, since the secant denominator is negative.
-/

public section

open Set Filter Topology

namespace LatticeGrowth

private theorem gap_inside {S : Set ℝ} (hS : IsClosed S) {p x q : ℝ} (hp : p ∈ S)
    (hq : q ∈ S) (hx : x ∉ S) (hpx : p < x) (hxq : x < q) :
    ∃ a b, a ∈ S ∧ b ∈ S ∧ p ≤ a ∧ a < x ∧ x < b ∧ b ≤ q ∧ Disjoint (Ioo a b) S := by
  let L := S ∩ Iic x
  let R := S ∩ Ici x
  have ha := (hS.inter isClosed_Iic).isGreatest_csSup (s := L) ⟨p, hp, hpx.le⟩
    ⟨x, fun _ hy => hy.2⟩
  have hb := (hS.inter isClosed_Ici).isLeast_csInf (s := R) ⟨q, hq, hxq.le⟩
    ⟨x, fun _ hy => hy.2⟩
  have hax : sSup L < x := lt_of_le_of_ne ha.1.2 (fun h => hx (h ▸ ha.1.1))
  have hxb : x < sInf R := lt_of_le_of_ne hb.1.2 (fun h => hx (h ▸ hb.1.1))
  refine ⟨_, _, ha.1.1, hb.1.1, ha.2 ⟨hp,hpx.le⟩, hax, hxb, hb.2 ⟨hq,hxq.le⟩, ?_⟩
  refine disjoint_left.2 fun z hz hzS => ?_
  rcases le_total z x with h | h
  · exact hz.1.not_ge (ha.2 ⟨hzS,h⟩)
  · exact hz.2.not_ge (hb.2 ⟨hzS,h⟩)

private theorem chord_identity {S : Set ℝ} (f : ℝ → ℝ)
    {a b x : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hgap : Disjoint (Ioo a b) S)
    (hax : a < x) (hxb : x < b) :
    (b-a)*gapInterpolate S f x = (b-x)*f a + (x-a)*f b := by
  rw [gapInterpolate_eq_affine f ha hb hgap ⟨hax.le,hxb.le⟩]
  field_simp [sub_ne_zero.mpr (hax.trans hxb).ne']
  ring

private theorem right_eventually_secant_le {S : Set ℝ} (f : ℝ → ℝ) (hS : IsClosed S) {v : ℝ} (hv : v ∈ S)
    (hacc : ∃ᶠ x in 𝓝[>] v, x ∈ S) (k : ℝ) :
    (∀ᶠ x in 𝓝[>] v, (gapInterpolate S f x-gapInterpolate S f v)/(x-v) ≤ k) ↔
      ∀ᶠ x in 𝓝[Ioi v ∩ S] v, (f x-f v)/(x-v) ≤ k := by
  rw [nhdsWithin_inter', eventually_inf_principal]
  constructor
  · intro h
    filter_upwards [h] with x hx hxS
    simpa only [gapInterpolate_eq_of_mem f hxS, gapInterpolate_eq_of_mem f hv] using hx
  · intro h
    obtain ⟨t,hvt,ht⟩ := (nhdsGT_basis v).eventually_iff.mp h
    obtain ⟨q,hq,hvq,hqt⟩ := (hacc.and_eventually (Ioo_mem_nhdsGT hvt)).exists
    refine (nhdsGT_basis v).eventually_iff.mpr ⟨q,hvq,fun x hx => ?_⟩
    by_cases hxS : x ∈ S
    · simpa only [gapInterpolate_eq_of_mem f hxS, gapInterpolate_eq_of_mem f hv] using ht ⟨hx.1,hx.2.trans hqt⟩ hxS
    obtain ⟨p,hp,hvp,hpx⟩ := (hacc.and_eventually (Ioo_mem_nhdsGT hx.1)).exists
    obtain ⟨a,b,ha,hb,hpa,hax,hxb,hbq,hgap⟩ := gap_inside hS hp hq hxS hpx hx.2
    have hva := hvp.trans_le hpa
    have hvb := hx.1.trans hxb
    have hfa := (div_le_iff₀ (sub_pos.mpr hva)).mp (ht ⟨hva,hax.trans (hx.2.trans hqt)⟩ ha)
    have hfb := (div_le_iff₀ (sub_pos.mpr hvb)).mp (ht ⟨hvb,hbq.trans_lt hqt⟩ hb)
    rw [gapInterpolate_eq_of_mem f hv, div_le_iff₀ (sub_pos.mpr hx.1)]
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr (hax.trans hxb))).mp
    nlinarith only [chord_identity f ha hb hgap hax hxb,
      mul_nonneg (sub_nonneg.mpr hxb.le) (sub_nonneg.mpr hfa),
      mul_nonneg (sub_nonneg.mpr hax.le) (sub_nonneg.mpr hfb)]

private theorem left_eventually_secant_le {S : Set ℝ} (f : ℝ → ℝ) (hS : IsClosed S) {v : ℝ} (hv : v ∈ S)
    (hacc : ∃ᶠ x in 𝓝[<] v, x ∈ S) (k : ℝ) :
    (∀ᶠ x in 𝓝[<] v, (gapInterpolate S f x-gapInterpolate S f v)/(x-v) ≤ k) ↔
      ∀ᶠ x in 𝓝[Iio v ∩ S] v, (f x-f v)/(x-v) ≤ k := by
  rw [nhdsWithin_inter', eventually_inf_principal]
  constructor
  · intro h
    filter_upwards [h] with x hx hxS
    simpa only [gapInterpolate_eq_of_mem f hxS, gapInterpolate_eq_of_mem f hv] using hx
  · intro h
    obtain ⟨t,htv,ht⟩ := (nhdsLT_basis v).eventually_iff.mp h
    obtain ⟨p,hp,htp,hpv⟩ := (hacc.and_eventually (Ioo_mem_nhdsLT htv)).exists
    refine (nhdsLT_basis v).eventually_iff.mpr ⟨p,hpv,fun x hx => ?_⟩
    by_cases hxS : x ∈ S
    · simpa only [gapInterpolate_eq_of_mem f hxS, gapInterpolate_eq_of_mem f hv] using ht ⟨htp.trans hx.1,hx.2⟩ hxS
    obtain ⟨q,hq,hxq,hqv⟩ := (hacc.and_eventually (Ioo_mem_nhdsLT hx.2)).exists
    obtain ⟨a,b,ha,hb,hpa,hax,hxb,hbq,hgap⟩ := gap_inside hS hp hq hxS hx.1 hxq
    have hav := hax.trans hx.2
    have hbv := hbq.trans_lt hqv
    have hfa := (div_le_iff_of_neg (sub_neg.mpr hav)).mp (ht ⟨htp.trans_le hpa,hav⟩ ha)
    have hfb := (div_le_iff_of_neg (sub_neg.mpr hbv)).mp (ht ⟨(htp.trans hx.1).trans hxb,hbv⟩ hb)
    rw [gapInterpolate_eq_of_mem f hv, div_le_iff_of_neg (sub_neg.mpr hx.2)]
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr (hax.trans hxb))).mp
    nlinarith only [chord_identity f ha hb hgap hax hxb,
      mul_nonneg (sub_nonneg.mpr hxb.le) (sub_nonneg.mpr hfa),
      mul_nonneg (sub_nonneg.mpr hax.le) (sub_nonneg.mpr hfb)]

/-- At the left endpoint of a gap, the upper right slope is the secant to its
immediate successor (`lem:slope-regularity`, part (i)). -/
theorem rightDiniSlope_gapInterpolate_of_gap {S : Set ℝ} (f : ℝ → ℝ) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a < b) (hgap : Disjoint (Ioo a b) S) :
    rightDiniSlope (gapInterpolate S f) a = (f b-f a)/(b-a) := by
  refine (limsup_congr (v := fun _ => (f b-f a)/(b-a)) ?_).trans (limsup_const _)
  filter_upwards [Ioo_mem_nhdsGT hab] with x hx
  rw [gapInterpolate_eq_affine f ha hb hgap ⟨hx.1.le,hx.2.le⟩, gapInterpolate_eq_of_mem f ha]
  field_simp [sub_ne_zero.mpr hx.1.ne']
  ring

/-- At the right endpoint of a gap, the upper left slope is the secant to its
immediate predecessor (`lem:slope-regularity`, finite-right-endpoint case). -/
theorem leftDiniSlope_gapInterpolate_of_gap {S : Set ℝ} (f : ℝ → ℝ) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a < b) (hgap : Disjoint (Ioo a b) S) :
    leftDiniSlope (gapInterpolate S f) b = (f b-f a)/(b-a) := by
  refine (limsup_congr (v := fun _ => (f b-f a)/(b-a)) ?_).trans (limsup_const _)
  filter_upwards [Ioo_mem_nhdsLT hab] with x hx
  rw [gapInterpolate_eq_affine f ha hb hgap ⟨hx.1.le,hx.2.le⟩, gapInterpolate_eq_of_mem f hb]
  field_simp [sub_ne_zero.mpr hab.ne', sub_ne_zero.mpr hx.2.ne]
  ring

/-- The immediate successor in `lem:slope-regularity` is the infimum of all
strictly larger support points. Closedness puts it back in the support. -/
theorem rightDiniSlope_gapInterpolate_of_lt_sInf {S : Set ℝ} (f : ℝ → ℝ) (hS : IsClosed S)
    {v : ℝ} (hv : v ∈ S) (hne : (S ∩ Ioi v).Nonempty) (h : v < sInf (S ∩ Ioi v)) :
    rightDiniSlope (gapInterpolate S f) v =
      (f (sInf (S ∩ Ioi v)) - f v) / (sInf (S ∩ Ioi v) - v) := by
  have hbd : BddBelow (S ∩ Ioi v) := ⟨v, fun _ hx => hx.2.le⟩
  have hm := csInf_mem_closure hne hbd
  have hb : sInf (S ∩ Ioi v) ∈ S := (closure_minimal inter_subset_left hS) hm
  exact rightDiniSlope_gapInterpolate_of_gap f hv hb h (disjoint_left.2 fun _ hx hxS =>
    hx.2.not_ge (csInf_le hbd ⟨hxS,hx.1⟩))

/-- The predecessor formula at a finite right endpoint in `lem:slope-regularity`.
It also holds for a left-isolated point elsewhere in the support. -/
theorem leftDiniSlope_gapInterpolate_of_sSup_lt {S : Set ℝ} (f : ℝ → ℝ) (hS : IsClosed S)
    {v : ℝ} (hv : v ∈ S) (hne : (S ∩ Iio v).Nonempty) (h : sSup (S ∩ Iio v) < v) :
    leftDiniSlope (gapInterpolate S f) v =
      (f v - f (sSup (S ∩ Iio v))) / (v - sSup (S ∩ Iio v)) := by
  have hbd : BddAbove (S ∩ Iio v) := ⟨v, fun _ hx => hx.2.le⟩
  have hm := csSup_mem_closure hne hbd
  have ha : sSup (S ∩ Iio v) ∈ S := (closure_minimal inter_subset_left hS) hm
  exact leftDiniSlope_gapInterpolate_of_gap f ha hv h (disjoint_left.2 fun _ hx hxS =>
    hx.1.not_ge (le_csSup hbd ⟨hxS,hx.2⟩))

/-- At a right-accumulation point the upper right Dini slope of the interpolation
equals the limsup of the original secants along the support (`lem:slope-regularity`, part (ii)). -/
theorem rightDiniSlope_gapInterpolate_of_frequently_mem {S : Set ℝ} (f : ℝ → ℝ) (hS : IsClosed S)
    {v : ℝ} (hv : v ∈ S) (hacc : ∃ᶠ x in 𝓝[>] v, x ∈ S) :
    rightDiniSlope (gapInterpolate S f) v =
      limsup (fun x => (f x-f v)/(x-v)) (𝓝[Ioi v ∩ S] v) := by
  rw [rightDiniSlope, limsup_eq, limsup_eq]
  exact congrArg sInf (Set.ext fun k => right_eventually_secant_le f hS hv hacc k)

/-- At a left-accumulation point the upper left slope equals the limsup along
the support, including the terminal point of `lem:slope-regularity`. -/
theorem leftDiniSlope_gapInterpolate_of_frequently_mem {S : Set ℝ} (f : ℝ → ℝ) (hS : IsClosed S)
    {v : ℝ} (hv : v ∈ S) (hacc : ∃ᶠ x in 𝓝[<] v, x ∈ S) :
    leftDiniSlope (gapInterpolate S f) v =
      limsup (fun x => (f x-f v)/(x-v)) (𝓝[Iio v ∩ S] v) := by
  rw [leftDiniSlope, limsup_eq, limsup_eq]
  exact congrArg sInf (Set.ext fun k => left_eventually_secant_le f hS hv hacc k)

end LatticeGrowth
