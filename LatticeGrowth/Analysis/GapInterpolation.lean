module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Monotone
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Affine interpolation on the gaps of a closed real set

The endpoint projections coincide on the set and on each unbounded complementary
ray. On a bounded gap they pick its two endpoints. -/

public section

open Set MeasureTheory

namespace LatticeGrowth

noncomputable section

private def lowerEndpoint (S : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if (S ∩ Iic x).Nonempty then sSup (S ∩ Iic x) else sInf S

private def upperEndpoint (S : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if (S ∩ Ici x).Nonempty then sInf (S ∩ Ici x) else sSup S

private theorem lowerEndpoint_eq {S : Set ℝ} {a x : ℝ} (h : IsGreatest (S ∩ Iic x) a) :
    lowerEndpoint S x = a := by simp [lowerEndpoint, h.nonempty, h.csSup_eq]

private theorem upperEndpoint_eq {S : Set ℝ} {b x : ℝ} (h : IsLeast (S ∩ Ici x) b) :
    upperEndpoint S x = b := by simp [upperEndpoint, h.nonempty, h.csInf_eq]

/-- Affine interpolation between consecutive points of `S`, constant along
unbounded complementary rays. -/
def gapInterpolate (S : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let a := lowerEndpoint S x
  let b := upperEndpoint S x
  f a + (x-a)*((f b-f a)/(b-a))

theorem gapInterpolate_eq_of_mem {S : Set ℝ} (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ S) :
    gapInterpolate S f x = f x := by
  have ha : IsGreatest (S ∩ Iic x) x := ⟨⟨hx, le_rfl⟩, fun _ h => h.2⟩
  simp [gapInterpolate, lowerEndpoint_eq ha]

theorem gapInterpolate_eq_of_le_isLeast {S : Set ℝ} (f : ℝ → ℝ) {b x : ℝ}
    (hb : IsLeast S b) (hx : x ≤ b) : gapInterpolate S f x = f b := by
  rcases hx.eq_or_lt with rfl | h
  · exact gapInterpolate_eq_of_mem f hb.1
  have he : ¬ (S ∩ Iic x).Nonempty := fun ⟨s, hs⟩ => h.not_ge ((hb.2 hs.1).trans hs.2)
  have hi : IsLeast (S ∩ Ici x) b := ⟨⟨hb.1, h.le⟩, fun _ hs => hb.2 hs.1⟩
  simp [gapInterpolate, lowerEndpoint, he, hb.csInf_eq, upperEndpoint_eq hi]

theorem gapInterpolate_eq_of_isGreatest_le {S : Set ℝ} (f : ℝ → ℝ) {a x : ℝ}
    (ha : IsGreatest S a) (hx : a ≤ x) : gapInterpolate S f x = f a := by
  rcases hx.eq_or_lt with rfl | h
  · exact gapInterpolate_eq_of_mem f ha.1
  have he : ¬ (S ∩ Ici x).Nonempty := fun ⟨s, hs⟩ => h.not_ge (hs.2.trans (ha.2 hs.1))
  have hi : IsGreatest (S ∩ Iic x) a := ⟨⟨ha.1, h.le⟩, fun _ hs => ha.2 hs.1⟩
  simp [gapInterpolate, upperEndpoint, he, ha.csSup_eq, lowerEndpoint_eq hi]

theorem gapInterpolate_eq_affine {S : Set ℝ} (f : ℝ → ℝ) {a b x : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hgap : Disjoint (Ioo a b) S) (hx : x ∈ Icc a b) :
    gapInterpolate S f x = f a + (x-a)*((f b-f a)/(b-a)) := by
  rcases hx.1.eq_or_lt with rfl | hax
  · simp [gapInterpolate_eq_of_mem f ha]
  rcases hx.2.eq_or_lt with rfl | hxb
  · rw [gapInterpolate_eq_of_mem f hb]
    field_simp [sub_ne_zero.mpr hax.ne']
    ring
  have hl : IsGreatest (S ∩ Iic x) a := by
    refine ⟨⟨ha, hax.le⟩, fun s hs => le_of_not_gt fun h => ?_⟩
    exact Set.disjoint_left.mp hgap ⟨h, hs.2.trans_lt hxb⟩ hs.1
  have hr : IsLeast (S ∩ Ici x) b := by
    refine ⟨⟨hb, hxb.le⟩, fun s hs => le_of_not_gt fun h => ?_⟩
    exact Set.disjoint_left.mp hgap ⟨hax.trans_le hs.2, h⟩ hs.1
  simp only [gapInterpolate, lowerEndpoint_eq hl, upperEndpoint_eq hr]

private theorem below_of_no_left {S : Set ℝ} {x : ℝ} (h : ¬ (S ∩ Iic x).Nonempty) :
    x ∈ lowerBounds S :=
  fun _ hs => le_of_not_gt fun h' => h ⟨_, hs, h'.le⟩

private theorem above_of_no_right {S : Set ℝ} {x : ℝ} (h : ¬ (S ∩ Ici x).Nonempty) :
    x ∈ upperBounds S :=
  fun _ hs => le_of_not_gt fun h' => h ⟨_, hs, h'.le⟩

private theorem lowerEndpoint_mem {S : Set ℝ} (hc : IsClosed S) (hne : S.Nonempty) (x : ℝ) :
    lowerEndpoint S x ∈ S := by
  classical
  unfold lowerEndpoint
  split_ifs with h
  · exact ((hc.inter isClosed_Iic).csSup_mem h ⟨x, fun _ hs => hs.2⟩).1
  · exact hc.csInf_mem hne ⟨x, below_of_no_left h⟩

private theorem upperEndpoint_mem {S : Set ℝ} (hc : IsClosed S) (hne : S.Nonempty) (x : ℝ) :
    upperEndpoint S x ∈ S := by
  classical
  unfold upperEndpoint
  split_ifs with h
  · exact ((hc.inter isClosed_Ici).csInf_mem h ⟨x, fun _ hs => hs.2⟩).1
  · exact hc.csSup_mem hne ⟨x, above_of_no_right h⟩

/-- Only the values on the closed set enter its interpolant. -/
theorem gapInterpolate_congr {S : Set ℝ} {f g : ℝ → ℝ} (hc : IsClosed S) (hne : S.Nonempty)
    (h : EqOn f g S) : gapInterpolate S f = gapInterpolate S g := by
  funext x
  simp only [gapInterpolate, h (lowerEndpoint_mem hc hne x), h (upperEndpoint_mem hc hne x)]

private theorem lowerEndpoint_mono (S : Set ℝ) : Monotone (lowerEndpoint S) := by
  classical
  intro x y hxy
  have hsub : S ∩ Iic x ⊆ S ∩ Iic y := inter_subset_inter_right _ (Iic_subset_Iic.mpr hxy)
  by_cases hx : (S ∩ Iic x).Nonempty
  · simpa [lowerEndpoint, hx, hx.mono hsub] using
      (csSup_le_csSup (show BddAbove (S ∩ Iic y) from ⟨y, fun _ hs => hs.2⟩) hx hsub)
  · by_cases hy : (S ∩ Iic y).Nonempty
    · have hs := hy.choose_spec
      simpa [lowerEndpoint, hx, hy] using
        (csInf_le ⟨x, below_of_no_left hx⟩ hs.1).trans
          (le_csSup (show BddAbove (S ∩ Iic y) from ⟨y, fun _ ht => ht.2⟩) hs)
    · simp [lowerEndpoint, hx, hy]

private theorem upperEndpoint_mono (S : Set ℝ) : Monotone (upperEndpoint S) := by
  classical
  intro x y hxy
  have hsub : S ∩ Ici y ⊆ S ∩ Ici x := inter_subset_inter_right _ (Ici_subset_Ici.mpr hxy)
  by_cases hy : (S ∩ Ici y).Nonempty
  · simpa [upperEndpoint, hy, hy.mono hsub] using
      (csInf_le_csInf (show BddBelow (S ∩ Ici x) from ⟨x, fun _ hs => hs.2⟩) hy hsub)
  · by_cases hx : (S ∩ Ici x).Nonempty
    · have hs := hx.choose_spec
      simpa [upperEndpoint, hx, hy] using
        (csInf_le (show BddBelow (S ∩ Ici x) from ⟨x, fun _ ht => ht.2⟩) hs).trans
          (le_csSup ⟨y, above_of_no_right hy⟩ hs.1)
    · simp [upperEndpoint, hx, hy]

/-- Joint measurability for a family measurable in its parameter and continuous
on the closed set in its spatial argument. Values off the set are unrestricted. -/
theorem measurable_gapInterpolate {U : Type*} [MeasurableSpace U] {S : Set ℝ}
    (hc : IsClosed S) (hne : S.Nonempty) (F : U → ℝ → ℝ)
    (hF : ∀ s ∈ S, Measurable (fun u => F u s)) (hcont : ∀ u, ContinuousOn (F u) S) :
    Measurable (fun p : U × ℝ => gapInterpolate S (F p.1) p.2) := by
  have h : Measurable (fun p : S × U => F p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (s : S) (u : U) => F u s)
      (fun u => continuousOn_iff_continuous_domRestrict.mp (hcont u)) (fun s => hF s s.2)
  have he (e : ℝ → ℝ) (hm : Monotone e) (hmem : ∀ x, e x ∈ S) :
      Measurable (fun p : U × ℝ => F p.1 (e p.2)) :=
    h.comp (((hm.measurable.comp measurable_snd).subtype_mk (h := fun p : U × ℝ => hmem p.2)).prodMk
      measurable_fst)
  have hl := he _ (lowerEndpoint_mono S) (lowerEndpoint_mem hc hne)
  have hr := he _ (upperEndpoint_mono S) (upperEndpoint_mem hc hne)
  have ha : Measurable (fun p : U × ℝ => lowerEndpoint S p.2) :=
    (lowerEndpoint_mono S).measurable.comp measurable_snd
  have hb : Measurable (fun p : U × ℝ => upperEndpoint S p.2) :=
    (upperEndpoint_mono S).measurable.comp measurable_snd
  exact hl.add ((measurable_snd.sub ha).mul ((hr.sub hl).div (hb.sub ha)))

/-- Bounds on an interval containing no interior support point. The interval
either lies on an exterior ray or lies in one closed bounded gap. -/
private theorem increment_on_gap {S : Set ℝ} {f : ℝ → ℝ} (hc : IsClosed S) (hne : S.Nonempty)
    (hf : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → f b - f a ∈ Icc 0 (b-a))
    {x y : ℝ} (hxy : x ≤ y) (hgap : Disjoint (Ioo x y) S) :
    gapInterpolate S f y - gapInterpolate S f x ∈ Icc 0 (y-x) := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  have hor (s : ℝ) (hs : s ∈ S) : s ≤ x ∨ y ≤ s := by
    by_contra! h
    exact Set.disjoint_left.mp hgap ⟨h.1, h.2⟩ hs
  by_cases hL : (S ∩ Iic x).Nonempty
  · by_cases hR : (S ∩ Ici y).Nonempty
    · let a := sSup (S ∩ Iic x)
      let b := sInf (S ∩ Ici y)
      have ha : IsGreatest (S ∩ Iic x) a :=
        (hc.inter isClosed_Iic).isGreatest_csSup hL ⟨x, fun _ hs => hs.2⟩
      have hb : IsLeast (S ∩ Ici y) b :=
        (hc.inter isClosed_Ici).isLeast_csInf hR ⟨y, fun _ hs => hs.2⟩
      have hgap' : Disjoint (Ioo a b) S := by
        intro T hT hS s hs
        rcases hor s (hS hs) with hl | hr
        · exact (hT hs).1.not_ge (ha.2 ⟨hS hs, hl⟩)
        · exact (hT hs).2.not_ge (hb.2 ⟨hS hs, hr⟩)
      have hab : a < b := (ha.1.2.trans_lt hxy).trans_le hb.1.2
      have hinc := hf a ha.1.1 b hb.1.1 hab.le
      have h₀ : 0 ≤ (f b - f a)/(b-a) := div_nonneg hinc.1 (sub_nonneg.mpr hab.le)
      have h₁ : (f b - f a)/(b-a) ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr hinc.2
      rw [gapInterpolate_eq_affine f ha.1.1 hb.1.1 hgap' ⟨ha.1.2.trans hxy.le, hb.1.2⟩,
        gapInterpolate_eq_affine f ha.1.1 hb.1.1 hgap' ⟨ha.1.2, hxy.le.trans hb.1.2⟩]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) h₀]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr h₁)]
    · have hbound : x ∈ upperBounds S := fun s hs =>
        (hor s hs).resolve_right (fun h => hR ⟨s, hs, h⟩)
      have ha := hc.isGreatest_csSup hne ⟨x, hbound⟩
      have hax := hbound ha.1
      rw [gapInterpolate_eq_of_isGreatest_le f ha (hax.trans hxy.le),
        gapInterpolate_eq_of_isGreatest_le f ha hax]
      simp [hxy.le]
  · have hbound : y ∈ lowerBounds S := fun s hs =>
      (hor s hs).resolve_left (fun h => hL ⟨s, hs, h⟩)
    have hb := hc.isLeast_csInf hne ⟨y, hbound⟩
    have hyb := hbound hb.1
    rw [gapInterpolate_eq_of_le_isLeast f hb hyb,
      gapInterpolate_eq_of_le_isLeast f hb (hxy.le.trans hyb)]
    simp [hxy.le]

/-- Global increment bounds from the corresponding bounds on the closed set.
The first and last support points in a test interval split it into two
gap segments and one increment controlled by the original data. -/
theorem gapInterpolate_increment {S : Set ℝ} {f : ℝ → ℝ} (hc : IsClosed S) (hne : S.Nonempty)
    (hf : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → f b - f a ∈ Icc 0 (b-a))
    {x y : ℝ} (hxy : x ≤ y) : gapInterpolate S f y - gapInterpolate S f x ∈ Icc 0 (y-x) := by
  by_cases h : (S ∩ Icc x y).Nonempty
  · let a := sInf (S ∩ Icc x y)
    let b := sSup (S ∩ Icc x y)
    have ha : IsLeast (S ∩ Icc x y) a :=
      (hc.inter isClosed_Icc).isLeast_csInf h ⟨x, fun _ hs => hs.2.1⟩
    have hb : IsGreatest (S ∩ Icc x y) b :=
      (hc.inter isClosed_Icc).isGreatest_csSup h ⟨y, fun _ hs => hs.2.2⟩
    have hL : Disjoint (Ioo x a) S := Set.disjoint_left.mpr fun s hs hS =>
      hs.2.not_ge (ha.2 ⟨hS, hs.1.le, hs.2.le.trans ha.1.2.2⟩)
    have hR : Disjoint (Ioo b y) S := Set.disjoint_left.mpr fun s hs hS =>
      hs.1.not_ge (hb.2 ⟨hS, hb.1.2.1.trans hs.1.le, hs.2.le⟩)
    obtain ⟨hL₀, hL₁⟩ := increment_on_gap hc hne hf ha.1.2.1 hL
    obtain ⟨hR₀, hR₁⟩ := increment_on_gap hc hne hf hb.1.2.2 hR
    rw [gapInterpolate_eq_of_mem f ha.1.1] at hL₀ hL₁
    rw [gapInterpolate_eq_of_mem f hb.1.1] at hR₀ hR₁
    obtain ⟨hm₀, hm₁⟩ := hf a ha.1.1 b hb.1.1 (ha.2 hb.1)
    constructor <;> linarith
  · exact increment_on_gap hc hne hf hxy (Set.disjoint_left.mpr fun s hs hS =>
      h ⟨s, hS, hs.1.le, hs.2.le⟩)

/-- Affine gap interpolation preserves monotonicity and the unit Lipschitz bound. -/
theorem monotone_lipschitzWith_gapInterpolate {S : Set ℝ} {f : ℝ → ℝ}
    (hc : IsClosed S) (hne : S.Nonempty) (hm : MonotoneOn f S) (hl : LipschitzOnWith 1 f S) :
    Monotone (gapInterpolate S f) ∧ LipschitzWith 1 (gapInterpolate S f) := by
  have hf (a : ℝ) (ha : a ∈ S) (b : ℝ) (hb : b ∈ S) (hab : a ≤ b) :
      f b - f a ∈ Icc 0 (b-a) := by
    have h := hm ha hb hab
    refine ⟨sub_nonneg.mpr h, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab),
      abs_of_nonneg (sub_nonneg.mpr h)] using hl.dist_le_mul b hb a ha
  have hi := fun {x y : ℝ} (h : x ≤ y) => gapInterpolate_increment hc hne hf h
  have hg : Monotone (gapInterpolate S f) := fun _ _ h => sub_nonneg.mp (hi h).1
  refine ⟨hg, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rcases le_total x y with h | h
  · simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (hg h))] using (hi h).2
  · simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (hg h))] using (hi h).2

end

end LatticeGrowth
