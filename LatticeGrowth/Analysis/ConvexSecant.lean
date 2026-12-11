module

public import Mathlib.Analysis.Convex.Deriv

/-! # One-sided supporting derivatives on a convex interval

At an included endpoint convexity by itself can give an infinite one-sided
slope. The bounded secants supplied by assumption M give finite limiting slopes
there as well as in the interior (`lem:convex-supporting-slopes`).
-/

public section

open Set Filter
open scoped Topology

namespace LatticeGrowth

variable {S : Set ℝ} {f : ℝ → ℝ} {x y : ℝ}

private theorem secant_eq_increment {p : ℝ} {w : ℝ} (hw : w ≠ x) :
    f x + p * (w-x) ≤ f w ↔ p * (w-x) ≤ slope f x w * (w-x) := by
  rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr hw)]
  constructor <;> intro h <;> linarith

/-- If a convex function has a point of its domain to the right of `x` and
its right secants are bounded below, its right derivative exists and supports
the function throughout the domain (`lem:convex-supporting-slopes`). -/
theorem exists_right_supporting_deriv (hc : ConvexOn ℝ S f) (hx : x ∈ S)
    (hy : y ∈ S) (hxy : x < y) (hb : BddBelow (slope f x '' Ioo x y)) :
    ∃ p, HasDerivWithinAt f p (Ioi x) x ∧ ∀ w ∈ S, f x + p * (w-x) ≤ f w := by
  have hI := (convex_iff_ordConnected.mp hc.1).out hx hy
  have hmem {z : ℝ} (hz : z ∈ Ioo x y) : z ∈ S \ {x} :=
    ⟨hI ⟨hz.1.le, hz.2.le⟩, hz.1.ne'⟩
  have ht := ((hc.slope_mono hx).mono (fun z hz => hmem hz)).tendsto_nhdsWithin_Ioo_right
    (Set.nonempty_Ioo.mpr hxy) hb
  refine ⟨sInf (slope f x '' Ioo x y), ?_, ?_⟩
  · simpa only [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self
      (show x ∉ Ioi x from lt_irrefl _)] using ht
  · intro w hw
    rcases lt_trichotomy x w with h | rfl | h
    · apply (secant_eq_increment h.ne').2
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h.le)
      apply le_of_tendsto ht
      filter_upwards [Ioo_mem_nhdsGT hxy, Ioo_mem_nhdsGT h] with z hz hz'
      exact hc.slope_mono hx (hmem hz) ⟨hw,h.ne'⟩ hz'.2.le
    · simp
    · apply (secant_eq_increment h.ne).2
      apply mul_le_mul_of_nonpos_right _ (sub_nonpos.mpr h.le)
      apply ge_of_tendsto ht
      filter_upwards [Ioo_mem_nhdsGT hxy] with z hz
      exact hc.slope_mono hx ⟨hw,h.ne⟩ (hmem hz) (h.trans hz.1).le

/-- At a finite upper endpoint the left derivative is supporting, provided
the left secants are bounded above (`lem:convex-supporting-slopes`). The same
statement holds at any point with a domain interval on its left. -/
theorem exists_left_supporting_deriv (hc : ConvexOn ℝ S f) (hx : x ∈ S)
    (hy : y ∈ S) (hyx : y < x) (hb : BddAbove (slope f x '' Ioo y x)) :
    ∃ p, HasDerivWithinAt f p (Iio x) x ∧ ∀ w ∈ S, f x + p * (w-x) ≤ f w := by
  have hI := (convex_iff_ordConnected.mp hc.1).out hy hx
  have hmem {z : ℝ} (hz : z ∈ Ioo y x) : z ∈ S \ {x} :=
    ⟨hI ⟨hz.1.le, hz.2.le⟩, hz.2.ne⟩
  have ht := ((hc.slope_mono hx).mono (fun z hz => hmem hz)).tendsto_nhdsWithin_Ioo_left
    (Set.nonempty_Ioo.mpr hyx) hb
  refine ⟨sSup (slope f x '' Ioo y x), ?_, ?_⟩
  · simpa only [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self
      (show x ∉ Iio x from lt_irrefl _)] using ht
  · intro w hw
    rcases lt_trichotomy x w with h | rfl | h
    · apply (secant_eq_increment h.ne').2
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h.le)
      apply le_of_tendsto ht
      filter_upwards [Ioo_mem_nhdsLT hyx] with z hz
      exact hc.slope_mono hx (hmem hz) ⟨hw,h.ne'⟩ (hz.2.trans h).le
    · simp
    · apply (secant_eq_increment h.ne).2
      apply mul_le_mul_of_nonpos_right _ (sub_nonpos.mpr h.le)
      apply ge_of_tendsto ht
      filter_upwards [Ioo_mem_nhdsLT hyx, Ioo_mem_nhdsLT h] with z hz hz'
      exact hc.slope_mono hx ⟨hw,h.ne⟩ (hmem hz) hz'.1.le

end LatticeGrowth
