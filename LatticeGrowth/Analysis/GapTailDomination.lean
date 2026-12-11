module

public import LatticeGrowth.Probability.GapKernel
import Mathlib.Tactic.Linarith

/-! # Tail domination for a difference of independent variables -/

public section

open Set MeasureTheory

namespace LatticeGrowth

/-- Two lower rays are nested, even when one ray is closed and the other open. -/
private theorem lowerRay_product_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a b : ℝ) (P : ℝ → Prop) (hP : ∀ z, P z ↔ z < b) :
    μ (Iic a) * μ {z | P z} ≤ μ {z | P z ∧ z ≤ a} := by
  by_cases hab : a < b
  · exact (mul_le_of_le_one_right' prob_le_one).trans (measure_mono
      (fun z hz => ⟨(hP z).mpr (hz.trans_lt hab), hz⟩))
  · exact (mul_le_of_le_one_left' prob_le_one).trans (measure_mono
      (fun z hz => ⟨hz, ((hP z).mp hz).le.trans (le_of_not_gt hab)⟩))

/-- Cross-multiplied form of `eq:convexity-tail-domination`. Conditioning on the first
coordinate leaves two nested lower rays in the second coordinate. -/
theorem gap_tail_domination (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t y : ℝ) : ν (Iic y) * gapLaw μ ν (Ioi t) ≤
      (μ.prod ν) {p | t < p.1-p.2 ∧ p.2 ≤ y} := by
  have hg : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
  rw [gapLaw_eq_map, Measure.map_apply hg measurableSet_Ioi,
    Measure.prod_apply (hg measurableSet_Ioi),
    Measure.prod_apply (s := {p : ℝ × ℝ | t < p.1-p.2 ∧ p.2 ≤ y}) ((measurableSet_lt measurable_const hg).inter
      (measurableSet_le measurable_snd measurable_const)),
    ← lintegral_const_mul' _ _ (measure_ne_top ν _)]
  exact lintegral_mono fun x => lowerRay_product_le ν y (x-t) (fun z => t < x-z)
    (fun z => by constructor <;> intro h <;> linarith)

/-- Reflected tail domination. Conditioning on the second coordinate leaves
two nested lower rays in the first coordinate. -/
theorem gap_left_tail_domination (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t x : ℝ) : μ (Iic x) * gapLaw μ ν (Iio t) ≤
      (μ.prod ν) {p | p.1-p.2 < t ∧ p.1 ≤ x} := by
  have hg : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
  rw [gapLaw_eq_map, Measure.map_apply hg measurableSet_Iio,
    Measure.prod_apply_symm (hg measurableSet_Iio),
    Measure.prod_apply_symm (s := {p : ℝ × ℝ | p.1-p.2 < t ∧ p.1 ≤ x}) ((measurableSet_lt hg measurable_const).inter
      (measurableSet_le measurable_fst measurable_const)),
    ← lintegral_const_mul' _ _ (measure_ne_top μ _)]
  exact lintegral_mono fun y => lowerRay_product_le μ x (t+y) (fun z => z-y < t)
    (fun z => by constructor <;> intro h <;> linarith)

end LatticeGrowth
