module

public import LatticeGrowth.Analysis.DiniDerivative

/-! # The choice of side for an upper Dini slope -/

public section

open Set MeasureTheory

namespace LatticeGrowth

/-- The upper Dini slope of an interpolated function in `def:upper-differential`.
At the greatest support point use left secants. At every other point use right
secants. The formula also defines a representative outside the support. -/
@[expose] noncomputable def upperDiniSlopeOn (S : Set ℝ) (g : ℝ → ℝ) (v : ℝ) : ℝ := by
  classical
  exact if IsGreatest S v then leftDiniSlope g v else rightDiniSlope g v

theorem upperDiniSlopeOn_at_max {S : Set ℝ} (g : ℝ → ℝ) {v : ℝ} (hv : IsGreatest S v) :
    upperDiniSlopeOn S g v = leftDiniSlope g v := by simp [upperDiniSlopeOn, hv]

theorem upperDiniSlopeOn_of_lt {S : Set ℝ} (g : ℝ → ℝ) {v w : ℝ} (hw : w ∈ S) (h : v < w) :
    upperDiniSlopeOn S g v = rightDiniSlope g v := by
  have hn : ¬ IsGreatest S v := fun hv => h.not_ge (hv.2 hw)
  simp [upperDiniSlopeOn, hn]

theorem upperDiniSlopeOn_mem_Icc (S : Set ℝ) {g : ℝ → ℝ} (hm : Monotone g)
    (hL : LipschitzWith 1 g) (v : ℝ) : upperDiniSlopeOn S g v ∈ Icc (0 : ℝ) 1 := by
  classical
  unfold upperDiniSlopeOn
  split
  · exact leftDiniSlope_mem_Icc hm hL v
  · exact rightDiniSlope_mem_Icc hm hL v

/-- Joint measurability including the finite right-endpoint convention in
`eq:def-p`. The set where the left derivative is selected has at most one point. -/
theorem measurable_upperDiniSlopeOn {ι : Type*} [MeasurableSpace ι] (S : Set ℝ)
    {F : ι → ℝ → ℝ} (hF : Measurable (Function.uncurry F))
    (hm : ∀ i, Monotone (F i)) (hL : ∀ i, LipschitzWith 1 (F i)) :
    Measurable (fun z : ι × ℝ => upperDiniSlopeOn S (F z.1) z.2) := by
  classical
  have hs : {v | IsGreatest S v}.Subsingleton := fun _ h _ h' => h.unique h'
  exact Measurable.ite (hs.countable.measurableSet.preimage measurable_snd)
    (measurable_leftDiniSlope hF hm hL) (measurable_rightDiniSlope hF hm hL)

end LatticeGrowth
