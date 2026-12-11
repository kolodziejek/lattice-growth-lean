module

public import LatticeGrowth.Model.RegularVersion
public import LatticeGrowth.Model.Frontier
public import LatticeGrowth.Model.BoundaryCoupling
public import LatticeGrowth.Probability.TiltOrder
import Mathlib.Tactic.Linarith

/-! # Comparison of coupled lattice fields

The two heights use the same local update and the same bulk uniforms. Increasing the
horizontal boundary increments and decreasing the vertical boundary increments
orders their respective increments at every edge of the quadrant.
-/

public section

open MeasureTheory Set

namespace LatticeGrowth

/-- Order of all positively oriented edges in `lem:monotone`. -/
structure EdgeOrdered (H H' : ℕ → ℕ → ℝ) : Prop where
  horizontal_le : ∀ i j, horizontal H i j ≤ horizontal H' i j
  vertical_ge : ∀ i j, vertical H' i j ≤ vertical H i j

/-- The gap used by the local update, equivalently the difference of the two incoming
increments, inherits the edge order (`lem:monotone`). -/
theorem EdgeOrdered.gap_le {H H' : ℕ → ℕ → ℝ} (h : EdgeOrdered H H') (i j : ℕ) :
    H (i+1) j - H i (j+1) ≤ H' (i+1) j - H' i (j+1) := by
  rw [← incoming_gap, ← incoming_gap]
  exact sub_le_sub (h.horizontal_le i j) (h.vertical_ge i j)

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} {D : ConditionalUpdate μ ν}

/-- The two coordinates of the chosen update move in opposite directions on
attainable gaps under assumption M (`lem:monotone`). -/
private theorem localPair_ordered (hD : D.MonotoneOnGaps) {u v w : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ gapSet μ.support ν.support) (hw : w ∈ gapSet μ.support ν.support) (hvw : v ≤ w) :
    (localPair (D.theta u) v).1 ≤ (localPair (D.theta u) w).1 ∧
    (localPair (D.theta u) w).2 ≤ (localPair (D.theta u) v).2 := by
  rcases hvw.lt_or_eq with h | rfl
  · obtain ⟨hl, hΔ⟩ := hD u hu v hv w hw h
    change D.theta u v ≤ D.theta u w ∧ D.theta u w - w ≤ D.theta u v - v
    exact ⟨sub_nonneg.mp hl, by linarith⟩
  · exact ⟨le_rfl, le_rfl⟩

/-- Deterministic field comparison with common bulk levels and supported boundary
increments, including the boundary edges (`lem:monotone`). -/
theorem edgeOrdered_of_boundaries (hD : D.MonotoneOnGaps)
    (X Y X' Y' : ℕ → ℝ) (U : ℕ → ℕ → ℝ) (hU : ∀ i j, U i j ∈ Ioo (0 : ℝ) 1)
    (hX : ∀ i, X i ∈ μ.support) (hY : ∀ j, Y j ∈ ν.support)
    (hX' : ∀ i, X' i ∈ μ.support) (hY' : ∀ j, Y' j ∈ ν.support)
    (hb : ∀ i, X i ≤ X' i) (hl : ∀ j, Y' j ≤ Y j) :
    EdgeOrdered (height X Y (fun i j => D.theta (U i j)))
      (height X' Y' (fun i j => D.theta (U i j))) := by
  let R := fun i j => D.theta (U i j)
  let H := height X Y R
  let H' := height X' Y' R
  have bound : PreservesEdges R μ.support ν.support := D.preservesEdges U hU
  have gap {x y : ℝ} (hx : x ∈ μ.support) (hy : y ∈ ν.support) :
      x-y ∈ gapSet μ.support ν.support := by
    rw [gapSet_eq_image_sub]
    exact ⟨(x,y), ⟨hx,hy⟩, rfl⟩
  have step (i j : ℕ) (hx : horizontal H i j ≤ horizontal H' i j)
      (hy : vertical H' i j ≤ vertical H i j) :
      horizontal H i (j+1) ≤ horizontal H' i (j+1) ∧ vertical H' (i+1) j ≤ vertical H (i+1) j := by
    have hm := incoming_mem X Y R hX hY bound i j
    have hm' := incoming_mem X' Y' R hX' hY' bound i j
    have hs := localPair_ordered hD (hU i j) (gap hm.1 hm.2) (gap hm'.1 hm'.2) (sub_le_sub hx hy)
    change (localPair (R i j) _).1 ≤ (localPair (R i j) _).1 ∧
      (localPair (R i j) _).2 ≤ (localPair (R i j) _).2 at hs
    rwa [← paired_update, ← paired_update] at hs
  let rec out (i j : ℕ) :
      horizontal H i (j+1) ≤ horizontal H' i (j+1) ∧ vertical H' (i+1) j ≤ vertical H (i+1) j := by
    apply step
    · cases j with
      | zero => simpa [H,H'] using hb i
      | succ j => exact (out i j).1
    · cases i with
      | zero => simpa [H,H'] using hl j
      | succ i => exact (out i j).2
  termination_by i + j
  constructor
  · intro i j
    cases j with
    | zero => simpa [H,H'] using hb i
    | succ j => exact (out i j).1
  · intro i j
    cases i with
    | zero => simpa [H,H'] using hl j
    | succ i => exact (out i j).2

private theorem inputHeight_quantile_environment (α β : Measure ℝ) (ω : InputSite → ℝ) :
    D.inputHeight (boundaryQuantileEnvironment α β ω) =
      height (fun i => lowerQuantile α (ω (.bottom i)))
        (fun j => lowerQuantile β (ω (.left j))) (fun i j => D.theta (ω (.bulk i j))) := rfl

/-- Edge and gap comparison in the common-uniform coupling
(`cor:tilt-monotonicity`). Each field uses the original bulk update. The two
admissible tilts may be chosen independently on the two axes. -/
theorem edgeOrdered_of_tilts [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hD : D.MonotoneOnGaps) {a b a' b' : ℝ} (haa : a ≤ a') (hbb : b' ≤ b)
    (ha : Integrable (fun x => Real.exp (a*x)) μ)
    (hb : Integrable (fun y => Real.exp (b*y)) ν)
    (ha' : Integrable (fun x => Real.exp (a'*x)) μ)
    (hb' : Integrable (fun y => Real.exp (b'*y)) ν) :
    ∀ᵐ ω ∂uniformInputMeasure,
      EdgeOrdered
        (D.inputHeight (boundaryQuantileEnvironment
          (μ.tilted (fun x => a*x)) (ν.tilted (fun y => b*y)) ω))
        (D.inputHeight (boundaryQuantileEnvironment
          (μ.tilted (fun x => a'*x)) (ν.tilted (fun y => b'*y)) ω)) := by
  filter_upwards [ae_inputLevels] with ω hω
  have supp (η : Measure ℝ) [IsProbabilityMeasure η] (r : ℝ)
      (hr : Integrable (fun x => Real.exp (r*x)) η) (s : InputSite) :
      lowerQuantile (η.tilted (fun x => r*x)) (ω s) ∈ η.support := by
    have := isProbabilityMeasure_tilted hr
    exact (tilted_absolutelyContinuous _ _).support_mono (lowerQuantile_mem_support _ (hω s))
  rw [inputHeight_quantile_environment, inputHeight_quantile_environment]
  apply edgeOrdered_of_boundaries hD
  · exact fun i j => hω (.bulk i j)
  · exact fun i => supp μ a ha (.bottom i)
  · exact fun j => supp ν b hb (.left j)
  · exact fun i => supp μ a' ha' (.bottom i)
  · exact fun j => supp ν b' hb' (.left j)
  · exact fun i => lowerQuantile_tilted_mono μ haa ha ha' (hω (.bottom i))
  · exact fun j => lowerQuantile_tilted_mono ν hbb hb' hb (hω (.left j))

end ConditionalUpdate
end LatticeGrowth
