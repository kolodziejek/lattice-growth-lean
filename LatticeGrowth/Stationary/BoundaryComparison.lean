module

public import LatticeGrowth.Analysis.SupportingSlope
public import LatticeGrowth.Model.HeightMonotonicity
public import LatticeGrowth.Stationary.TransitionField

/-! # Two-sided comparison for a change of boundary data

A supporting slope gives a linear inequality at each interior cell. Evaluating
that inequality recursively along a path compares the endpoint height difference
to the mean boundary difference at the first axis vertex reached backwards.
-/

public section

open MeasureTheory Set
open scoped unitInterval

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} {D : ConditionalUpdate μ ν}
local notation "S" => gapSet μ.support ν.support

private theorem expected_exit_difference_le {route : ℝ × ℝ → I}
    (hs : ∀ {u v w : ℝ}, u ∈ Ioo (0 : ℝ) 1 → v ∈ S → w ∈ S →
      D.theta u v + (route (u,v)).val * (w - v) ≤ D.theta u w)
    {ω η : InputSite → ℝ} (hω : ∀ s, ω s ∈ inputDomain μ ν s)
    (hη : ∀ s, η s ∈ inputDomain μ ν s) (hu : ∀ i j, ω (.bulk i j) = η (.bulk i j))
    (m n : ℕ) :
    (∫ π, (D.inputHeight η π.exit.1 π.exit.2 - D.inputHeight ω π.exit.1 π.exit.2)
      ∂quenchedPathMeasure (D.transitionField route ω) m n) ≤ D.inputHeight η m n - D.inputHeight ω m n := by
  let G := fun i j => D.inputHeight η i j - D.inputHeight ω i j
  let q := D.transitionField route ω
  have step (i j : ℕ) : (1 - (q i j).val) * G i (j+1) + (q i j).val * G (i+1) j + 0 ≤
      G (i+1) (j+1) := by
    let v := D.inputHeight ω (i+1) j - D.inputHeight ω i (j+1)
    let w := D.inputHeight η (i+1) j - D.inputHeight η i (j+1)
    have h := hs (hω (.bulk i j)) (inputGap_mem (D := D) hω i j) (inputGap_mem (D := D) hη i j)
    change D.theta (ω (.bulk i j)) v + (q i j).val * (w - v) ≤ D.theta (ω (.bulk i j)) w at h
    have H (z : InputSite → ℝ) : D.inputHeight z (i+1) (j+1) = D.inputHeight z i (j+1) +
        D.theta (z (.bulk i j)) (D.inputHeight z (i+1) j - D.inputHeight z i (j+1)) :=
      height_cell_succ ..
    dsimp only [G]
    rw [H ω,H η, ← hu]
    dsimp only [w,v] at h
    linarith only [h]
  have h := boundaryPayoff_le_of_super q G (fun _ _ => 0) G m n
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun i _ j _ => step i j) m le_rfl n le_rfl
  simpa [boundaryPayoff, UpRightPath.payoff, G, q] using h

/-- The quenched mean boundary-height difference at the exit bounds the endpoint
difference from below under the original path law and from above under the
perturbed path law (`cor:path-boundary-comparison`). The two environments have
arbitrary supported boundaries and identical admissible bulk uniforms. -/
theorem path_boundary_comparison [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hC : D.ConvexOnGaps)
    {ω η : InputSite → ℝ} (hω : ∀ s, ω s ∈ inputDomain μ ν s)
    (hη : ∀ s, η s ∈ inputDomain μ ν s) (hu : ∀ i j, ω (.bulk i j) = η (.bulk i j))
    (m n : ℕ) :
    let route := D.diniRoute hC.monotoneOnGaps
    let G := fun i j => D.inputHeight η i j - D.inputHeight ω i j
    (∫ π, G π.exit.1 π.exit.2 ∂quenchedPathMeasure (D.transitionField route ω) m n) ≤ G m n ∧
      G m n ≤ ∫ π, G π.exit.1 π.exit.2 ∂quenchedPathMeasure (D.transitionField route η) m n := by
  have hs {u v w : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ S) (hw : w ∈ S) :
      D.theta u v + (D.diniRoute hC.monotoneOnGaps (u,v)).val * (w - v) ≤ D.theta u w := by
    rcases eq_or_ne v w with rfl | hne
    · simp
    · exact diniRoute_supporting hC ⟨v, hv, w, hw, hne⟩ hu hv hw
  refine ⟨expected_exit_difference_le hs hω hη hu m n, ?_⟩
  have rev := expected_exit_difference_le hs hη hω (fun i j => (hu i j).symm) m n
  have h := neg_le_neg rev
  simpa only [← integral_neg, neg_sub] using h

end LatticeGrowth.ConditionalUpdate
