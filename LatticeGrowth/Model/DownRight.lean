module

public import LatticeGrowth.Model.DownRightPath
public import LatticeGrowth.Model.Frontier

/-! # Independence along deterministic down-right paths -/

public section

open MeasureTheory ProbabilityTheory

namespace LatticeGrowth

/-- The manuscript reads vertical increments upward even on a southward step
(`prop:down-right`). -/
@[expose] def DownRightEdge.increment (e : DownRightEdge) (H : ℕ → ℕ → ℝ) : ℝ :=
  match e with
  | .east i j => horizontal H i j
  | .down i j => vertical H i j

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (D : ConditionalUpdate μ ν)

/-- Along any deterministic down-right path the edge increments are mutually
independent with the specified horizontal and vertical marginals (`prop:down-right`).
The index type also allows infinite paths and ordered subcollections of edges. -/
theorem downRight {ι : Type*} [LinearOrder ι] {e : ι → DownRightEdge} (he : IsDownRightFamily e) :
    iIndepFun (fun a ω => (e a).increment (D.inputHeight ω)) (inputMeasure μ ν) ∧
      ∀ a, HasLaw (fun ω => (e a).increment (D.inputHeight ω)) (inputMarginal μ ν (e a).site)
        (inputMeasure μ ν) := by
  apply D.independent_of_finite_frontiers _ _ he.injective_site
  intro t
  obtain ⟨S, hS, h⟩ := he.exists_frontier t
  refine ⟨S, hS, ?_⟩
  intro a ha ω
  have hh := h a ha
  cases hE : e a with
  | east i j =>
    rw [hE] at hh
    exact congrArg (horizontal (D.inputHeight ω) i) hh
  | down i j =>
    rw [hE] at hh
    exact congrArg (fun k => vertical (D.inputHeight ω) k j) hh

private theorem adjacentEdgeLaws (a b : DownRightEdge) (hab : a.finish = b.start) :
    let A := fun ω => a.increment (D.inputHeight ω)
    let B := fun ω => b.increment (D.inputHeight ω)
    IndepFun A B (inputMeasure μ ν) ∧
      HasLaw A (inputMarginal μ ν a.site) (inputMeasure μ ν) ∧
      HasLaw B (inputMarginal μ ν b.site) (inputMeasure μ ν) := by
  let e (k : Bool) := if k then b else a
  have he : IsDownRightFamily e := by
    intro x y h
    cases x <;> cases y <;> first | exact DownRightEdge.before_of_join hab | contradiction
  obtain ⟨hi, hm⟩ := D.downRight he
  exact ⟨hi.indepFun (show false ≠ true by decide), hm false, hm true⟩

/-- Product law of the two incoming edges of every cell (`eq:local-stationarity`). -/
theorem incomingPair_hasLaw (i j : ℕ) :
    HasLaw (fun ω => (horizontal (D.inputHeight ω) i j, vertical (D.inputHeight ω) i j))
      (μ.prod ν) (inputMeasure μ ν) := by
  obtain ⟨hi, hy, hx⟩ := D.adjacentEdgeLaws (.down i j) (.east i j) rfl
  exact hi.symm.hasLaw_prod hx hy

/-- Product law of the two outgoing edges of every cell (`eq:local-stationarity`). -/
theorem outgoingPair_hasLaw (i j : ℕ) :
    HasLaw (fun ω => (horizontal (D.inputHeight ω) i (j+1), vertical (D.inputHeight ω) (i+1) j))
      (μ.prod ν) (inputMeasure μ ν) := by
  obtain ⟨hi, hx, hy⟩ := D.adjacentEdgeLaws (.east i (j+1)) (.down (i+1) j) rfl
  exact hi.hasLaw_prod hx hy

end ConditionalUpdate
end LatticeGrowth
