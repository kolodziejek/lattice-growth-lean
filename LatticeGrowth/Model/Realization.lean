module

public import LatticeGrowth.Model.DownRight
public import LatticeGrowth.Model.Stationarity

/-! # Path and field laws on arbitrary independent input spaces -/

public section

open MeasureTheory ProbabilityTheory

namespace LatticeGrowth

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Every realization of the independent inputs from `def:field` has the canonical
product law, even when the coordinates are only almost everywhere measurable. -/
theorem hasLaw_inputs_of_independent {Z : InputSite → Ω → ℝ} (hi : iIndepFun Z P)
    (hZ : ∀ s, HasLaw (Z s) (inputMarginal μ ν s) P) :
    HasLaw (fun ω s => Z s ω) (inputMeasure μ ν) P :=
  hi.hasLaw_infinitePi hZ (aemeasurable_pi_iff.mpr fun s => (hZ s).aemeasurable)

namespace ConditionalUpdate

variable (D : ConditionalUpdate μ ν)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem measurable_increment (e : DownRightEdge) :
    Measurable (fun ω => e.increment (D.inputHeight ω)) := by
  cases e <;> exact (D.measurable_inputHeight _ _).sub (D.measurable_inputHeight _ _)

/-- The entire path has the product law of its oriented marginals, in any realization
of the manuscript's inputs (`prop:down-right`). -/
theorem downRight_hasLaw_of_inputs {Z : Ω → InputSite → ℝ}
    (hZ : HasLaw Z (inputMeasure μ ν) P) {ι : Type*} [LinearOrder ι]
    {e : ι → DownRightEdge} (he : IsDownRightFamily e) :
    HasLaw (fun ω a => (e a).increment (D.inputHeight (Z ω)))
      (Measure.infinitePi fun a => inputMarginal μ ν (e a).site) P := by
  obtain ⟨hi, hm⟩ := D.downRight he
  exact (hi.hasLaw_infinitePi hm (Measurable.of_eval
    (fun a => D.measurable_increment (e a))).aemeasurable).comp hZ

/-- The recentered and original height arrays have the same joint distribution on
any space carrying the manuscript's inputs (`eq:height-stationarity`). -/
theorem height_stationarity_of_inputs {Z : Ω → InputSite → ℝ} (hZ : HasLaw Z (inputMeasure μ ν) P)
    (k l : ℕ) :
    IdentDistrib (fun ω i j => D.inputHeight (Z ω) (k+i) (l+j) - D.inputHeight (Z ω) k l)
      (fun ω => D.inputHeight (Z ω)) P P := by
  have h := D.height_stationarity k l
  exact ((hasLaw_map h.aemeasurable_fst).comp hZ).identDistrib
    ((⟨h.aemeasurable_snd, h.map_eq.symm⟩ : HasLaw D.inputHeight _ (inputMeasure μ ν)).comp hZ)

end ConditionalUpdate
end LatticeGrowth
