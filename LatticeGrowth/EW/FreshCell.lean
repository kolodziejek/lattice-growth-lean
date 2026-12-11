module

public import LatticeGrowth.Model.Frontier

/-! # Independence of the fresh cell uniform and the two predecessor heights -/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)

private def fillOutside (s : InputSite) (z : ↥(({s} : Set InputSite)ᶜ) → ℝ)
    (t : InputSite) : ℝ :=
  if h : t = s then 0 else z ⟨t, h⟩

private theorem measurable_fillOutside (s : InputSite) : Measurable (fillOutside s) := by
  apply Measurable.of_eval
  intro t
  by_cases h : t = s
  · simpa only [fillOutside, dite_eq_left h] using (measurable_const (a := (0 : ℝ)))
  · simpa only [fillOutside, dite_eq_right h] using (measurable_pi_apply (⟨t, h⟩ : ↥(({s} : Set InputSite)ᶜ)))

/-- A cell uniform is independent of the two heights entering that cell
(`prop:EW-variance`). Both heights depend on a rectangle excluding this cell. -/
theorem indepFun_uniform_predecessors [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i j : ℕ) :
    IndepFun (fun ω : InputSite → ℝ => ω (.bulk i j))
      (fun ω => (D.inputHeight ω i (j+1), D.inputHeight ω (i+1) j)) (inputMeasure μ ν) := by
  let s := InputSite.bulk i j
  let S : Set InputSite := {s}
  let restore := fillOutside s
  let pre (x : InputSite → ℝ) := (D.inputHeight x i (j+1), D.inputHeight x (i+1) j)
  have he (ω : InputSite → ℝ) (m n : ℕ) (h : m ≤ i ∨ n ≤ j) :
      D.inputHeight (restore (fun t => ω t.val)) m n = D.inputHeight ω m n := by
    apply height_eq_of_eq_on_rectangle
    · intro a _; simp [restore, fillOutside, s]
    · intro b _; simp [restore, fillOutside, s]
    · intro a ha b hb
      have hne : InputSite.bulk a b ≠ s := by
        intro heq
        obtain ⟨rfl,rfl⟩ := InputSite.bulk.inj heq
        omega
      simp [restore, fillOutside, hne]
  have hind := (iIndepFun_inputCoordinate μ ν).indepFun_set S Sᶜ disjoint_compl_right
    (fun k => measurable_pi_apply k)
  have hh := hind.comp (measurable_pi_apply (⟨s,rfl⟩ : S))
    (((D.measurable_inputHeight i (j+1)).prodMk
      (D.measurable_inputHeight (i+1) j)).comp (measurable_fillOutside s))
  change IndepFun (fun ω : InputSite → ℝ => ω s)
    (fun ω => pre (restore (fun t => ω t.val))) (inputMeasure μ ν) at hh
  have hp : (fun ω : InputSite → ℝ => pre (restore (fun t => ω t.val))) = pre :=
    funext fun ω => Prod.ext (he ω _ _ (Or.inl le_rfl)) (he ω _ _ (Or.inr le_rfl))
  rwa [hp] at hh

end LatticeGrowth.ConditionalUpdate
