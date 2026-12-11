module

public import LatticeGrowth.Model.BoundaryInputs
public import LatticeGrowth.Model.Update

/-! # A corner flip with the unused inputs on an infinite frontier -/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)

/-- Flip the corner in column `i` and row `j`. Bulk coordinate zero is the first
unused uniform in each column. The flip removes that uniform in column `i`
and shifts just that column's remaining sequence (`prop:down-right`). -/
@[expose] noncomputable def cornerEnvironment (i j : ℕ) (ω : InputSite → ℝ) : InputSite → ℝ
  | .bottom k => if k = i then (D.pair (ω (.bulk i 0), ω (.bottom i) - ω (.left j))).1
      else ω (.bottom k)
  | .left l => if l = j then (D.pair (ω (.bulk i 0), ω (.bottom i) - ω (.left j))).2
      else ω (.left l)
  | .bulk k l => if k = i then ω (.bulk k (l+1)) else ω (.bulk k l)

private def tailSite (i : ℕ) : InputSite → InputSite
  | .bottom k => .bottom k
  | .left l => .left l
  | .bulk k l => .bulk k (if k = i then l+1 else l)

private theorem tailSite_injective (i : ℕ) : Function.Injective (tailSite i) := by
  intro s t h
  cases s <;> cases t <;> simp_all [tailSite]
  obtain ⟨rfl, h⟩ := h
  split at h <;> omega

private def cornerSites (i j : ℕ) : Set InputSite :=
  {.bulk i 0, .bottom i, .left j}

private theorem tailSite_outside {i j : ℕ} (s : InputSite)
    (hb : s ≠ .bottom i) (hl : s ≠ .left j) : tailSite i s ∉ cornerSites i j := by
  cases s with
  | bottom k => simpa [cornerSites, tailSite] using hb
  | left l => simpa [cornerSites, tailSite] using hl
  | bulk k l => by_cases h : k = i <;> simp [cornerSites, tailSite, h]

/-- Insert the edge pair into its two slots and retain the unused input coordinates. -/
private def assemble (i j : ℕ) (p : (ℝ × ℝ) × (↥((cornerSites i j)ᶜ) → ℝ))
    (s : InputSite) : ℝ :=
  if hb : s = .bottom i then p.1.1
  else if hl : s = .left j then p.1.2
  else p.2 ⟨tailSite i s, tailSite_outside s hb hl⟩

private theorem measurable_assemble (i j : ℕ) : Measurable (assemble i j) := by
  apply Measurable.of_eval
  intro s
  unfold assemble
  split
  · exact measurable_fst.fst
  split
  · exact measurable_fst.snd
  · exact (measurable_pi_apply _).comp measurable_snd

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The complete frontier, with all as-yet unused uniforms, retains the product
input law after one corner flip (`prop:down-right`). -/
theorem measurePreserving_cornerEnvironment (i j : ℕ) :
    MeasurePreserving (D.cornerEnvironment i j) (inputMeasure μ ν) (inputMeasure μ ν) := by
  let P := inputMeasure μ ν
  let S := cornerSites i j
  let saved (ω : InputSite → ℝ) (s : ↥(Sᶜ)) := ω s
  let triple (ω : InputSite → ℝ) := (ω (.bulk i 0), (ω (.bottom i), ω (.left j)))
  let output (p : ℝ × (ℝ × ℝ)) := D.pair (p.1, p.2.1 - p.2.2)
  have ho : Measurable output := D.measurePreserving_cell.measurable
  have hs : Measurable saved := Measurable.of_eval fun s => measurable_pi_apply s.val
  have hsLaw := hasLaw_map (P := P) hs.aemeasurable
  have hI := iIndepFun_inputCoordinate μ ν
  have hm := inputCoordinate_hasLaw μ ν
  have hxy := (hI.indepFun (show InputSite.bottom i ≠ .left j by simp)).hasLaw_prod
    (hm (.bottom i)) (hm (.left j))
  have hu := (hI.indepFun_prodMk (fun k => measurable_pi_apply k) (.bottom i) (.left j)
    (.bulk i 0) (by simp) (by simp)).symm
  have ht := hu.hasLaw_prod (hm (.bulk i 0)) hxy
  have hind : IndepFun triple saved P := by
    let read (p : S → ℝ) := (p ⟨.bulk i 0, by simp [S, cornerSites]⟩,
      (p ⟨.bottom i, by simp [S, cornerSites]⟩, p ⟨.left j, by simp [S, cornerSites]⟩))
    exact (hI.indepFun_set S Sᶜ disjoint_compl_right (fun k => measurable_pi_apply k)).comp
      (show Measurable read from (measurable_pi_apply _).prodMk
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _))) measurable_id
  have hout := (hind.comp ho measurable_id).hasLaw_prod
    (D.measurePreserving_cell.comp_hasLaw ht) hsLaw
  have hin := (hind.comp measurable_snd measurable_id).hasLaw_prod hxy hsLaw
  change HasLaw (fun ω => (output (triple ω), saved ω)) ((μ.prod ν).prod (P.map saved)) P at hout
  change HasLaw (fun ω => ((triple ω).2, saved ω)) ((μ.prod ν).prod (P.map saved)) P at hin
  have restore : assemble i j ∘ (fun ω => ((triple ω).2, saved ω)) =
      (fun ω s => ω (tailSite i s)) := by
    funext ω s
    by_cases hb : s = .bottom i
    · subst s; simp [assemble, triple, tailSite]
    by_cases hl : s = .left j
    · subst s; simp [assemble, triple, tailSite]
    simp [assemble, hb, hl, saved]
  have flip : assemble i j ∘ (fun ω => (output (triple ω), saved ω)) = D.cornerEnvironment i j := by
    funext ω s
    cases s with
    | bottom k => by_cases h : k = i <;> simp [assemble, output, triple, saved, tailSite, cornerEnvironment, h]
    | left l => by_cases h : l = j <;> simp [assemble, output, triple, saved, tailSite, cornerEnvironment, h]
    | bulk k l => by_cases h : k = i <;> simp [assemble, output, triple, saved, tailSite, cornerEnvironment, h]
  have htail : P.map (fun ω s => ω (tailSite i s)) = P := by
    rw [show P = Measure.infinitePi (inputMarginal μ ν) from rfl,
      Measure.map_infinitePi_infinitePi_of_inj (tailSite_injective i)]
    congr 1
    funext s
    cases s <;> rfl
  refine ⟨?_, ?_⟩
  · rw [← flip]
    exact (measurable_assemble i j).comp ((ho.comp ((measurable_pi_apply _).prodMk
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))).prodMk hs)
  · change P.map _ = P
    rw [← flip, ← AEMeasurable.map_map_of_aemeasurable (measurable_assemble i j).aemeasurable
      hout.aemeasurable, hout.map_eq, ← hin.map_eq,
      AEMeasurable.map_map_of_aemeasurable (measurable_assemble i j).aemeasurable hin.aemeasurable]
    rw [restore]
    exact htail

end LatticeGrowth.ConditionalUpdate
