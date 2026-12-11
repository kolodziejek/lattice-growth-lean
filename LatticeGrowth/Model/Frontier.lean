module

public import LatticeGrowth.Model.CellIdeal
public import LatticeGrowth.Model.FrontierCorner
public import LatticeGrowth.Model.HeightEnvironment

/-! # The joint law on a down-right frontier

The frontier of a finite southwest ideal has one horizontal edge per column and one
vertical edge per row. Above each column we retain the entire unused sequence of
uniforms. The tagged array has the original input law after every corner flip.
-/

public section

open MeasureTheory ProbabilityTheory

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)

/-- The height in the canonical independent environment of `def:field`. -/
@[expose] noncomputable def inputHeight (ω : InputSite → ℝ) : ℕ → ℕ → ℝ :=
  D.heightField (fun i z => z (.bottom i)) (fun j z => z (.left j))
    (fun i j z => z (.bulk i j)) ω

theorem measurable_inputHeight (m n : ℕ) : Measurable (fun ω => D.inputHeight ω m n) :=
  D.measurable_height (fun _ => measurable_pi_apply _) (fun _ => measurable_pi_apply _)
    (fun _ _ => measurable_pi_apply _) m n

/-- Edges of a finite frontier together with the uniforms above it, in the coordinates
of the original product space (`prop:down-right`). -/
@[expose] noncomputable def frontierEnvironment (S : Finset (ℕ × ℕ)) (ω : InputSite → ℝ) :
    InputSite → ℝ
  | .bottom i => horizontal (D.inputHeight ω) i (colHeight S i)
  | .left j => vertical (D.inputHeight ω) (rowWidth S j) j
  | .bulk i r => ω (.bulk i (colHeight S i + r))

private theorem frontierEnvironment_empty : D.frontierEnvironment ∅ = id := by
  funext ω s
  cases s <;> simp [frontierEnvironment, inputHeight, heightField]

private theorem frontierEnvironment_insert {S : Finset (ℕ × ℕ)} {i j : ℕ}
    (hn : (i,j) ∉ S) (hc : colHeight S i = j) (hr : rowWidth S j = i) :
    D.frontierEnvironment (insert (i,j) S) =
      D.cornerEnvironment i j ∘ D.frontierEnvironment S := by
  funext ω s
  have hp := paired_update (fun i => ω (.bottom i)) (fun j => ω (.left j))
    (fun i j => D.theta (ω (.bulk i j))) i j
  change (horizontal (D.inputHeight ω) i (j+1), vertical (D.inputHeight ω) (i+1) j) =
    D.pair (ω (.bulk i j), horizontal (D.inputHeight ω) i j - vertical (D.inputHeight ω) i j) at hp
  cases s with
  | bottom k =>
    by_cases h : k = i
    · subst k
      simpa [frontierEnvironment, cornerEnvironment, colHeight_insert hn, hc, hr] using
        congrArg Prod.fst hp
    · simp [frontierEnvironment, cornerEnvironment, colHeight_insert hn, h]
  | left k =>
    by_cases h : k = j
    · subst k
      simpa [frontierEnvironment, cornerEnvironment, rowWidth_insert hn, hc, hr] using
        congrArg Prod.snd hp
    · simp [frontierEnvironment, cornerEnvironment, rowWidth_insert hn, h]
  | bulk k r =>
    by_cases h : k = i
    · subst k
      simp [frontierEnvironment, cornerEnvironment, colHeight_insert hn, Nat.add_right_comm, Nat.add_assoc]
    · simp [frontierEnvironment, cornerEnvironment, colHeight_insert hn, h]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Joint product law of all the frontier increments and every unused bulk uniform.
This is the induction invariant in `prop:down-right`. -/
theorem measurePreserving_frontierEnvironment {S : Finset (ℕ × ℕ)} (hS : IsCellIdeal S) :
    MeasurePreserving (D.frontierEnvironment S) (inputMeasure μ ν) (inputMeasure μ ν) := by
  apply hS.induction_on
  · rw [D.frontierEnvironment_empty]
    exact MeasurePreserving.id _
  · intro T _ i j hn hc hr hT
    rw [D.frontierEnvironment_insert hn hc hr]
    exact (D.measurePreserving_cornerEnvironment i j).comp hT

/-- It suffices to realize each finite group of observations on one frontier with
distinct tagged coordinates. This works also for infinitely many observations. -/
theorem independent_of_finite_frontiers {ι : Type*} (Z : ι → (InputSite → ℝ) → ℝ)
    (site : ι → InputSite) (hinj : Function.Injective site)
    (hcover : ∀ t : Finset ι, ∃ S, IsCellIdeal S ∧ ∀ a ∈ t, ∀ ω,
      Z a ω = D.frontierEnvironment S ω (site a)) :
    iIndepFun Z (inputMeasure μ ν) ∧ ∀ a, HasLaw (Z a) (inputMarginal μ ν (site a))
      (inputMeasure μ ν) := by
  classical
  have marg {S : Finset (ℕ × ℕ)} (hS : IsCellIdeal S) (s : InputSite) :
      HasLaw (fun ω => D.frontierEnvironment S ω s) (inputMarginal μ ν s) (inputMeasure μ ν) :=
    (inputCoordinate_hasLaw μ ν s).comp (D.measurePreserving_frontierEnvironment hS).hasLaw
  constructor
  · apply iIndepFun_iff_finset.mpr
    intro t
    obtain ⟨S,hS,h⟩ := hcover t
    have mp := D.measurePreserving_frontierEnvironment hS
    have hall : iIndepFun (fun s ω => D.frontierEnvironment S ω s) (inputMeasure μ ν) :=
      (iIndepFun_iff_hasLaw_Pi_infinitePi (marg hS) mp.measurable.aemeasurable).mpr mp.hasLaw
    have heq : t.restrict Z = fun a ω => D.frontierEnvironment S ω (site a.val) :=
      funext fun a => funext (h a.val a.property)
    rw [heq]
    exact hall.precomp (hinj.comp Subtype.val_injective)
  · intro a
    obtain ⟨S,hS,h⟩ := hcover {a}
    rw [funext (h a (Finset.mem_singleton_self a))]
    exact marg hS _

end LatticeGrowth.ConditionalUpdate
