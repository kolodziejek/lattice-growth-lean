module

public import LatticeGrowth.Model.BoundaryInputs
public import LatticeGrowth.Model.LocalDecoupling

/-! # Boundary decoupling for the entire height field -/

public section

open Set Filter MeasureTheory ProbabilityTheory

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X Y : ℕ → Ω → ℝ} {U : ℕ → ℕ → Ω → ℝ}

/-- The simultaneous, almost-sure additivity assertion in
`prop:decoupling-characterization`(i). -/
@[expose] def BoundaryAdditive (D : ConditionalUpdate μ ν) (X Y : ℕ → Ω → ℝ)
    (U : ℕ → ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ m n, D.heightField X Y U ω m n =
    D.heightField X Y U ω m 0 + D.heightField X Y U ω 0 n

local notation "𝒰" => (volume.restrict (Ioo (0 : ℝ) 1))

/-- Testing one cell suffices for necessity. For sufficiency, transfer its probability-one
identity to every pair of boundary coordinates and intersect over countably many cells. -/
theorem boundaryAdditive_iff_fixesIndependentCell
    (hlaw : ∀ i j, HasLaw (fun ω => (U i j ω, (X i ω, Y j ω))) (Measure.prod 𝒰 (μ.prod ν)) P) :
    D.BoundaryAdditive X Y U P ↔ D.FixesIndependentCell := by
  let fixes (p : ℝ × (ℝ × ℝ)) := D.theta p.1 (p.2.1-p.2.2) = p.2.1
  have hm : Measurable fixes := measurableSet_setOfPred.mp <| measurableSet_eq_fun
    (D.measurable_theta.comp (measurable_fst.prodMk (measurable_snd.fst.sub measurable_snd.snd)))
    measurable_snd.fst
  have det (ω : Ω) := height_additive_iff (fun i => X i ω) (fun j => Y j ω)
    (fun i j => D.theta (U i j ω))
  constructor
  · intro h
    apply ((hlaw 0 0).ae_iff hm).mp
    exact h.mono fun ω hω => (det ω).mp hω 0 0
  · intro h
    have hc (i j : ℕ) : ∀ᵐ ω ∂P, fixes (U i j ω, (X i ω, Y j ω)) :=
      ((hlaw i j).ae_iff hm).mpr h
    have hall : ∀ᵐ ω ∂P, ∀ i j, fixes (U i j ω, (X i ω, Y j ω)) :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr (hc i)
    exact hall.mono fun ω hω => (det ω).mpr hω

/-- A gap-measurable horizontal increment, with the factor defined on precisely the
attainable gaps as in `prop:decoupling-characterization`(ii). -/
@[expose] def HasGapFactor (μ ν : Measure ℝ) : Prop :=
  ∃ g : gapSet μ.support ν.support → ℝ, Measurable g ∧
    ∀ᵐ p ∂μ.prod ν, ∃ hv : p.1 - p.2 ∈ gapSet μ.support ν.support,
      p.1 = g ⟨p.1 - p.2, hv⟩

private theorem hasGapFactor_iff :
    HasGapFactor μ ν ↔ ∃ g : ℝ → ℝ, Measurable g ∧ ∀ᵐ p ∂μ.prod ν, p.1 = g (p.1-p.2) := by
  have hs := measurableSet_gapSet μ.isClosed_support ν.isClosed_support
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨f, hf, he⟩ := (MeasurableEmbedding.subtype_coe hs).exists_measurable_extend
      hg (fun _ => inferInstance)
    refine ⟨f, hf, ?_⟩
    filter_upwards [h] with p hp
    obtain ⟨hv, hv'⟩ := hp
    exact hv'.trans (congrFun he ⟨p.1-p.2, hv⟩).symm
  · rintro ⟨g, hg, h⟩
    refine ⟨fun v => g v.val, hg.comp measurable_subtype_coe, ?_⟩
    have hm : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
    have hgap := gapSet_mem_ae_gapLaw μ ν
    rw [gapLaw_eq_map, mem_ae_map_iff hm.aemeasurable hs] at hgap
    filter_upwards [hgap, h] with p hv hp
    exact ⟨hv, hp⟩

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- All three conditions of `prop:decoupling-characterization`. This form needs only
the one-cell input laws implied by the manuscript's full independence hypothesis. -/
theorem boundary_decoupling_of_cell_laws
    (hlaw : ∀ i j, HasLaw (fun ω => (U i j ω, (X i ω, Y j ω))) (Measure.prod 𝒰 (μ.prod ν)) P) :
    (D.BoundaryAdditive X Y U P ↔ HasGapFactor μ ν) ∧
      (D.BoundaryAdditive X Y U P ↔ ∀ᵐ v ∂gapLaw μ ν, ∃ a : ℝ, D.kernel v = Measure.dirac a) := by
  have h := D.boundaryAdditive_iff_fixesIndependentCell hlaw
  exact ⟨(h.trans D.fixesIndependentCell_iff_exists_factor).trans hasGapFactor_iff.symm,
    h.trans D.fixesIndependentCell_iff_ae_dirac⟩

/-- The boundary-decoupling characterization on the canonical independent environment
of `def:field`. The additivity is on a single full event for the entire quadrant. -/
theorem boundary_decoupling :
    let add := D.BoundaryAdditive (fun i ω => ω (.bottom i)) (fun j ω => ω (.left j))
      (fun i j ω => ω (.bulk i j)) (inputMeasure μ ν)
    (add ↔ HasGapFactor μ ν) ∧
      (add ↔ ∀ᵐ v ∂gapLaw μ ν, ∃ a : ℝ, D.kernel v = Measure.dirac a) :=
  D.boundary_decoupling_of_cell_laws (canonical_cell_hasLaw μ ν)

end LatticeGrowth.ConditionalUpdate
