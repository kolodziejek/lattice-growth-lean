module

public import LatticeGrowth.Model.TiltMonotonicity

/-! # Monotonicity of the height in its boundary inputs -/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth

/-- Admissible values of a tagged boundary or bulk input (`def:field`). -/
@[expose] def inputDomain (μ ν : Measure ℝ) : InputSite → Set ℝ
  | .bottom _ => μ.support
  | .left _ => ν.support
  | .bulk _ _ => Ioo 0 1

theorem ae_mem_inputDomain (μ ν : Measure ℝ) (s : InputSite) :
    ∀ᵐ z ∂inputMarginal μ ν s, z ∈ inputDomain μ ν s := by
  cases s with
  | bottom _ => exact μ.support_mem_ae
  | left _ => exact ν.support_mem_ae
  | bulk _ _ => exact ae_restrict_mem measurableSet_Ioo

/-- On one probability-one event all coordinates are admissible. -/
theorem ae_input_mem_domains (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂inputMeasure μ ν, ∀ s, ω s ∈ inputDomain μ ν s := by
  apply ae_all_iff.mpr
  intro s
  exact (measurePreserving_eval_infinitePi (inputMarginal μ ν) s).quasiMeasurePreserving.ae
    (ae_mem_inputDomain μ ν s)

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} {D : ConditionalUpdate μ ν}

/-- Admissible boundary increments and bulk uniforms keep the incoming gap at every
cell in the actual difference of the two boundary supports. -/
theorem inputGap_mem {ω : InputSite → ℝ} (hω : ∀ s, ω s ∈ inputDomain μ ν s)
    (i j : ℕ) :
    D.inputHeight ω (i+1) j - D.inputHeight ω i (j+1) ∈ gapSet μ.support ν.support := by
  have hm := incoming_mem (fun k => ω (.bottom k)) (fun k => ω (.left k))
    (fun k l => D.theta (ω (.bulk k l))) (fun k => hω (.bottom k)) (fun k => hω (.left k))
    (D.preservesEdges (fun k l => ω (.bulk k l)) (fun k l => hω (.bulk k l))) i j
  rw [← incoming_gap, gapSet_eq_image_sub]
  exact ⟨(horizontal (D.inputHeight ω) i j, vertical (D.inputHeight ω) i j), hm, rfl⟩

/-- Increasing either or both boundary input arrays increases each height when
the two fields use the same bulk uniforms (`cor:variance-lower-bound`). -/
theorem inputHeight_mono_boundaries (hD : D.MonotoneOnGaps) {ω η : InputSite → ℝ}
    (hω : ∀ s, ω s ∈ inputDomain μ ν s) (hη : ∀ s, η s ∈ inputDomain μ ν s)
    (hb : ∀ i, ω (.bottom i) ≤ η (.bottom i)) (hl : ∀ j, ω (.left j) ≤ η (.left j))
    (hu : ∀ i j, ω (.bulk i j) = η (.bulk i j)) (m n : ℕ) :
    D.inputHeight ω m n ≤ D.inputHeight η m n := by
  let H := D.inputHeight ω
  let G := D.inputHeight η
  change H m n ≤ G m n
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => simp [H,G,inputHeight,heightField]
    | succ j ih =>
      simpa only [H,G,inputHeight,heightField,height_left_succ] using add_le_add ih (hl j)
  | succ i west =>
    induction n with
    | zero =>
      simpa only [H,G,inputHeight,heightField,height_bottom_succ] using add_le_add (west 0) (hb i)
    | succ j south =>
      have hw := west (j+1)
      let v := H (i+1) j - H i (j+1)
      let w := G (i+1) j - G i (j+1)
      have hv : v ∈ gapSet μ.support ν.support := inputGap_mem hω i j
      have hw' : w ∈ gapSet μ.support ν.support := inputGap_mem hη i j
      suffices H i (j+1) + D.theta (η (.bulk i j)) v ≤ G i (j+1) + D.theta (η (.bulk i j)) w by
        simpa only [H,G,v,w,inputHeight,heightField,height_cell_succ,hu] using this
      rcases lt_trichotomy v w with h | h | h
      · exact add_le_add hw (sub_nonneg.mp (hD _ (hη (.bulk i j)) _ hv _ hw' h).1)
      · rw [h]; exact add_le_add hw le_rfl
      · have hbnd := (hD _ (hη (.bulk i j)) _ hw' _ hv h).2
        dsimp only [v,w] at hbnd ⊢
        linarith

end ConditionalUpdate
end LatticeGrowth
