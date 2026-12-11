module

public import LatticeGrowth.Stationary.DiniPaths
public import LatticeGrowth.Path.ExitOrder
public import LatticeGrowth.Analysis.SupportingSlope
public import LatticeGrowth.Model.HeightMonotonicity

/-! # Ordering the quenched path law under boundary tilts -/

public section

open MeasureTheory Set

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ConditionalUpdate μ ν}

private theorem tilted_input_domains {ω : InputSite → ℝ} (hω : ∀ s, ω s ∈ Ioo (0 : ℝ) 1)
    {a b : ℝ} (ha : Integrable (fun x => Real.exp (a*x)) μ)
    (hb : Integrable (fun y => Real.exp (b*y)) ν) :
    ∀ s, boundaryQuantileEnvironment (μ.tilted (fun x => a*x)) (ν.tilted (fun y => b*y)) ω s ∈
      inputDomain μ ν s := by
  let := isProbabilityMeasure_tilted ha
  let := isProbabilityMeasure_tilted hb
  intro s
  cases s with
  | bottom i =>
    exact (tilted_absolutelyContinuous μ (fun x => a*x)).support_mono
      (lowerQuantile_mem_support _ (hω (.bottom i)))
  | left j =>
    exact (tilted_absolutelyContinuous ν (fun y => b*y)).support_mono
      (lowerQuantile_mem_support _ (hω (.left j)))
  | bulk i j => exact hω (.bulk i j)

/-- Pathwise comparison of all down-step probabilities on the common event of
valid uniforms. The boundary tilts on the two axes vary independently. -/
theorem diniTransitionField_le_of_tilts (hC : D.ConvexOnGaps)
    {ω : InputSite → ℝ} (hω : ∀ s, ω s ∈ Ioo (0 : ℝ) 1)
    {a b a' b' : ℝ} (haa : a ≤ a') (hbb : b' ≤ b)
    (ha : Integrable (fun x => Real.exp (a*x)) μ) (hb : Integrable (fun y => Real.exp (b*y)) ν)
    (ha' : Integrable (fun x => Real.exp (a'*x)) μ) (hb' : Integrable (fun y => Real.exp (b'*y)) ν)
    (i j : ℕ) :
    D.diniTransitionField hC.monotoneOnGaps a b ω i j ≤
      D.diniTransitionField hC.monotoneOnGaps a' b' ω i j := by
  let env (r s : ℝ) := boundaryQuantileEnvironment
    (μ.tilted (fun x => r*x)) (ν.tilted (fun y => s*y)) ω
  have h := tilted_input_domains hω ha hb
  have h' := tilted_input_domains hω ha' hb'
  have he : EdgeOrdered (D.inputHeight (env a b)) (D.inputHeight (env a' b')) :=
    edgeOrdered_of_boundaries hC.monotoneOnGaps
      (fun i => env a b (.bottom i)) (fun j => env a b (.left j))
      (fun i => env a' b' (.bottom i)) (fun j => env a' b' (.left j))
      (fun i j => ω (.bulk i j)) (fun i j => hω (.bulk i j))
      (fun i => h (.bottom i)) (fun j => h (.left j))
      (fun i => h' (.bottom i)) (fun j => h' (.left j))
      (fun i => lowerQuantile_tilted_mono μ haa ha ha' (hω (.bottom i)))
      (fun j => lowerQuantile_tilted_mono ν hbb hb' hb (hω (.left j)))
  exact diniRoute_monotoneOn hC (hω (.bulk i j))
    (inputGap_mem (D := D) h i j) (inputGap_mem (D := D) h' i j) (he.gap_le i j)

/-- Monotonicity under boundary tilts (`prop:path-tilt-monotonicity`). One
common-uniform event orders every admissible pair of fields, every site, and
both quenched exit tails at every endpoint and real threshold. -/
theorem path_tilt_monotonicity (hC : D.ConvexOnGaps) :
    ∀ᵐ ω ∂uniformInputMeasure, ∀ {a b a' b' : ℝ}, a ≤ a' → b' ≤ b →
      Integrable (fun x => Real.exp (a*x)) μ → Integrable (fun y => Real.exp (b*y)) ν →
      Integrable (fun x => Real.exp (a'*x)) μ → Integrable (fun y => Real.exp (b'*y)) ν →
      (∀ i j, D.diniTransitionField hC.monotoneOnGaps a b ω i j ≤
          D.diniTransitionField hC.monotoneOnGaps a' b' ω i j) ∧
      ∀ (m n : ℕ) (t : ℝ),
        (D.diniPathMeasure hC.monotoneOnGaps a b ω m n).real {π | t ≤ (π.exit.1 : ℝ)} ≤
            (D.diniPathMeasure hC.monotoneOnGaps a' b' ω m n).real {π | t ≤ (π.exit.1 : ℝ)} ∧
        (D.diniPathMeasure hC.monotoneOnGaps a' b' ω m n).real {π | t ≤ (π.exit.2 : ℝ)} ≤
            (D.diniPathMeasure hC.monotoneOnGaps a b ω m n).real {π | t ≤ (π.exit.2 : ℝ)} := by
  filter_upwards [ae_inputLevels] with ω hω
  intro a b a' b' haa hbb ha hb ha' hb'
  have hp := diniTransitionField_le_of_tilts hC hω haa hbb ha hb ha' hb'
  exact ⟨hp, quenched_exit_tail_order hp⟩

end LatticeGrowth.ConditionalUpdate
