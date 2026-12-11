module

public import LatticeGrowth.Analysis.BoundaryDerivative
public import LatticeGrowth.Model.BoundaryCoupling
public import LatticeGrowth.Stationary.BoundaryMGF
public import LatticeGrowth.Stationary.FiniteBoundaryTilt

/-! # Response to a single boundary tilt

The expected height in the common-uniform coupling is a normalized exponential
moment of the original field. Its two partial derivatives at zero are the
covariances with the bottom and left boundary heights.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)

/-- Common-uniform mean of the height with boundary tilts `a,b` in
`prop:boundary-response`. Its expectation formula applies at admissible parameters. -/
@[expose] noncomputable def tiltedHeightMean (m n : ℕ) (a b : ℝ) : ℝ :=
  ∫ ω, D.inputHeight (boundaryQuantileEnvironment (μ.tilted (fun x => a*x))
    (ν.tilted (fun y => b*y)) ω) m n ∂uniformInputMeasure

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
local notation "P" => inputMeasure μ ν

/-- Finite-boundary change of measure for the expected height (`eq:change_measure`).
The normalizing denominator is the joint exponential moment of the two axes. -/
theorem tiltedHeightMean_eq_ratio (m n : ℕ) (a b : ℝ)
    (ha : Integrable (fun x => exp (a*x)) μ) (hb : Integrable (fun y => exp (b*y)) ν) :
    D.tiltedHeightMean m n a b =
      (∫ ω, D.inputHeight ω m n * exp (a * D.inputHeight ω m 0 + b * D.inputHeight ω 0 n) ∂P) /
      ∫ ω, exp (a * D.inputHeight ω m 0 + b * D.inputHeight ω 0 n) ∂P := by
  let := isProbabilityMeasure_tilted ha
  let := isProbabilityMeasure_tilted hb
  have law := (measurePreserving_boundaryQuantileEnvironment
    (μ.tilted (fun x => a*x)) (ν.tilted (fun y => b*y))).hasLaw
  unfold tiltedHeightMean
  have transport := law.integral_comp (D.measurable_inputHeight m n).aestronglyMeasurable
  have finiteTilt := D.integral_height_boundary_tilt m n a b ha hb id measurable_id
  simp only [Function.comp_apply] at transport
  dsimp only [id] at finiteTilt
  rw [transport, finiteTilt,
    D.boundary_exp_integral m n a b ha hb, ← integral_div]
  apply integral_congr_ae (ae_of_all _ fun ω => ?_)
  rw [sub_sub, Real.exp_sub]
  ring

/-- Both derivatives of the mean on the common-uniform coupling, as stated in
`prop:boundary-response`. The two boundary laws need local exponential moments at zero. -/
theorem boundary_response (m n : ℕ)
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν)) :
    HasDerivAt (fun s => D.tiltedHeightMean m n s 0)
      cov[fun ω => D.inputHeight ω m n, fun ω => D.inputHeight ω m 0; P] 0 ∧
    HasDerivAt (fun s => D.tiltedHeightMean m n 0 s)
      cov[fun ω => D.inputHeight ω m n, fun ω => D.inputHeight ω 0 n; P] 0 := by
  rw [interior_inter] at hdom
  have hμ : MemLp id 2 μ := memLp_of_mem_interior_integrableExpSet hdom.1 2
  have hν : MemLp id 2 ν := memLp_of_mem_interior_integrableExpSet hdom.2 2
  have hH := (D.height_covariance hμ hν m n).1
  have hμ₀ : Integrable (fun x : ℝ => exp (0*x)) μ := by simp
  have hν₀ : Integrable (fun y : ℝ => exp (0*y)) ν := by simp
  have hB : 0 ∈ interior (integrableExpSet (fun ω => D.inputHeight ω m 0) P) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [mem_interior_iff_mem_nhds.mp hdom.1] with s hs
    simpa [integrableExpSet] using D.integrable_boundary_exp m n s 0 hs hν₀
  have hL : 0 ∈ interior (integrableExpSet (fun ω => D.inputHeight ω 0 n) P) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [mem_interior_iff_mem_nhds.mp hdom.2] with s hs
    simpa [integrableExpSet] using D.integrable_boundary_exp m n 0 s hμ₀ hs
  constructor
  · apply (hasDerivAt_normalized_boundary_expectation hH hB).congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp hdom.1] with s hs
    simpa only [zero_mul, add_zero, mgf] using D.tiltedHeightMean_eq_ratio m n s 0 hs hν₀
  · apply (hasDerivAt_normalized_boundary_expectation hH hL).congr_of_eventuallyEq
    filter_upwards [mem_interior_iff_mem_nhds.mp hdom.2] with s hs
    simpa only [zero_mul, zero_add, mgf] using D.tiltedHeightMean_eq_ratio m n 0 s hμ₀ hs

/-- The two variance-response formulas (`eq:variance-response`), with the horizontal
variance minus the vertical variance as the signed imbalance. -/
theorem variance_response (m n : ℕ)
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν)) :
    let Δ := (m:ℝ) * Var[id; μ] - (n:ℝ) * Var[id; ν]
    let V := Var[fun ω => D.inputHeight ω m n; P]
    V = Δ + 2 * deriv (fun s => D.tiltedHeightMean m n 0 s) 0 ∧
      V = -Δ + 2 * deriv (fun s => D.tiltedHeightMean m n s 0) 0 := by
  obtain ⟨hb,hl⟩ := D.boundary_response m n hdom
  rw [interior_inter] at hdom
  have hm := D.height_covariance (memLp_of_mem_interior_integrableExpSet hdom.1 2)
    (memLp_of_mem_interior_integrableExpSet hdom.2 2) m n
  dsimp only
  rw [hb.deriv, hl.deriv]
  obtain ⟨_,hs,hd⟩ := hm
  constructor <;> linarith only [hs, hd]

end LatticeGrowth.ConditionalUpdate
