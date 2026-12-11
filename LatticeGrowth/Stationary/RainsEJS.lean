module

public import LatticeGrowth.Model.BoundaryCoupling
public import LatticeGrowth.Stationary.FiniteBoundaryTilt
public import LatticeGrowth.Stationary.BoundaryMGF
import Mathlib.Tactic.Ring

/-! # The Rains–EJS identity for the stationary update with tilted boundaries -/

public section

open MeasureTheory ProbabilityTheory

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : ConditionalUpdate μ ν)

/-- The finite-rectangle exponential-moment identity `prop:rains-ejs`. Its four
integrability hypotheses are precisely `a, -b ∈ D(μ) ∩ (-D(ν))`. The update
is always the originally chosen one, with only the input boundary laws tilted. -/
theorem rains_ejs (m n : ℕ) (a b : ℝ)
    (hμa : Integrable (fun x => Real.exp (a*x)) μ)
    (hνb : Integrable (fun y => Real.exp (b*y)) ν)
    (hμb : Integrable (fun x => Real.exp (-b*x)) μ)
    (hνa : Integrable (fun y => Real.exp (-a*y)) ν) :
    let := isProbabilityMeasure_tilted hμa
    let := isProbabilityMeasure_tilted hνb
    (∫ ω, Real.exp (-(a+b) * D.inputHeight ω m n)
      ∂inputMeasure (μ.tilted (fun x => a*x)) (ν.tilted (fun y => b*y))) =
      Real.exp (m * (cgf id μ (-b) - cgf id μ a) +
        n * (cgf id ν (-a) - cgf id ν b)) := by
  let := isProbabilityMeasure_tilted hμa
  let := isProbabilityMeasure_tilted hνb
  dsimp only
  let P := inputMeasure μ ν
  let H := fun ω => D.inputHeight ω m n
  let B := fun ω => D.inputHeight ω m 0
  let L := fun ω => D.inputHeight ω 0 n
  let c := -(m * cgf id μ a) - n * cgf id ν b
  let f := fun z : ℝ × ℝ => Real.exp (-b * z.1 + -a * z.2)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hrect : (∫ ω, Real.exp (-b * (H ω - L ω) + -a * (H ω - B ω)) ∂P) =
      ∫ ω, Real.exp (-b * B ω + -a * L ω) ∂P :=
    ((D.rectangle_boundary_law m n).comp hf).integral_eq
  rw [D.integral_height_boundary_tilt m n a b hμa hνb (fun h => Real.exp (-(a+b)*h)) (by fun_prop)]
  calc
    _ = Real.exp c * ∫ ω, Real.exp (-b * (H ω - L ω) + -a * (H ω - B ω)) ∂P := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro ω
      dsimp only
      rw [← Real.exp_add, ← Real.exp_add]
      apply congrArg Real.exp
      dsimp [H,B,L,c]
      ring
    _ = _ := by
      rw [hrect, D.boundary_exp_integral m n (-b) (-a) hμb hνa, ← Real.exp_add]
      apply congrArg Real.exp
      dsimp [c]
      ring

/-- The exponential in `eq:rains-ejs` is integrable over the tilted boundary inputs.
This follows even at an endpoint of the allowed tilt domain because the right hand
side of the identity is strictly positive. -/
theorem integrable_rains_ejs (m n : ℕ) (a b : ℝ)
    (hμa : Integrable (fun x => Real.exp (a*x)) μ)
    (hνb : Integrable (fun y => Real.exp (b*y)) ν)
    (hμb : Integrable (fun x => Real.exp (-b*x)) μ)
    (hνa : Integrable (fun y => Real.exp (-a*y)) ν) :
    let := isProbabilityMeasure_tilted hμa
    let := isProbabilityMeasure_tilted hνb
    Integrable (fun ω => Real.exp (-(a+b) * D.inputHeight ω m n))
      (inputMeasure (μ.tilted (fun x => a*x)) (ν.tilted (fun y => b*y))) := by
  dsimp only
  by_contra hn
  have heq := D.rains_ejs m n a b hμa hνb hμb hνa
  dsimp only at heq
  rw [integral_undef hn] at heq
  exact (Real.exp_ne_zero _) heq.symm

/-- `prop:rains-ejs` with the tilted field realized by the common uniform
boundary levels and shared bulk uniforms from `eq:boundary-quantile-coupling`. -/
theorem rains_ejs_commonUniform (m n : ℕ) (a b : ℝ)
    (hμa : Integrable (fun x => Real.exp (a*x)) μ)
    (hνb : Integrable (fun y => Real.exp (b*y)) ν)
    (hμb : Integrable (fun x => Real.exp (-b*x)) μ)
    (hνa : Integrable (fun y => Real.exp (-a*y)) ν) :
    (∫ ω, Real.exp (-(a+b) * D.inputHeight (boundaryQuantileEnvironment
      (μ.tilted (fun x => a*x)) (ν.tilted (fun y => b*y)) ω) m n) ∂uniformInputMeasure) =
      Real.exp (m * (cgf id μ (-b) - cgf id μ a) +
        n * (cgf id ν (-a) - cgf id ν b)) := by
  let := isProbabilityMeasure_tilted hμa
  let := isProbabilityMeasure_tilted hνb
  have h := (measurePreserving_boundaryQuantileEnvironment
    (μ.tilted (fun x => a*x)) (ν.tilted (fun y => b*y))).hasLaw
  have hf : Measurable (fun ω => Real.exp (-(a+b) * D.inputHeight ω m n)) :=
    Real.measurable_exp.comp (measurable_const.mul (D.measurable_inputHeight m n))
  exact (h.integral_comp hf.aestronglyMeasurable).trans (D.rains_ejs m n a b hμa hνb hμb hνa)

end LatticeGrowth.ConditionalUpdate
