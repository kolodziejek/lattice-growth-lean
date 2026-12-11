module

public import LatticeGrowth.Stationary.Moments
public import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Independence.Integration

/-! # Joint exponential moments on the two coordinate axes -/

public section

open MeasureTheory ProbabilityTheory

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : ConditionalUpdate μ ν)

local notation "P" => inputMeasure μ ν

/-- Independence on the axes gives the finite boundary normalization used in
`prop:rains-ejs`. Each tilt need only be admissible for its own boundary law. -/
theorem boundary_exp_integral (m n : ℕ) (s t : ℝ)
    (hs : Integrable (fun x => Real.exp (s*x)) μ)
    (ht : Integrable (fun y => Real.exp (t*y)) ν) :
    (∫ ω, Real.exp (s * D.inputHeight ω m 0 + t * D.inputHeight ω 0 n) ∂P) =
      Real.exp (m * cgf id μ s + n * cgf id ν t) := by
  let site : Fin m ⊕ Fin n → InputSite := Sum.elim (fun i => .bottom i) (fun j => .left j)
  let weight : Fin m ⊕ Fin n → ℝ → ℝ := Sum.elim
    (fun _ x => Real.exp (s*x)) (fun _ y => Real.exp (t*y))
  have hinj : Function.Injective site := by
    intro i j h
    cases i <;> cases j <;> simp_all [site] <;> exact Fin.ext h
  have hI := (iIndepFun_inputCoordinate μ ν).precomp hinj
  have hw (i : Fin m ⊕ Fin n) : Measurable (weight i) := by
    cases i <;> exact Real.measurable_exp.comp (measurable_const.mul measurable_id)
  have factor (ω : InputSite → ℝ) :
      Real.exp (s * D.inputHeight ω m 0 + t * D.inputHeight ω 0 n) =
        ∏ i, weight i (ω (site i)) := by
    rw [D.inputHeight_bottom, D.inputHeight_left, Real.exp_add, Finset.mul_sum, Finset.mul_sum,
      Real.exp_sum, Real.exp_sum, Fintype.prod_sum_type]
    rw [← Fin.prod_univ_eq_prod_range (fun i => Real.exp (s * ω (.bottom i))) m,
      ← Fin.prod_univ_eq_prod_range (fun j => Real.exp (t * ω (.left j))) n]
    rfl
  have one (i : Fin m ⊕ Fin n) : (∫ ω, weight i (ω (site i)) ∂P) =
      Sum.elim (fun _ => mgf id μ s) (fun _ => mgf id ν t) i := by
    cases i with
    | inl i => exact (inputCoordinate_hasLaw μ ν (.bottom i)).integral_comp hs.aestronglyMeasurable
    | inr j => exact (inputCoordinate_hasLaw μ ν (.left j)).integral_comp ht.aestronglyMeasurable
  simp_rw [factor]
  rw [hI.integral_fun_prod_comp (f := weight) (fun _ => (measurable_pi_apply _).aemeasurable)
    (fun i => (hw i).aestronglyMeasurable)]
  simp_rw [one]
  simp [Fintype.prod_sum_type, Real.exp_add, Real.exp_nat_mul,
    exp_cgf (X := id) hs, exp_cgf (X := id) ht]

/-- Integrability of the boundary density in `prop:rains-ejs`, also when a side is empty. -/
theorem integrable_boundary_exp (m n : ℕ) (s t : ℝ)
    (hs : Integrable (fun x => Real.exp (s*x)) μ)
    (ht : Integrable (fun y => Real.exp (t*y)) ν) :
    Integrable (fun ω => Real.exp (s * D.inputHeight ω m 0 + t * D.inputHeight ω 0 n)) P := by
  by_contra h
  have hz := D.boundary_exp_integral m n s t hs ht
  rw [integral_undef h] at hz
  exact (Real.exp_ne_zero _ hz.symm)

end LatticeGrowth.ConditionalUpdate
