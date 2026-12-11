module

public import LatticeGrowth.Stationary.Moments
public import Mathlib.Probability.Moments.Tilted
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Tilting the inputs of a finite rectangle

The endpoint height factors through the inputs on the two finite boundary segments
and the bulk uniforms in the rectangle. On this finite product the likelihood
ratio is the product of the boundary density ratios.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace LatticeGrowth

private theorem pi_withDensity_exp {ι : Type*} [Fintype ι] (μ ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (w : ι → ℝ → ℝ)
    (hwInt : ∀ i, Integrable (fun x => Real.exp (w i x)) (μ i))
    (hν : ∀ i, ν i = (μ i).withDensity (fun x => ENNReal.ofReal (Real.exp (w i x)))) :
    Measure.pi ν = (Measure.pi μ).withDensity (fun z => ENNReal.ofReal (Real.exp (∑ i, w i (z i)))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  simp_rw [Real.exp_sum]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (fun i => (hwInt i).restrict))
    (ae_of_all _ (fun x => Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le))),
    integral_fintype_prod_eq_prod (fun i x => Real.exp (w i x)), ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    rw [hν, withDensity_apply _ (hs i)]
    exact ofReal_integral_eq_lintegral_ofReal (hwInt i).restrict (ae_of_all _ (fun _ => (Real.exp_pos _).le))
  · intro _ _; exact integral_nonneg (fun _ => (Real.exp_pos _).le)

private abbrev RectSite (m n : ℕ) := Fin m ⊕ Fin n ⊕ (Fin m × Fin n)

private def rectSite {m n : ℕ} : RectSite m n → InputSite
  | .inl i => .bottom i
  | .inr (.inl j) => .left j
  | .inr (.inr (i,j)) => .bulk i j

private theorem rectSite_injective (m n : ℕ) :
    Function.Injective (rectSite (m := m) (n := n)) := by
  rintro (a | b | ⟨i,j⟩) (c | d | ⟨u,v⟩) h <;> simp_all [rectSite, Fin.ext_iff, Prod.ext_iff]

private def rectInputs {m n : ℕ} (ω : InputSite → ℝ) : RectSite m n → ℝ :=
  fun i => ω (rectSite i)

private def extendRect {m n : ℕ} (z : RectSite m n → ℝ) : InputSite → ℝ
  | .bottom i => if hi : i < m then z (.inl ⟨i,hi⟩) else 0
  | .left j => if hj : j < n then z (.inr (.inl ⟨j,hj⟩)) else 0
  | .bulk i j => if hi : i < m then if hj : j < n then z (.inr (.inr (⟨i,hi⟩,⟨j,hj⟩))) else 0 else 0

private theorem measurable_extendRect (m n : ℕ) :
    Measurable (extendRect (m := m) (n := n)) := by
  apply Measurable.of_eval
  intro u
  cases u with
  | bottom i => by_cases hi : i < m <;> simp [extendRect, hi, measurable_pi_apply]
  | left j => by_cases hj : j < n <;> simp [extendRect, hj, measurable_pi_apply]
  | bulk i j =>
    by_cases hi : i < m <;> by_cases hj : j < n <;> simp [extendRect, hi, hj, measurable_pi_apply]

private theorem rectInputs_law (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (m n : ℕ) :
    HasLaw (rectInputs (m := m) (n := n))
      (Measure.pi (fun i => inputMarginal μ ν (rectSite i))) (inputMeasure μ ν) :=
  ((iIndepFun_inputCoordinate μ ν).precomp (rectSite_injective m n)).hasLaw_pi
    (fun i => inputCoordinate_hasLaw μ ν (rectSite i))

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)

private theorem height_extendRect (m n : ℕ) (ω : InputSite → ℝ) :
    D.inputHeight (extendRect (rectInputs (m := m) (n := n) ω)) m n = D.inputHeight ω m n := by
  apply height_eq_of_eq_on_rectangle
  · intro i hi; simp [extendRect, rectInputs, rectSite, hi]
  · intro j hj; simp [extendRect, rectInputs, rectSite, hj]
  · intro i hi j hj; simp [extendRect, rectInputs, rectSite, hi, hj]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private noncomputable def logWeight {m n : ℕ} (μ ν : Measure ℝ) (a b : ℝ) : RectSite m n → ℝ → ℝ
  | .inl _ => fun x => a*x - cgf id μ a
  | .inr (.inl _) => fun y => b*y - cgf id ν b
  | .inr (.inr _) => fun _ => 0

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem measurable_logWeight {m n : ℕ} (a b : ℝ) (i : RectSite m n) :
    Measurable (logWeight μ ν a b i) := by
  rcases i with (_ | _ | _) <;> dsimp [logWeight] <;> fun_prop

private theorem rect_density {m n : ℕ} (a b : ℝ)
    (ha : Integrable (fun x => Real.exp (a*x)) μ)
    (hb : Integrable (fun x => Real.exp (b*x)) ν) :
    Measure.pi (fun i : RectSite m n =>
      inputMarginal (μ.tilted (fun x => a*x)) (ν.tilted (fun y => b*y)) (rectSite i)) =
    (Measure.pi (fun i => inputMarginal μ ν (rectSite i))).withDensity
      (fun z => ENNReal.ofReal (Real.exp (∑ i, logWeight μ ν a b i (z i)))) := by
  let := isProbabilityMeasure_tilted ha
  let := isProbabilityMeasure_tilted hb
  apply pi_withDensity_exp
  · rintro (_ | _ | _)
    · simpa only [logWeight, rectSite, inputMarginal, Real.exp_sub, div_eq_mul_inv] using
        ha.mul_const (Real.exp (cgf id μ a))⁻¹
    · simpa only [logWeight, rectSite, inputMarginal, Real.exp_sub, div_eq_mul_inv] using
        hb.mul_const (Real.exp (cgf id ν b))⁻¹
    · simp [logWeight, rectSite, inputMarginal]
  · rintro (_ | _ | _)
    · ext s hs
      exact (tilted_mul_apply_cgf' (X := id) hs ha).trans (withDensity_apply _ hs).symm
    · ext s hs
      exact (tilted_mul_apply_cgf' (X := id) hs hb).trans (withDensity_apply _ hs).symm
    · simp [logWeight, rectSite, inputMarginal]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem sum_logWeight (m n : ℕ) (a b : ℝ) (ω : InputSite → ℝ) :
    (∑ i : RectSite m n, logWeight μ ν a b i (rectInputs ω i)) =
      a * D.inputHeight ω m 0 + b * D.inputHeight ω 0 n - m * cgf id μ a - n * cgf id ν b := by
  simp only [Fintype.sum_sum_type, logWeight, rectInputs, rectSite, Finset.sum_const_zero,
    add_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, D.inputHeight_bottom, D.inputHeight_left]
  rw [Fin.sum_univ_eq_sum_range (fun i => ω (.bottom i)) m,
    Fin.sum_univ_eq_sum_range (fun j => ω (.left j)) n]
  ring

/-- Finite-boundary change of measure in `eq:change_measure` and `prop:rains-ejs`.
The original bulk map is kept fixed. Every measurable test of the height has
the same integral under the tilted input law as under this explicit finite density. -/
theorem integral_height_boundary_tilt (m n : ℕ) (a b : ℝ)
    (ha : Integrable (fun x => Real.exp (a*x)) μ)
    (hb : Integrable (fun y => Real.exp (b*y)) ν) (f : ℝ → ℝ) (hf : Measurable f) :
    let := isProbabilityMeasure_tilted ha
    let := isProbabilityMeasure_tilted hb
    (∫ ω, f (D.inputHeight ω m n) ∂inputMeasure (μ.tilted (fun x => a*x)) (ν.tilted (fun y => b*y))) =
      ∫ ω, Real.exp (a * D.inputHeight ω m 0 + b * D.inputHeight ω 0 n
        - m * cgf id μ a - n * cgf id ν b) * f (D.inputHeight ω m n) ∂inputMeasure μ ν := by
  let := isProbabilityMeasure_tilted ha
  let := isProbabilityMeasure_tilted hb
  dsimp only
  let F := fun z : RectSite m n → ℝ => f (D.inputHeight (extendRect z) m n)
  let W := fun z : RectSite m n → ℝ => Real.exp (∑ i, logWeight μ ν a b i (z i))
  have hF : Measurable F := hf.comp ((D.measurable_inputHeight m n).comp (measurable_extendRect m n))
  have hW : Measurable W := Real.measurable_exp.comp <|
    Finset.measurable_fun_sum _ (fun i _ => (measurable_logWeight a b i).comp (measurable_pi_apply i))
  have hleft := (rectInputs_law (μ.tilted (fun x => a*x)) (ν.tilted (fun y => b*y)) m n).integral_comp
    hF.aestronglyMeasurable
  have hright := (rectInputs_law μ ν m n).integral_comp (hW.mul hF).aestronglyMeasurable
  simp only [Function.comp_def, F, D.height_extendRect] at hleft hright
  rw [hleft, rect_density a b ha hb, integral_withDensity_eq_integral_toReal_smul hW.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [W, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, Pi.mul_apply,
    D.sum_logWeight, F, D.height_extendRect] using hright.symm

end ConditionalUpdate
end LatticeGrowth
