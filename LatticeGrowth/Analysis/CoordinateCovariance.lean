module

public import LatticeGrowth.Model.BoundaryInputs
public import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! # Resampling covariance with a boundary coordinate

Replacing one coordinate by an independent copy exchanges the old and new
values under the joint product law. The resulting difference of two evaluations
gives the covariance with the replaced coordinate in `cor:variance-lower-bound`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth

variable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Exchange one input with an independent sample from its marginal law. -/
@[expose] def exchangeInput (s : InputSite) (p : (InputSite → ℝ) × ℝ) :
    (InputSite → ℝ) × ℝ := (Function.update p.1 s p.2, p.1 s)

/-- Exchanging a coordinate with its independent copy preserves the joint law of
the full environment and that extra sample (`cor:variance-lower-bound`). -/
theorem measurePreserving_exchangeInput (s : InputSite) :
    MeasurePreserving (exchangeInput s) ((inputMeasure μ ν).prod (inputMarginal μ ν s))
      ((inputMeasure μ ν).prod (inputMarginal μ ν s)) := by
  let P := inputMeasure μ ν
  let σ := inputMarginal μ ν s
  let S : Set InputSite := {s}
  let rest (ω : InputSite → ℝ) (i : ↥(Sᶜ)) := ω i
  let η := P.map rest
  let read (ω : InputSite → ℝ) := (rest ω, ω s)
  let restore (q : (↥(Sᶜ) → ℝ) × ℝ) (i : InputSite) : ℝ :=
    if h : i = s then q.2 else q.1 ⟨i,h⟩
  have hr : Measurable rest := Measurable.of_eval (fun i => measurable_pi_apply i.val)
  have he : Measurable (fun ω : InputSite → ℝ => ω s) := measurable_pi_apply s
  have hw : Measurable restore := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i = s
    · simpa only [restore, dite_eq_left h] using
        (measurable_snd (α := ↥(Sᶜ) → ℝ) (β := ℝ))
    · simp only [restore, dite_eq_right h]
      fun_prop
  have hind : IndepFun rest (fun ω => ω s) P :=
    ((iIndepFun_inputCoordinate μ ν).indepFun_set Sᶜ S disjoint_compl_left
      (fun i => measurable_pi_apply i)).comp measurable_id (measurable_pi_apply (⟨s,rfl⟩ : S))
  have hread : MeasurePreserving read P (η.prod σ) :=
    (hind.hasLaw_prod (hasLaw_map hr.aemeasurable) (inputCoordinate_hasLaw μ ν s)).measurePreserving
      (hr.prodMk he)
  have hrestore : MeasurePreserving restore (η.prod σ) P := by
    refine ⟨hw, ?_⟩
    rw [← hread.map_eq, Measure.map_map hw hread.measurable]
    have h : restore ∘ read = id := by
      funext ω i
      by_cases hi : i = s <;> simp [restore, read, rest, hi]
    rw [h, Measure.map_id]
  have hassoc := measurePreserving_prodAssoc η σ σ
  have hperm := (hassoc.symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id η).prod (Measure.measurePreserving_swap (μ := σ) (ν := σ))).comp hassoc)
  have h := (hrestore.prod (MeasurePreserving.id σ)).comp
    (hperm.comp (hread.prod (MeasurePreserving.id σ)))
  convert h using 1
  funext p
  apply Prod.ext
  · funext i
    by_cases hi : i = s <;> simp [exchangeInput, restore, read, rest, Function.comp_def,
      MeasurableEquiv.prodAssoc, Prod.map, hi, Function.update_of_ne]
  · rfl

/-- The expected product of the two resampling differences is twice the
covariance in `eq:Covge0`. The joint sample consists of the stationary inputs
and an independent replacement value for the selected coordinate. -/
theorem integral_resampling_eq_two_mul_covariance (s : InputSite)
    {f : (InputSite → ℝ) → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 (inputMeasure μ ν))
    (hs₂ : MemLp id 2 (inputMarginal μ ν s)) :
    (∫ p, (f p.1 - f (Function.update p.1 s p.2)) * (p.1 s - p.2)
      ∂(inputMeasure μ ν).prod (inputMarginal μ ν s)) =
      2 * cov[f, fun ω => ω s; inputMeasure μ ν] := by
  let P := inputMeasure μ ν
  let σ := inputMarginal μ ν s
  let Q := P.prod σ
  let A (p : (InputSite → ℝ) × ℝ) := f p.1
  let B (p : (InputSite → ℝ) × ℝ) := p.1 s
  let C (p : (InputSite → ℝ) × ℝ) := f (Function.update p.1 s p.2)
  let Z (p : (InputSite → ℝ) × ℝ) := p.2
  have hfst : HasLaw Prod.fst P Q := measurePreserving_fst.hasLaw
  have hres := (measurePreserving_exchangeInput μ ν s).hasLaw
  have hcoord := inputCoordinate_hasLaw μ ν s
  have hA : MemLp A 2 Q := hfst.memLp_comp hf₂
  have hB : MemLp B 2 Q := hfst.memLp_comp (hcoord.memLp hs₂)
  have hC : MemLp C 2 Q := hres.memLp_comp hA
  have hZ : MemLp Z 2 Q := measurePreserving_snd.hasLaw.memLp hs₂
  have ha : Measurable A := hf.comp measurable_fst
  have hb : Measurable B := (measurable_pi_apply _).comp measurable_fst
  have h₁ : ∫ p, C p * B p ∂Q = ∫ p, A p * Z p ∂Q :=
    hres.integral_comp (ha.mul measurable_snd).aestronglyMeasurable
  have h₂ : ∫ p, C p * Z p ∂Q = ∫ p, A p * B p ∂Q := by
    have h := hres.integral_comp (ha.mul hb).aestronglyMeasurable
    simpa only [Function.comp_def, Pi.mul_apply, exchangeInput, A, B, C, Z, Function.update_self] using h
  have h₃ : ∫ p, A p * B p ∂Q = ∫ ω, f ω * ω s ∂P :=
    hfst.integral_comp (hf.mul (measurable_pi_apply _)).aestronglyMeasurable
  have h₄ : ∫ p, A p * Z p ∂Q = (∫ ω, f ω ∂P) * ∫ z, z ∂σ :=
    integral_prod_mul f id
  change (∫ p, (A p - C p) * (B p - Z p) ∂Q) = _
  simp_rw [sub_mul, mul_sub]
  have iAB : Integrable (fun p => A p * B p) Q := hA.integrable_mul hB
  have iAZ : Integrable (fun p => A p * Z p) Q := hA.integrable_mul hZ
  have iCB : Integrable (fun p => C p * B p) Q := hC.integrable_mul hB
  have iCZ : Integrable (fun p => C p * Z p) Q := hC.integrable_mul hZ
  have isub : Integrable (fun p => A p * B p - A p * Z p) Q := iAB.sub iAZ
  have jsub : Integrable (fun p => C p * B p - C p * Z p) Q := iCB.sub iCZ
  rw [integral_sub isub jsub, integral_sub iAB iAZ, integral_sub iCB iCZ, h₁, h₂, h₃, h₄,
    covariance_eq_sub hf₂ (hcoord.memLp hs₂), hcoord.integral_eq]
  simp only [Pi.mul_apply, P, σ]
  ring

/-- Monotonicity under one-coordinate replacement makes the covariance with
that coordinate nonnegative, the resampling step of `cor:variance-lower-bound`. -/
theorem covariance_inputCoordinate_nonneg (s : InputSite) {f : (InputSite → ℝ) → ℝ}
    (hf : Measurable f) (hf₂ : MemLp f 2 (inputMeasure μ ν))
    (hs₂ : MemLp id 2 (inputMarginal μ ν s))
    (hsign : ∀ᵐ ω ∂inputMeasure μ ν, ∀ᵐ z ∂inputMarginal μ ν s,
      0 ≤ (f ω - f (Function.update ω s z)) * (ω s - z)) :
    0 ≤ cov[f, fun ω => ω s; inputMeasure μ ν] := by
  have hm : Measurable (fun p : (InputSite → ℝ) × ℝ =>
      (f p.1 - f (Function.update p.1 s p.2)) * (p.1 s - p.2)) :=
    ((hf.comp measurable_fst).sub (hf.comp measurable_update')).mul
      (((measurable_pi_apply _).comp measurable_fst).sub measurable_snd)
  have h := integral_nonneg_of_ae ((Measure.ae_prod_iff_ae_ae
    (measurableSet_le measurable_const hm)).mpr hsign)
  rw [integral_resampling_eq_two_mul_covariance μ ν s hf hf₂ hs₂] at h
  linarith

end LatticeGrowth
