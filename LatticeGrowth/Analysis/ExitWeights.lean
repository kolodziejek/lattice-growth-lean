module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Tactic.Linarith

/-! # Squared resampling weights

The two weights in `prop:varbound` record the squared change on either side of an
independent replacement of a boundary increment.
-/

public section

open MeasureTheory ProbabilityTheory

namespace LatticeGrowth

/-- Expected squared drop from `x` to an independent sample. -/
@[expose] noncomputable def exitWeightPlus (η : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ z, (max (x-z) 0)^2 ∂η

/-- Expected squared increase from `x` to an independent sample. -/
@[expose] noncomputable def exitWeightMinus (η : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ z, (max (z-x) 0)^2 ∂η

theorem measurable_exitWeightPlus (η : Measure ℝ) [SFinite η] : Measurable (exitWeightPlus η) :=
  (show Measurable (fun p : ℝ × ℝ => (max (p.1-p.2) 0)^2) by fun_prop).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_exitWeightMinus (η : Measure ℝ) [SFinite η] : Measurable (exitWeightMinus η) :=
  (show Measurable (fun p : ℝ × ℝ => (max (p.2-p.1) 0)^2) by fun_prop).stronglyMeasurable.integral_prod_right'.measurable

variable {η : Measure ℝ} [IsProbabilityMeasure η]

private theorem exitWeight_means (hη : MemLp id 2 η) :
    (∫ x, exitWeightPlus η x ∂η) = Var[id;η] ∧ (∫ x, exitWeightMinus η x ∂η) = Var[id;η] := by
  let Q := η.prod η
  let Δ := fun p : ℝ × ℝ => p.1 - p.2
  have hx : MemLp Prod.fst 2 Q := hη.comp_fst η
  have hz : MemLp Prod.snd 2 Q := hη.comp_snd η
  have hd : MemLp Δ 2 Q := hx.sub hz
  have hp := hd.pos_part.integrable_sq
  have hn := (hz.sub hx).pos_part.integrable_sq
  change Integrable (fun p : ℝ × ℝ => (max (p.2-p.1) 0)^2) (η.prod η) at hn
  have hsym : (∫ x, exitWeightPlus η x ∂η) = ∫ x, exitWeightMinus η x ∂η :=
    integral_integral_swap hp
  have he : (∫ p, Δ p ∂Q) = 0 := by
    change (∫ p : ℝ × ℝ, p.1 - p.2 ∂η.prod η) = 0
    rw [integral_sub (hx.integrable (by norm_num)) (hz.integrable (by norm_num))]
    have hf : (∫ p : ℝ × ℝ, p.1 ∂Q) = ∫ z, z ∂η := measurePreserving_fst.hasLaw.integral_eq
    have hs : (∫ p : ℝ × ℝ, p.2 ∂Q) = ∫ z, z ∂η := measurePreserving_snd.hasLaw.integral_eq
    rw [hf, hs]
    simp
  have hvar : (∫ p, (Δ p)^2 ∂Q) = 2 * Var[id;η] := by
    have H := variance_add_prod hη hη.neg
    change Var[fun p : ℝ × ℝ => p.1 + -p.2; Q] = _ at H
    simp only [← sub_eq_add_neg, variance_neg] at H
    change Var[Δ;Q] = _ at H
    rw [variance_eq_sub hd, he] at H
    simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, Pi.pow_apply] at H
    linarith
  have hsum : (∫ x, exitWeightPlus η x ∂η) + (∫ x, exitWeightMinus η x ∂η) = 2 * Var[id;η] := by
    rw [← hvar]
    change (∫ x, ∫ z, (max (x - z) 0)^2 ∂η ∂η) +
      (∫ x, ∫ z, (max (z - x) 0)^2 ∂η ∂η) = _
    rw [← integral_prod _ hp, ← integral_prod _ hn, ← integral_add hp hn]
    apply integral_congr_ae (ae_of_all _ fun p => ?_)
    change (max (p.1-p.2) 0)^2 + (max (p.2-p.1) 0)^2 = (p.1-p.2)^2
    rcases le_total p.1 p.2 with h | h
    · simp [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · simp [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
  constructor <;> linarith

/-- The expected positive resampling weight is the variance of one increment. -/
theorem integral_exitWeightPlus (hη : MemLp id 2 η) : (∫ x, exitWeightPlus η x ∂η) = Var[id;η] :=
  (exitWeight_means hη).1

/-- The expected negative resampling weight is also the variance of one increment. -/
theorem integral_exitWeightMinus (hη : MemLp id 2 η) : (∫ x, exitWeightMinus η x ∂η) = Var[id;η] :=
  (exitWeight_means hη).2

private theorem pos_sub_sq_le (x z : ℝ) : (max (x-z) 0)^2 ≤ 2*x^2 + 2*z^2 := by
  rcases le_total x z with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0)]
    positivity
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith [sq_nonneg (x+z)]

private theorem exitWeight_bounds (hη : MemLp id 2 η) (x : ℝ) :
    exitWeightPlus η x ≤ 2*x^2 + 2*(∫ z, z^2 ∂η) ∧
      exitWeightMinus η x ≤ 2*x^2 + 2*(∫ z, z^2 ∂η) := by
  have hz : Integrable (fun z : ℝ => z^2) η := hη.integrable_sq
  have hB := (integrable_const (μ := η) (2*x^2)).add (hz.const_mul 2)
  have he : (∫ z, 2*x^2 + 2*z^2 ∂η) = 2*x^2 + 2*(∫ z, z^2 ∂η) := by
    rw [integral_add (integrable_const _) (hz.const_mul _), integral_const_mul 2 (fun z : ℝ => z^2)]
    simp
  rw [← he]
  constructor
  · exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hB
      (ae_of_all _ fun z => pos_sub_sq_le x z)
  · exact integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hB
      (ae_of_all _ fun z => (pos_sub_sq_le z x).trans_eq (add_comm _ _))

private theorem weight_second_moment {W : ℝ → ℝ} (hW : Measurable W) (hn : ∀ x, 0 ≤ W x)
    (hη : MemLp id 4 η) (hb : ∀ x, W x ≤ 2*x^2 + 2*(∫ z, z^2 ∂η)) :
    MemLp W 2 η ∧ (∫ x, W x ^ 2 ∂η) ≤ 16 * ∫ z, z^4 ∂η := by
  let m₂ := ∫ z, z^2 ∂η
  have hi : Integrable (fun z : ℝ => z^4) η := by
    simpa only [Real.norm_eq_abs, id_eq, (show Even 4 by decide).pow_abs] using
      hη.integrable_norm_pow' (p := 4)
  have hl : MemLp (fun z : ℝ => z^2) 2 η := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    simpa only [← pow_mul] using hi
  have hj : m₂^2 ≤ ∫ z, z^4 ∂η := by
    have H := variance_nonneg (fun z : ℝ => z^2) η
    rw [variance_eq_sub hl] at H
    simpa only [Pi.pow_apply, ← pow_mul, sub_nonneg] using H
  have hB : Integrable (fun x : ℝ => 8*x^4 + 8*m₂^2) η :=
    (hi.const_mul 8).add (integrable_const _)
  have hsq (x : ℝ) : W x ^ 2 ≤ 8*x^4 + 8*m₂^2 := by
    have h := sq_le_sq₀ (hn x) ((hn x).trans (hb x)) |>.2 (hb x)
    change W x^2 ≤ (2*x^2 + 2*m₂)^2 at h
    nlinarith only [h, sq_nonneg (x^2 - m₂)]
  have hwint : Integrable (fun x => W x^2) η :=
    hB.mono' (hW.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (W x))] using hsq x)
  refine ⟨(memLp_two_iff_integrable_sq hW.aestronglyMeasurable).mpr hwint, ?_⟩
  apply (integral_mono hwint hB hsq).trans
  rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  linarith

private theorem plus_moments (hη : MemLp id 4 η) :
    MemLp (exitWeightPlus η) 2 η ∧ (∫ x, exitWeightPlus η x ^ 2 ∂η) ≤ 16 * ∫ z, z^4 ∂η :=
  weight_second_moment (measurable_exitWeightPlus η) (fun _ => integral_nonneg fun _ => sq_nonneg _)
    hη (fun x => (exitWeight_bounds (hη.mono_exponent (by norm_num)) x).1)

private theorem minus_moments (hη : MemLp id 4 η) :
    MemLp (exitWeightMinus η) 2 η ∧ (∫ x, exitWeightMinus η x ^ 2 ∂η) ≤ 16 * ∫ z, z^4 ∂η :=
  weight_second_moment (measurable_exitWeightMinus η) (fun _ => integral_nonneg fun _ => sq_nonneg _)
    hη (fun x => (exitWeight_bounds (hη.mono_exponent (by norm_num)) x).2)

theorem memLp_exitWeightPlus (hη : MemLp id 4 η) : MemLp (exitWeightPlus η) 2 η := (plus_moments hη).1

theorem memLp_exitWeightMinus (hη : MemLp id 4 η) : MemLp (exitWeightMinus η) 2 η := (minus_moments hη).1

/-- Fourth-moment control of the positive squared resampling weight. -/
theorem integral_sq_exitWeightPlus_le (hη : MemLp id 4 η) :
    (∫ x, exitWeightPlus η x ^ 2 ∂η) ≤ 16 * ∫ z, z^4 ∂η := (plus_moments hη).2

/-- Fourth-moment control of the negative squared resampling weight. -/
theorem integral_sq_exitWeightMinus_le (hη : MemLp id 4 η) :
    (∫ x, exitWeightMinus η x ^ 2 ∂η) ≤ 16 * ∫ z, z^4 ∂η := (minus_moments hη).2

theorem variance_exitWeightPlus_le (hη : MemLp id 4 η) :
    Var[exitWeightPlus η; η] ≤ 16 * ∫ z, z^4 ∂η :=
  (variance_le_expectation_sq (measurable_exitWeightPlus η).aestronglyMeasurable).trans (plus_moments hη).2

theorem variance_exitWeightMinus_le (hη : MemLp id 4 η) :
    Var[exitWeightMinus η; η] ≤ 16 * ∫ z, z^4 ∂η :=
  (variance_le_expectation_sq (measurable_exitWeightMinus η).aestronglyMeasurable).trans (minus_moments hη).2

/-- Both squared weights are square-integrable when evaluated at any coordinate
having the prescribed fourth-moment law. -/
theorem memLp_exitWeights_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X η P) (hη : MemLp id 4 η) :
    MemLp (fun ω => exitWeightPlus η (X ω)) 2 P ∧ MemLp (fun ω => exitWeightMinus η (X ω)) 2 P :=
  ⟨hX.memLp_comp (memLp_exitWeightPlus hη), hX.memLp_comp (memLp_exitWeightMinus hη)⟩

end LatticeGrowth
