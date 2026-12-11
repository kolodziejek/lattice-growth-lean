module

public import LatticeGrowth.Analysis.WeightedWalk
public import LatticeGrowth.Path.ExitMean

/-! # Extraction of boundary sums at a quenched exit

Expanding the exit sum gives decreasing random weights. Measurability of each
quenched exit probability permits a fully dependent random transition field.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Measure ℝ} {q : Ω → TransitionField} (hq : AEMeasurable q P)
    (X : ℕ → Ω → ℝ) (hi : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) η P) (hη : MemLp id 2 η)

include hq hi hlaw hη

/-- The quenched mean of the centered sum through any bounded path exit is
integrable in the environment and satisfies `eq:boundary-sum-extraction`. -/
theorem quenched_exit_extraction {m n length : ℕ} (τ : UpRightPath m n → ℕ)
    (hτ : ∀ π, τ π ≤ length) :
    let F := fun ω => ∫ π, ∑ k ∈ Finset.range (τ π), (X k ω - ∫ x, x ∂η)
      ∂quenchedPathMeasure (q ω) m n
    Integrable F P ∧ (∫ ω, |F ω| ∂P) ≤ 2 * Real.sqrt (length*Var[id; η]) := by
  let h := fun k ω => (quenchedPathMeasure (q ω) m n).real {π | k < τ π}
  let a := fun k ω => X k ω - ∫ x, x ∂η
  have he (ω : Ω) : (∫ π, ∑ k ∈ Finset.range (τ π), a k ω ∂quenchedPathMeasure (q ω) m n) =
      ∑ k ∈ Finset.range length, h k ω * a k ω := integral_through_exit_eq_sum (q ω) τ hτ _
  have hm (i : ℕ) : AEMeasurable (h i) P := (measurable_real_quenchedPathMeasure _).comp_aemeasurable hq
  have hb (i : ℕ) (ω : Ω) : h i ω ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hanti (ω : Ω) : Antitone (fun i => h i ω) := fun _ _ hij =>
    measureReal_mono (fun _ hz => hij.trans_lt hz)
  change Integrable (fun ω => ∫ π, ∑ k ∈ Finset.range (τ π), a k ω ∂quenchedPathMeasure (q ω) m n) P ∧ _
  simp only [he]
  refine ⟨integrable_weighted_sum _ h a (fun i _ =>
    ((hlaw i).memLp hη |>.integrable (by norm_num)).sub (integrable_const _))
    (fun i _ => hm i) (fun i _ => ae_of_all _ (hb i)), ?_⟩
  change (∫ ω, |∫ π, ∑ k ∈ Finset.range (τ π), a k ω ∂quenchedPathMeasure (q ω) m n| ∂P) ≤ _
  simp only [he]
  exact integral_abs_weighted_centered_sum_le X h hi hlaw hη length (fun i _ => hm i)
    (ae_of_all _ fun ω => ⟨fun i _ => hb i ω, (hanti ω).antitoneOn _⟩)

/-- The horizontal and vertical bounds in `lem:seppalainen-boundary-extraction`
with their respective side lengths, including endpoints on the axes. -/
theorem quenched_axis_exit_extraction (m n : ℕ) :
    (∫ ω, |∫ π, ∑ k ∈ Finset.range π.exit.1, (X k ω - ∫ x, x ∂η)
      ∂quenchedPathMeasure (q ω) m n| ∂P) ≤ 2 * Real.sqrt (m*Var[id; η]) ∧
    (∫ ω, |∫ π, ∑ k ∈ Finset.range π.exit.2, (X k ω - ∫ x, x ∂η)
      ∂quenchedPathMeasure (q ω) m n| ∂P) ≤ 2 * Real.sqrt (n*Var[id; η]) :=
  ⟨(quenched_exit_extraction hq X hi hlaw hη (fun π : UpRightPath m n => π.exit.1)
      (fun π => π.exit_le.1)).2,
    (quenched_exit_extraction hq X hi hlaw hη (fun π : UpRightPath m n => π.exit.2)
      (fun π => π.exit_le.2)).2⟩

end LatticeGrowth
