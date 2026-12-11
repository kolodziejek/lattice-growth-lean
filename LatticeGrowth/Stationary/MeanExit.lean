module

public import LatticeGrowth.Path.ExitMean
public import LatticeGrowth.Stationary.DiniPaths

/-! # Annealed exit lengths of the stationary Dini path law -/

public section

open MeasureTheory ProbabilityTheory

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : ConditionalUpdate μ ν) (hD : D.MonotoneOnGaps)

/-- First average over paths with fixed stationary inputs, then over the inputs
(`eq:variance-exit-lengths`). -/
@[expose] noncomputable def annealedExit {m n : ℕ} (τ : UpRightPath m n → ℕ) : ℝ :=
  ∫ ω, ∫ π, (τ π : ℝ) ∂quenchedPathMeasure (D.transitionField (D.diniRoute hD) ω) m n
    ∂inputMeasure μ ν

noncomputable abbrev meanExitX (m n : ℕ) : ℝ :=
  D.annealedExit hD (fun π : UpRightPath m n => π.exit.1)

noncomputable abbrev meanExitY (m n : ℕ) : ℝ :=
  D.annealedExit hD (fun π : UpRightPath m n => π.exit.2)

theorem integrable_quenched_exit {m n : ℕ} (τ : UpRightPath m n → ℕ) {length : ℕ}
    (hτ : ∀ π, τ π ≤ length) :
    Integrable (fun ω => ∫ π, (τ π : ℝ) ∂quenchedPathMeasure (D.transitionField (D.diniRoute hD) ω) m n)
      (inputMeasure μ ν) := by
  let Q := fun ω => quenchedPathMeasure (D.transitionField (D.diniRoute hD) ω) m n
  have hm := (measurable_integral_quenchedPathMeasure (fun π => (τ π : ℝ))).comp
    (D.measurable_transitionField (measurable_diniRoute hD))
  refine Integrable.of_bound hm.aestronglyMeasurable length (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => Nat.cast_nonneg _))]
  exact (integral_mono (μ := Q ω) Integrable.of_finite (integrable_const (length : ℝ))
    (fun π => Nat.cast_le.mpr (hτ π))).trans_eq (by simp)

theorem annealedExit_eq_sum {m n : ℕ} (τ : UpRightPath m n → ℕ) {length : ℕ}
    (hτ : ∀ π, τ π ≤ length) :
    D.annealedExit hD τ =
      ∫ ω, ∑ k ∈ Finset.range length, (quenchedPathMeasure (D.transitionField (D.diniRoute hD) ω)
        m n).real {π | k < τ π} ∂inputMeasure μ ν := by
  unfold annealedExit
  simp_rw [integral_exit_eq_sum _ τ hτ]

/-- At zero tilt the common-uniform coupling gives the same annealed exit
expectation as the stationary product environment. -/
theorem annealedExit_eq_uniform {m n : ℕ} (τ : UpRightPath m n → ℕ) :
    D.annealedExit hD τ = ∫ ω, ∫ π, (τ π : ℝ) ∂D.diniPathMeasure hD 0 0 ω m n ∂uniformInputMeasure := by
  have ht := (measurePreserving_boundaryQuantileEnvironment μ ν).hasLaw.integral_comp
    (((measurable_integral_quenchedPathMeasure (fun π => (τ π : ℝ))).comp
      (D.measurable_transitionField (measurable_diniRoute hD))).aestronglyMeasurable)
  simpa [annealedExit, diniPathMeasure, diniTransitionField, coupledTransitionField,
    Function.comp_def, show (fun x : ℝ => (0:ℝ)*x) = 0 by funext x; simp] using ht.symm

@[simp] theorem meanExitX_bottom (m : ℕ) : D.meanExitX hD m 0 = m := by
  unfold meanExitX annealedExit
  simp_rw [integral_exit_bottom (f := fun p => (p.1 : ℝ))]
  simp

@[simp] theorem meanExitY_bottom (m : ℕ) : D.meanExitY hD m 0 = 0 := by
  unfold meanExitY annealedExit
  simp_rw [integral_exit_bottom (f := fun p => (p.2 : ℝ))]
  simp

@[simp] theorem meanExitX_left (n : ℕ) : D.meanExitX hD 0 n = 0 := by
  unfold meanExitX annealedExit
  simp_rw [integral_exit_left (f := fun p => (p.1 : ℝ))]
  simp

@[simp] theorem meanExitY_left (n : ℕ) : D.meanExitY hD 0 n = n := by
  unfold meanExitY annealedExit
  simp_rw [integral_exit_left (f := fun p => (p.2 : ℝ))]
  simp

end LatticeGrowth.ConditionalUpdate
