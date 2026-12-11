module

public import LatticeGrowth.Stationary.BoundaryExitCovariance

/-! # Stationary variance in terms of the two boundary exit lengths -/

public section

open MeasureTheory ProbabilityTheory

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ConditionalUpdate μ ν}

local notation "P" => inputMeasure μ ν

/-- Both lines of `eq:variance-exit-lengths` in `prop:varbound`, with explicit
fourth-moment bounds on the remainders for the vertical and horizontal exits. -/
theorem variance_exit_lengths (hC : D.ConvexOnGaps) (hμ : MemLp id 4 μ) (hν : MemLp id 4 ν)
    (m n : ℕ) :
    let Δ := (m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]
    let V := Var[fun ω => D.inputHeight ω m n; P]
    |V - (Δ + 2 * Var[id; ν] * D.meanExitY hC.monotoneOnGaps m n)| ≤
        16 * Real.sqrt (∫ z, z^4 ∂ν) * Real.sqrt n ∧
      |V - (-Δ + 2 * Var[id; μ] * D.meanExitX hC.monotoneOnGaps m n)| ≤
        16 * Real.sqrt (∫ z, z^4 ∂μ) * Real.sqrt m := by
  intro Δ V
  let H := fun ω => D.inputHeight ω m n
  let B := fun ω => D.inputHeight ω m 0
  let L := fun ω => D.inputHeight ω 0 n
  obtain ⟨_, hsum, hdiff⟩ := D.height_covariance (hμ.mono_exponent (by norm_num))
    (hν.mono_exponent (by norm_num)) m n
  change V = cov[H, B; P] + cov[H, L; P] at hsum
  change Δ = cov[H, B; P] - cov[H, L; P] at hdiff
  obtain ⟨hX, hY⟩ := covariance_exit_lengths (D := D) hC hμ hν m n
  constructor
  · have heq : V - (Δ + 2 * Var[id; ν] * D.meanExitY hC.monotoneOnGaps m n) =
        2 * (cov[H, L; P] - Var[id; ν] * D.meanExitY hC.monotoneOnGaps m n) := by
      rw [hsum, hdiff]
      ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [H, L]
    linarith only [hY]
  · have heq : V - (-Δ + 2 * Var[id; μ] * D.meanExitX hC.monotoneOnGaps m n) =
        2 * (cov[H, B; P] - Var[id; μ] * D.meanExitX hC.monotoneOnGaps m n) := by
      rw [hsum, hdiff]
      ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [H, B]
    linarith only [hX]

/-- On either coordinate axis both remainders in `prop:varbound` vanish.
Monotone routing and second moments already suffice for these identities. -/
theorem variance_exit_lengths_on_axes (hD : D.MonotoneOnGaps) (hμ : MemLp id 2 μ)
    (hν : MemLp id 2 ν) {m n : ℕ} (haxis : m = 0 ∨ n = 0) :
    let Δ := (m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]
    let V := Var[fun ω => D.inputHeight ω m n; P]
    V = Δ + 2 * Var[id; ν] * D.meanExitY hD m n ∧
      V = -Δ + 2 * Var[id; μ] * D.meanExitX hD m n := by
  rcases haxis with rfl | rfl
  · simp only [Nat.cast_zero, zero_mul, zero_sub, neg_neg, D.meanExitY_left,
      D.meanExitX_left, mul_zero, add_zero, (D.left_variance hν n).2]
    exact ⟨by ring, trivial⟩
  · simp only [Nat.cast_zero, zero_mul, sub_zero, D.meanExitY_bottom, D.meanExitX_bottom,
      mul_zero, add_zero, (D.bottom_variance hμ m).2]
    exact ⟨trivial, by ring⟩

/-- The remainder formulation of `prop:varbound`: one constant depending only on
the boundary laws works on both axes and for all endpoints. -/
theorem exists_variance_exit_remainders (hC : D.ConvexOnGaps) (hμ : MemLp id 4 μ)
    (hν : MemLp id 4 ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m n : ℕ, ∃ RX RY : ℝ,
      let Δ := (m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]
      let V := Var[fun ω => D.inputHeight ω m n; P]
      V = Δ + 2 * Var[id; ν] * D.meanExitY hC.monotoneOnGaps m n + RY ∧
        V = -Δ + 2 * Var[id; μ] * D.meanExitX hC.monotoneOnGaps m n + RX ∧
        |RX| ≤ C * Real.sqrt m ∧ |RY| ≤ C * Real.sqrt n := by
  let a := Real.sqrt (∫ z, z^4 ∂μ)
  let b := Real.sqrt (∫ z, z^4 ∂ν)
  refine ⟨16 * max a b, mul_nonneg (by norm_num)
    ((Real.sqrt_nonneg _).trans (le_max_left a b)), fun m n => ?_⟩
  obtain ⟨hY, hX⟩ := variance_exit_lengths hC hμ hν m n
  dsimp only
  refine ⟨_, _, ?_, ?_, hX.trans ?_, hY.trans ?_⟩
  · ring
  · ring
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left a b) (by norm_num)) (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right a b) (by norm_num)) (Real.sqrt_nonneg _)

end LatticeGrowth.ConditionalUpdate
