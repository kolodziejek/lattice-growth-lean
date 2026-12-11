module

public import LatticeGrowth.Path.ExitTranslation

/-! # Exit rewards and quenched tail sums -/

public section

open MeasureTheory Set

namespace LatticeGrowth

/-- A boundary reward accumulated through a bounded exit is the sum of its
increments times the corresponding quenched tail probabilities
(`eq:boundary-sum-extraction`). The exit need not be a stopping time. -/
theorem integral_through_exit_eq_sum (q : TransitionField) {m n : ℕ}
    (τ : UpRightPath m n → ℕ) {length : ℕ} (hτ : ∀ π, τ π ≤ length) (a : ℕ → ℝ) :
    (∫ π, ∑ k ∈ Finset.range (τ π), a k ∂quenchedPathMeasure q m n) =
      ∑ k ∈ Finset.range length, (quenchedPathMeasure q m n).real {π | k < τ π} * a k := by
  classical
  let r (k : ℕ) := ({π | k < τ π} : Set (UpRightPath m n)).indicator (fun _ => a k)
  have he (π : UpRightPath m n) :
      ∑ k ∈ Finset.range (τ π), a k = ∑ k ∈ Finset.range length, r k π := by
    have hh : (Finset.range length).filter (fun k => k < τ π) = Finset.range (τ π) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      exact and_iff_right_of_imp (fun h => h.trans_le (hτ π))
    rw [← hh, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by by_cases hk : k < τ π <;> simp [r, hk]
  simp_rw [he]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact Finset.sum_congr rfl fun k _ => integral_indicator_const _ MeasurableSet.of_discrete

/-- The quenched mean of a bounded exit coordinate is its finite tail sum. -/
theorem integral_exit_eq_sum (q : TransitionField) {m n : ℕ} (τ : UpRightPath m n → ℕ)
    {length : ℕ} (hτ : ∀ π, τ π ≤ length) :
    (∫ π, (τ π : ℝ) ∂quenchedPathMeasure q m n) =
      ∑ k ∈ Finset.range length, (quenchedPathMeasure q m n).real {π | k < τ π} := by
  simpa using integral_through_exit_eq_sum q τ hτ (fun _ => 1)

@[simp] theorem integral_exit_bottom (q : TransitionField) (m : ℕ) (f : ℕ × ℕ → ℝ) :
    (∫ π, f π.exit ∂quenchedPathMeasure q m 0) = f (m,0) := by
  rw [integral_quenchedPathMeasure, Fintype.sum_unique, Subsingleton.elim default (UpRightPath.bottom m)]
  simp

@[simp] theorem integral_exit_left (q : TransitionField) (n : ℕ) (f : ℕ × ℕ → ℝ) :
    (∫ π, f π.exit ∂quenchedPathMeasure q 0 n) = f (0,n) := by
  rw [integral_quenchedPathMeasure, Fintype.sum_unique, Subsingleton.elim default (UpRightPath.left n)]
  simp

end LatticeGrowth
