module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

/-! # From logarithmic Stirling errors to a uniform relative error -/

public section

open Filter

namespace LatticeGrowth

/-- An eventual logarithmic error of order `1/n` gives a relative error of the
same order for every positive integer, after absorbing a finite initial segment
in the constant. Used for the local mass estimate in `eq:gLp`. -/
theorem abs_sub_one_le_div_of_log_bound (f : ℕ → ℝ) {A : ℝ} (hA : 0 < A)
    (hf : ∀ᶠ n in atTop, 0 < f n ∧ |Real.log (f n)| ≤ A / (n:ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → |f n-1| ≤ C/(n:ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  let M := max N ⌈A⌉₊
  let B := ∑ k ∈ Finset.range M, |f k - 1| * (k:ℝ)
  refine ⟨max (2*A) B, lt_of_lt_of_le (by linarith : 0 < 2*A) (le_max_left ..), ?_⟩
  intro n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (le_div_iff₀ hn').mpr
  by_cases hm : n < M
  · apply le_trans _ (le_max_right ..)
    exact Finset.single_le_sum (f := fun k : ℕ => |f k - 1| * (k:ℝ))
      (fun k _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg k)) (Finset.mem_range.mpr hm)
  · have hM : M ≤ n := Nat.le_of_not_gt hm
    obtain ⟨hpos, hb⟩ := hN n ((le_max_left ..).trans hM)
    have hAn : A ≤ n := (Nat.le_ceil A).trans
      (by exact_mod_cast ((le_max_right N ⌈A⌉₊).trans hM))
    have hsmall := hb.trans ((div_le_one hn').mpr hAn)
    have h := Real.abs_exp_sub_one_le hsmall
    rw [Real.exp_log hpos] at h
    apply le_trans _ (le_max_left ..)
    calc
      _ ≤ (2 * (A / n)) * n := mul_le_mul_of_nonneg_right
        (h.trans (mul_le_mul_of_nonneg_left hb (by norm_num))) hn'.le
      _ = 2 * A := by rw [mul_assoc, div_mul_cancel₀ _ hn'.ne']

end LatticeGrowth
