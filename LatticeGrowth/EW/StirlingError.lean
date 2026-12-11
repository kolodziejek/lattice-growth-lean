module

public import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # The finite remainder in the logarithmic Stirling formula -/

public section

open Real Filter
open scoped Topology

namespace LatticeGrowth

/-- Robbins' one-step estimate and the Stirling limit give a remainder between
zero and `1/(12n)` for the logarithmic factorial approximation used in `eq:gLp`. -/
theorem log_factorial_stirling_bounds {n : ℕ} (hn : 0 < n) :
    let main := (n : ℝ) * log n - n + log n / 2 + log (2 * π) / 2
    0 ≤ log (n.factorial : ℝ) - main ∧
      log (n.factorial : ℝ) - main ≤ 1 / (12 * n) := by
  let g (k : ℕ) := log (Stirling.stirlingSeq (k+1)) - 1 / (12 * (k+1 : ℝ))
  have hg : Monotone g := by
    apply monotone_nat_of_le_succ
    intro k
    have h := Stirling.log_stirlingSeq_sdiff_le (k+1)
    have htel : (1:ℝ) / (12 * (k+1)) - 1 / (12 * (k+1+1)) = 1 / (12 * (k+1) * (k+1+1)) := by
      field_simp
      ring
    simp only [g, Nat.cast_add, Nat.cast_one] at h ⊢
    linarith
  have ht := (Real.continuousAt_log (x := √π) (by positivity)).tendsto.comp
    (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
  have hr : Tendsto (fun k : ℕ => 1 / (12 * (k+1 : ℝ))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (12:ℝ)⁻¹
  have hlim : Tendsto g atTop (𝓝 (log (√π))) := by simpa [g] using ht.sub hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hu := hg.ge_of_tendsto hlim k
  have hl := Stirling.le_log_factorial_stirling hn.ne'
  refine ⟨sub_nonneg.mpr hl, ?_⟩
  have hp : (0 : ℝ) < k+1 := by positivity
  simp only [g, Stirling.log_stirlingSeq_formula, Nat.cast_add, Nat.cast_one,
    log_div hp.ne' (exp_pos _).ne', log_exp, log_sqrt pi_pos.le, log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne'] at hu
  simp only [Nat.cast_succ, log_mul (by norm_num : (2:ℝ) ≠ 0) pi_ne_zero]
  linarith

end LatticeGrowth
