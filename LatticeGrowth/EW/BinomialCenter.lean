module

public import LatticeGrowth.EW.Binomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The exact binomial absolute deviation at the mean

The signed deviations of the binomial masses telescope on any initial interval.
Truncating at the integer part of the mean gives de Moivre's identity, the
starting point for the estimate `eq:gLp` in the Edwards–Wilkinson corollary.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace LatticeGrowth

private theorem weighted_binomial_mass (p : I) (n k : ℕ) :
    (k+1 : ℝ) * (binomial (n+1) p).real {k+1} =
      ((n+1 : ℝ) * p.val) * (binomial n p).real {k} := by
  have hc : ((n+1 : ℝ) * n.choose k) = ((n+1).choose (k+1) : ℝ) * (k+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  simp only [binomial_real_singleton, Nat.add_sub_add_right, pow_succ p.val]
  linear_combination -(p.val ^ k * p.val * (1-p.val) ^ (n-k)) * hc

private theorem binomial_signed_prefix (p : I) (n d : ℕ) :
    (∑ k ∈ Finset.range (d+1), ((n+1 : ℝ) * p.val - k) * (binomial (n+1) p).real {k}) =
      (n+1 : ℝ) * p.val * (1-p.val) * (binomial n p).real {d} := by
  induction d with
  | zero =>
    simp [pow_succ]
    ring
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, sub_mul, weighted_binomial_mass,
      binomial_mass_succ]
    ring

/-- De Moivre's identity for the absolute deviation at the mean of a binomial
law, as used in `eq:gLp`. The point mass on the right is for one fewer trial.
The identity includes both deterministic endpoint laws. -/
theorem binomial_abs_deviation_at_mean (p : I) (n : ℕ) :
    (∫ k : ℕ, |(k : ℝ) - (n+1 : ℝ) * p.val| ∂binomial (n+1) p) =
      2 * (n+1 : ℝ) * p.val * (1-p.val) *
        (binomial n p).real {⌊(n+1 : ℝ) * p.val⌋₊} := by
  let c : ℝ := (n+1 : ℝ) * p.val
  let d := ⌊c⌋₊
  let below (k : ℕ) := if k ≤ d then c - k else 0
  let B := binomial (n+1) p
  have hnon : 0 ≤ c := mul_nonneg (by positivity) p.property.1
  have hd : d ≤ n+1 := by
    have hc : c ≤ ((n+1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one, mul_one] using
        mul_le_mul_of_nonneg_left p.property.2 (show 0 ≤ (n+1 : ℝ) by positivity)
    exact Nat.floor_le_of_le hc
  have split (k : ℕ) : |(k : ℝ) - c| = ((k : ℝ) - c) + 2 * below k := by
    by_cases h : k ≤ d
    · have h' := (Nat.le_floor_iff hnon).mp h
      rw [abs_of_nonpos (sub_nonpos.mpr h')]
      simp only [below, h, ↓reduceIte]
      ring
    · have h' := le_of_lt (lt_of_not_ge (mt (Nat.le_floor_iff hnon).mpr h))
      rw [abs_of_nonneg (sub_nonneg.mpr h')]
      simp [below, h]
  have centered : (∫ k : ℕ, (k : ℝ) - c ∂B) = 0 := by
    rw [integral_sub (integrable_binomial _) (integrable_const _), integral_const,
      integral_binomial_cast]
    simp [c, mul_comm]
  have short : (∫ k, below k ∂B) =
      ∑ k ∈ Finset.range (d+1), (c-k) * B.real {k} := by
    rw [show (∫ k, below k ∂B) =
      ∑ k ∈ Finset.range (n+2), B.real {k} * below k by
      simp only [B, integral_binomial, Nat.range_succ_eq_Iic, binomial_real_singleton, smul_eq_mul]]
    calc
      _ = ∑ k ∈ Finset.range (d+1), B.real {k} * below k := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro k _ h
        have h' : ¬ k ≤ d := by simpa [Nat.lt_succ_iff] using h
        simp [below, h']
      _ = _ := Finset.sum_congr rfl fun k hk => by
        have h' : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        simp [below, h', mul_comm]
  change (∫ k : ℕ, |(k : ℝ) - c| ∂B) = _
  simp_rw [split]
  rw [integral_add (integrable_binomial _) (integrable_binomial _),
    centered, zero_add, integral_const_mul, short, binomial_signed_prefix]
  ring

end LatticeGrowth
