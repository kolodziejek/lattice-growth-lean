module

public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Tactic.Ring

/-! # The binomial solution of the Edwards–Wilkinson variance recursion -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval ProbabilityTheory

namespace LatticeGrowth

/-- Pascal recursion for the point masses in the binomial law. -/
theorem binomial_mass_succ (p : I) (n k : ℕ) :
    (binomial (n+1) p).real {k+1} =
      (1-p.val) * (binomial n p).real {k+1} + p.val * (binomial n p).real {k} := by
  simp only [binomial_real_singleton, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
  by_cases h : k < n
  · have hh : n-k = n-(k+1)+1 := by omega
    rw [hh, pow_succ (1-p.val), pow_succ p.val]
    ring
  · have hh : n.choose (k+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [hh, Nat.cast_zero, add_zero, zero_mul, mul_zero, zero_add, pow_succ p.val]
    ring

/-- Adding one Bernoulli trial splits every binomial expectation into its
fail and success cases (the recursion used in `eq:EW-binomial-variance`). -/
theorem integral_binomial_succ (p : I) (n : ℕ) (f : ℕ → ℝ) :
    (∫ k, f k ∂binomial (n+1) p) =
      (1-p.val) * (∫ k, f k ∂binomial n p) + p.val * ∫ k, f (k+1) ∂binomial n p := by
  have formula (r : ℕ) (g : ℕ → ℝ) :
      (∫ k, g k ∂binomial r p) =
        ∑ k ∈ Finset.range (r+1), (binomial r p).real {k} * g k := by
    simp only [integral_binomial, Nat.range_succ_eq_Iic, binomial_real_singleton, smul_eq_mul]
  let w (k : ℕ) := (binomial n p).real {k}
  have last : w (n+1) = 0 := by simp [w, binomial_real_singleton]
  have shift : (∑ k ∈ Finset.range (n+1), w (k+1) * f (k+1)) + w 0 * f 0 =
      ∑ k ∈ Finset.range (n+1), w k * f k := by
    rw [← Finset.sum_range_succ' (fun k => w k * f k), Finset.sum_range_succ, last, zero_mul, add_zero]
  rw [formula, formula, formula, Finset.sum_range_succ']
  simp_rw [binomial_mass_succ, add_mul, Finset.sum_add_distrib, mul_assoc]
  simp only [← Finset.mul_sum, binomial_real_zero, pow_succ]
  change (1-p.val) * (∑ k ∈ Finset.range (n+1), w (k+1) * f (k+1)) +
      p.val * (∑ k ∈ Finset.range (n+1), w k * f (k+1)) +
        ((1-p.val)^n * (1-p.val)) * f 0 = _
  rw [← shift, show w 0 = (1-p.val)^n from binomial_real_zero ..]
  ring

/-- The expected absolute displacement from `n` after `m+n` Bernoulli trials,
the scalar term in the exact variance formula `eq:EW-binomial-variance`. -/
@[expose] noncomputable def binomialDeviation (p : I) (m n : ℕ) : ℝ :=
  ∫ k : ℕ, |(k : ℝ) - n| ∂binomial (m+n) p

/-- Mean of the natural-valued binomial count, viewed as a real random variable. -/
theorem integral_binomial_cast (p : I) (n : ℕ) :
    (∫ k : ℕ, (k : ℝ) ∂binomial n p) = p.val * n :=
  integral_of_hasLaw_binomial (MeasurePreserving.hasLaw ⟨Measurable.of_discrete, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) (Bin(ℝ, n, p)) (binomial n p))

@[simp] theorem binomialDeviation_bottom (p : I) (m : ℕ) :
    binomialDeviation p m 0 = m * p.val := by
  simpa [binomialDeviation, mul_comm] using integral_binomial_cast p m

@[simp] theorem binomialDeviation_left (p : I) (n : ℕ) :
    binomialDeviation p 0 n = n * (1-p.val) := by
  have hs : ∀ᵐ k ∂binomial n p, k ≤ n := ae_le_of_hasLaw_binomial (MeasurePreserving.id _).hasLaw
  have habs : (fun k : ℕ => |(k : ℝ) - n|) =ᵐ[binomial n p] fun k => n - (k : ℝ) := by
    filter_upwards [hs] with k hk
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hk))]
  simp only [binomialDeviation, zero_add]
  rw [integral_congr_ae habs, integral_sub (integrable_const _) (integrable_binomial _),
    integral_const, integral_binomial_cast]
  simp
  ring

/-- The two-neighbor recursion for the binomial expectation in `prop:EW-variance`. -/
theorem binomialDeviation_succ_succ (p : I) (m n : ℕ) :
    binomialDeviation p (m+1) (n+1) = (1-p.val) * binomialDeviation p m (n+1) +
      p.val * binomialDeviation p (m+1) n := by
  simp only [binomialDeviation]
  rw [show (m+1)+(n+1) = (m+(n+1))+1 by omega, integral_binomial_succ]
  rw [show (m+1)+n = m+(n+1) by omega]
  simp

/-- Any solution of the axis-value problem in `prop:EW-variance` is the scaled
mean absolute binomial displacement, also at the origin and on both axes. -/
theorem eq_mul_binomialDeviation (p : I) (c : ℝ) (v : ℕ → ℕ → ℝ)
    (hb : ∀ m, v m 0 = c * (m * p.val)) (hl : ∀ n, v 0 n = c * (n * (1-p.val)))
    (hs : ∀ m n, v (m+1) (n+1) = (1-p.val)*v m (n+1) + p.val*v (m+1) n)
    (m n : ℕ) : v m n = c * binomialDeviation p m n := by
  induction m generalizing n with
  | zero => simpa only [binomialDeviation_left] using hl n
  | succ m west =>
    induction n with
    | zero => simpa only [binomialDeviation_bottom] using hb (m+1)
    | succ n south =>
      rw [hs, west, south, binomialDeviation_succ_succ]
      ring

end LatticeGrowth
