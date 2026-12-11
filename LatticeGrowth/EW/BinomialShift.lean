module

public import LatticeGrowth.EW.Binomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Binomial modes and displacements of the centering point

The mode controls all point masses. Moving the centering point of a mean absolute
deviation changes the sign of its integrand only on the intervening interval.
These two observations yield the off-center comparison in `eq:EW-sharp`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace LatticeGrowth

private theorem adjacent_binomial_mass (p : I) (L k : ℕ) :
    ((k+1 : ℝ) * (1-p.val)) * (binomial L p).real {k+1} =
      (((L:ℝ)-k)*p.val) * (binomial L p).real {k} := by
  rcases lt_trichotomy k L with h | rfl | h
  · have hc : (L.choose (k+1) : ℝ) * (k+1) = L.choose k * ((L:ℝ)-k) := by
      rw [← Nat.cast_sub h.le]
      exact_mod_cast Nat.choose_succ_right_eq L k
    rw [binomial_real_singleton, binomial_real_singleton,
      show L-k = L-(k+1)+1 by omega, pow_succ (1-p.val), pow_succ p.val]
    linear_combination p.val^k * p.val * (1-p.val)^(L-(k+1)) * (1-p.val) * hc
  · simp [binomial_real_singleton]
  · simp [binomial_real_singleton, Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : L < k+1)]

/-- The probability of any binomial count is bounded by the mass at the mode
`⌊(L+1)p⌋` appearing in the proof of `eq:EW-sharp`. -/
theorem binomial_mass_le_mode (p : I) (hp : p.val < 1) (L k : ℕ) :
    (binomial L p).real {k} ≤ (binomial L p).real {⌊((L:ℝ)+1)*p.val⌋₊} := by
  let d := ⌊((L:ℝ)+1)*p.val⌋₊
  let w (a : ℕ) := (binomial L p).real {a}
  have hn : 0 ≤ ((L:ℝ)+1)*p.val := mul_nonneg (by positivity) p.property.1
  have pos (j : ℕ) : 0 < (j+1 : ℝ) * (1-p.val) := mul_pos (by positivity) (sub_pos.mpr hp)
  have increase (j : ℕ) (hj : j < d) : w j ≤ w (j+1) := by
    have h := (Nat.le_floor_iff hn).mp (Nat.succ_le_of_lt hj)
    rw [Nat.cast_succ] at h
    apply (mul_le_mul_iff_right₀ (pos j)).mp
    rw [show (j+1 : ℝ)*(1-p.val)*w (j+1) = _ from adjacent_binomial_mass p L j]
    exact mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
  have decrease (j : ℕ) (hj : d ≤ j) : w (j+1) ≤ w j := by
    have h := (Nat.floor_lt hn).mp (Nat.lt_succ_of_le hj)
    rw [Nat.cast_succ] at h
    apply (mul_le_mul_iff_right₀ (pos j)).mp
    rw [show (j+1 : ℝ)*(1-p.val)*w (j+1) = _ from adjacent_binomial_mass p L j]
    exact mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg
  change w k ≤ w d
  rcases le_total k d with hk | hk
  · have hm : Monotone (fun j => w (min j d)) := by
      apply monotone_nat_of_le_succ
      intro j
      by_cases hj : j < d
      · simpa only [min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj)] using increase j hj
      · simp [min_eq_right (le_of_not_gt hj), min_eq_right (show d ≤ j+1 by omega)]
    simpa [min_eq_left hk] using hm hk
  · exact antitoneOn_nat_Ici_of_succ_le decrease (show d ≤ d from le_rfl) hk hk

/-- Shifting the center from the mean `Lp` to an integer. The central CDF error
controls the linear term. Only atoms between the centers can contribute to
the remainder. This is the off-center step of `eq:EW-sharp`. -/
theorem binomial_deviation_shift (p : I) (L n : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hF : |(binomial L p).real (Iic ⌊(L:ℝ)*p.val⌋₊) - 1/2| ≤ K / Real.sqrt L)
    (hmass : ∀ k : ℕ, (binomial L p).real {k} ≤ K / Real.sqrt L) :
    |(∫ k : ℕ, |(k:ℝ)-n| ∂binomial L p) -
      ∫ k : ℕ, |(k:ℝ)-(L:ℝ)*p.val| ∂binomial L p| ≤
      8 * K * (1+((n:ℝ)-(L:ℝ)*p.val)^2) / Real.sqrt L := by
  let c := (L:ℝ)*p.val
  let d := ⌊c⌋₊
  let r := |(n:ℝ)-c|
  let A := K / Real.sqrt L
  let B := binomial L p
  let S := Finset.Icc (min n d) (max n d)
  let slope (k : ℕ) : ℝ := 2 * (Iic d).indicator 1 k - 1
  let R (k : ℕ) := (|(k:ℝ)-n| - |(k:ℝ)-c|) - ((n:ℝ)-c) * slope k
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) p.property.1
  have hd : (d:ℝ) ≤ c := Nat.floor_le hc
  have hd' : c < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have hr : 0 ≤ r := abs_nonneg _
  have hA : 0 ≤ A := div_nonneg hK (Real.sqrt_nonneg _)
  have hcS : (S.card : ℝ) ≤ r+2 := by
    rcases le_total n d with h | h
    · simp only [S, min_eq_left h, max_eq_right h, Nat.card_Icc,
        Nat.cast_sub (show n ≤ d+1 by omega), Nat.cast_add, Nat.cast_one]
      linarith [neg_le_abs ((n:ℝ)-c)]
    · simp only [S, min_eq_right h, max_eq_left h, Nat.card_Icc,
        Nat.cast_sub (show d ≤ n+1 by omega), Nat.cast_add, Nat.cast_one]
      linarith [le_abs_self ((n:ℝ)-c)]
  have hs : B.real (S : Set ℕ) ≤ (r+2)*A := calc
    _ = ∑ k ∈ S, B.real {k} := (sum_measureReal_singleton S).symm
    _ ≤ ∑ _k ∈ S, A := Finset.sum_le_sum fun k _ => hmass k
    _ = (S.card : ℝ) * A := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcS hA
  have residual (k : ℕ) : |R k| ≤ 2*r*(S : Set ℕ).indicator 1 k := by
    by_cases h : k ∈ S
    · have hdiff : abs (|(k:ℝ)-n| - |(k:ℝ)-c|) ≤ r := by
        simpa [r, abs_sub_comm (c : ℝ), sub_sub_sub_cancel_left] using
          abs_abs_sub_abs_le_abs_sub ((k:ℝ)-n) ((k:ℝ)-c)
      have hslope : |slope k| = 1 := by
        by_cases hk : k ≤ d <;> norm_num [slope, Set.indicator, hk]
      have htri := abs_sub (|(k:ℝ)-n| - |(k:ℝ)-c|) (((n:ℝ)-c)*slope k)
      rw [abs_mul, hslope, mul_one] at htri
      change |R k| ≤ _
      simp only [Set.indicator_of_mem h, Pi.one_apply, mul_one]
      exact htri.trans (by change _ ≤ 2*r; linarith)
    · have hk : k < min n d ∨ max n d < k := by
        apply Classical.or_iff_not_imp_left.mpr
        intro hmin
        exact lt_of_not_ge fun hmax => h (Finset.mem_Icc.mpr ⟨le_of_not_gt hmin,hmax⟩)
      simp only [Set.indicator_of_notMem h, mul_zero, abs_nonpos_iff]
      rcases hk with ho | ho
      · obtain ⟨hn, hk⟩ := lt_min_iff.mp ho
        have hkn : (k:ℝ) ≤ n := by exact_mod_cast hn.le
        have hkc : (k:ℝ) ≤ c := (Nat.le_floor_iff hc).mp hk.le
        simp [R, slope, Set.indicator, hk.le, abs_of_nonpos (sub_nonpos.mpr hkn),
          abs_of_nonpos (sub_nonpos.mpr hkc)]
        ring
      · obtain ⟨hn, hk⟩ := max_lt_iff.mp ho
        have hnk : (n:ℝ) ≤ k := by exact_mod_cast hn.le
        have hck : c ≤ (k:ℝ) := ((Nat.floor_lt hc).mp hk).le
        simp [R, slope, Set.indicator, not_le.mpr hk, abs_of_nonneg (sub_nonneg.mpr hnk),
          abs_of_nonneg (sub_nonneg.mpr hck)]
  have hR : |∫ k, R k ∂B| ≤ 2*r*((r+2)*A) := calc
    _ ≤ ∫ k, |R k| ∂B := abs_integral_le_integral_abs
    _ ≤ ∫ k, 2*r*(S : Set ℕ).indicator 1 k ∂B :=
      integral_mono (integrable_binomial _) (integrable_binomial _) residual
    _ = 2*r * B.real S := by rw [integral_const_mul, integral_indicator_one (by measurability)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have int (f : ℕ → ℝ) : Integrable f B := integrable_binomial f
  have slope_mean : (∫ k, slope k ∂B) = 2*B.real (Iic d)-1 := by
    dsimp only [slope]
    rw [integral_sub (int _) (int _), integral_const_mul, integral_indicator_one measurableSet_Iic]
    simp
  have hsl : |∫ k, slope k ∂B| ≤ 2*A := by
    rw [slope_mean, show 2*B.real (Iic d)-1 = 2*(B.real (Iic d)-1/2) by ring, abs_mul]
    simpa using mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ (2:ℝ))
  have eq : ((∫ k : ℕ, |(k:ℝ)-n| ∂B) - ∫ k : ℕ, |(k:ℝ)-c| ∂B) =
      (∫ k, R k ∂B) + ((n:ℝ)-c) * ∫ k, slope k ∂B := by
    dsimp only [R]
    rw [integral_sub (int fun k => |(k:ℝ)-n| - |(k:ℝ)-c|) (int _),
      integral_sub (int _) (int _), integral_const_mul, sub_add_cancel]
  rw [eq]
  calc
    _ ≤ |∫ k, R k ∂B| + |((n:ℝ)-c) * ∫ k, slope k ∂B| := abs_add_le ..
    _ ≤ 2*r*((r+2)*A) + r*(2*A) := by
      rw [abs_mul]
      exact add_le_add hR (mul_le_mul_of_nonneg_left hsl hr)
    _ = (2*r^2 + 6*r)*A := by ring
    _ ≤ (8*(1+r^2))*A := by
      apply mul_le_mul_of_nonneg_right _ hA
      nlinarith [sq_nonneg (r-1), sq_nonneg r]
    _ = _ := by dsimp [A,r,c]; rw [sq_abs]; ring

end LatticeGrowth
