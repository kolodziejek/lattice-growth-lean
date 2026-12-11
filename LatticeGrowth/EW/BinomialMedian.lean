module

public import LatticeGrowth.EW.Binomial
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A median bracket for the binomial distribution

At an integer mean the upper and lower masses at equal distances have a single
crossing. Their first centered moments agree, which bounds the two tails by one
half. Ordering the Bernoulli parameter then brackets a median for general means.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace LatticeGrowth

private abbrev mass (p : I) (N k : ℕ) : ℝ := (binomial N p).real {k}

private theorem mass_zero (p : I) {N k : ℕ} (h : N < k) : mass p N k = 0 := by
  simp [mass, binomial_real_singleton, Nat.choose_eq_zero_of_lt h]

private theorem mass_ratio {p : I} {m r k : ℕ}
    (hmean : ((m:ℝ)+r) * p.val = m) (hk : k < m+r) :
    mass p (m+r) (k+1) * ((k:ℝ)+1) * r = mass p (m+r) k * ((m:ℝ)+r-k) * m := by
  let N := m+r
  have hc : ((N.choose (k+1) : ℕ) : ℝ)*((k:ℝ)+1) =
      (N.choose k : ℝ)*((N:ℝ)-k) := by
    rw [← Nat.cast_sub (R := ℝ) (show k ≤ N from hk.le)]
    exact_mod_cast Nat.choose_succ_right_eq N k
  have he : N-k = N-(k+1)+1 := by dsimp [N]; omega
  have ht : r * p.val = m * (1-p.val) := by linarith only [hmean]
  change mass p N (k+1) * _ * _ = mass p N k * _ * _
  simp only [mass, binomial_real_singleton]
  rw [he, pow_succ (1-p.val), pow_succ p.val]
  rw [show (m:ℝ)+r-k = (N:ℝ)-k by simp [N]]
  linear_combination (p.val ^ k * (1-p.val) ^ (N-(k+1)) * (p.val*r)) * hc +
    ((N.choose k : ℝ) * ((N:ℝ)-k) * p.val^k * (1-p.val) ^ (N-(k+1))) * ht

private def upward (m r j : ℕ) : ℝ := ((r:ℝ)-j)*m / (((m:ℝ)+j+1)*r)
private def downward (m r j : ℕ) : ℝ := ((m:ℝ)-j)*r / (((r:ℝ)+j+1)*m)

private theorem right_step {p : I} {m r : ℕ} (hr : 0 < r)
    (hmn : ((m:ℝ)+r)*p.val = m) {j : ℕ} (hj : j < r) :
    mass p (m+r) (m+(j+1)) = mass p (m+r) (m+j) * upward m r j := by
  have h := mass_ratio hmn (k := m+j) (by omega)
  simp only [Nat.cast_add] at h
  rw [upward, ← mul_div_assoc, eq_div_iff (by positivity)]
  rw [← Nat.add_assoc]
  linear_combination h

private theorem left_step {p : I} {m r : ℕ} (hm : 0 < m)
    (hmn : ((m:ℝ)+r)*p.val = m) {j : ℕ} (hj : j < m) :
    mass p (m+r) (m-(j+1)) = mass p (m+r) (m-j) * downward m r j := by
  have h := mass_ratio hmn (k := m-(j+1)) (by omega)
  rw [show m-(j+1)+1 = m-j by omega, Nat.cast_sub (by omega : j+1 ≤ m), Nat.cast_succ] at h
  rw [downward, ← mul_div_assoc, eq_div_iff (by positivity)]
  linear_combination -h

/-- The factor on the right decreases in the distance from the mean when `r ≤ m`. -/
private theorem rate_cross (m r j : ℕ) (hm : 0 < m) (hr : 0 < r) :
    upward m r j ≤ downward m r j ↔
      ((m:ℝ)-r)*(m*r - (m+r)*j*(j+1)) ≤ 0 := by
  rw [upward, downward, div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith only [h]

private theorem offset_rates (m r j : ℕ) (hr : 0 < r) (hrm : r ≤ m) :
    upward m r (j+1) ≤ downward m r j := by
  have hm : 0 < m := by omega
  rw [upward, downward, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have hm2 : (r:ℝ)^2 ≤ (m:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hrm) _
  have hs : (0:ℝ) ≤ ((m:ℝ)^2-r^2)*j*(j+2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hm2) (by positivity)) (by positivity)
  nlinarith only [hs, sq_nonneg (m:ℝ), show (0:ℝ) ≤ 2*m*r^2 from by positivity]

/-- Once a right mass drops below its reflection, all subsequent right masses stay below. -/
private theorem tail_crossing {p : I} {m r : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    (hmn : ((m:ℝ)+r)*p.val = m) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ m →
      mass p (m+r) (m+i) < mass p (m+r) (m-i) →
      mass p (m+r) (m+j) ≤ mass p (m+r) (m-j) := by
  intro i j hij hj hi
  have hm : 0 < m := by omega
  let A (k : ℕ) := mass p (m+r) (m+k)
  let B (k : ℕ) := mass p (m+r) (m-k)
  change A i < B i at hi
  change A j ≤ B j
  by_cases hjr : r < j
  · rw [show A j = 0 by apply mass_zero; omega]; exact measureReal_nonneg
  have grow (k : ℕ) (hk : k < r) (hrate : downward m r k ≤ upward m r k) (h : B k ≤ A k) :
      B (k+1) ≤ A (k+1) := by
    change mass _ _ _ ≤ mass _ _ _
    rw [right_step hr hmn hk, left_step hm hmn (by omega)]
    exact mul_le_mul h hrate (div_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show k ≤ m by omega))) (by positivity)) (by positivity)) measureReal_nonneg
  have decline (k : ℕ) (hk : k < r) (hrate : upward m r k ≤ downward m r k) (h : A k ≤ B k) :
      A (k+1) ≤ B (k+1) := by
    change mass _ _ _ ≤ mass _ _ _
    rw [right_step hr hmn hk, left_step hm hmn (by omega)]
    exact mul_le_mul h hrate (div_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hk.le)) (by positivity)) (by positivity)) measureReal_nonneg
  have future (k : ℕ) (hik : i ≤ k) : upward m r k ≤ downward m r k := by
    by_contra! h
    have xpos : 0 < ((m:ℝ)-r)*(m*r - (m+r)*k*(k+1)) :=
      lt_of_not_ge (mt (rate_cross m r k hm hr).mpr h.not_ge)
    have earlier (a : ℕ) (hak : a ≤ k) : downward m r a ≤ upward m r a := by
      have ha : (a:ℝ) ≤ k := by exact_mod_cast hak
      have hz : (m+r : ℝ)*a*(a+1) ≤ (m+r)*k*(k+1) := by gcongr
      have hfactor := mul_le_mul_of_nonneg_left (sub_le_sub_left hz ((m:ℝ)*r))
        (sub_nonneg.mpr (show (r:ℝ) ≤ m by exact_mod_cast hrm))
      exact le_of_not_ge (mt (rate_cross m r a hm hr).mp (by linarith only [xpos,hfactor]))
    have before (a : ℕ) (hai : a ≤ i) : B a ≤ A a := by
      induction a with
      | zero => simp [A,B]
      | succ a ih => exact grow a (by omega) (earlier a (by omega)) (ih (by omega))
    exact hi.not_ge (before i le_rfl)
  induction j, hij using Nat.le_induction with
  | base => exact hi.le
  | succ k hik ih => exact decline k (by omega) (future k hik) (ih (by omega) (by omega))

/-- Moving the reflection by one gives a termwise comparison for the opposite tail. -/
private theorem offset_tail {p : I} {m r : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    (hmn : ((m:ℝ)+r)*p.val = m) (j : ℕ) (hj : j < m) :
    mass p (m+r) (m+(j+1)) ≤ mass p (m+r) (m-j) := by
  have hm : 0 < m := by omega
  by_cases h : j < r
  · induction j with
    | zero =>
      rw [right_step hr hmn h, Nat.sub_zero]
      apply mul_le_of_le_one_right measureReal_nonneg
      rw [upward, div_le_one (by positivity)]
      simp
      nlinarith [show (0:ℝ) ≤ r by positivity]
    | succ k ih =>
      rw [right_step hr hmn h, left_step hm hmn (show k < m by omega)]
      apply mul_le_mul (ih (by omega) (by omega)) (offset_rates m r k hr hrm) _ measureReal_nonneg
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le)) (by positivity)) (by positivity)
  · rw [mass_zero p (by omega : m+r < m+(j+1))]; exact measureReal_nonneg

private theorem split_at_mean (p : I) (m r : ℕ) (hrm : r ≤ m) (f : ℕ → ℝ) :
    (∫ k, f k ∂binomial (m+r) p) = mass p (m+r) m * f m +
      ∑ j ∈ Finset.range m, (mass p (m+r) (m+(j+1))*f (m+(j+1)) +
        mass p (m+r) (m-(j+1))*f (m-(j+1))) := by
  let w (k : ℕ) := mass p (m+r) k * f k
  have formula : (∫ k, f k ∂binomial (m+r) p) = ∑ k ∈ Finset.range (m+1+r), w k := by
    simp only [w, mass, binomial_real_singleton, integral_binomial, smul_eq_mul,
      show m+1+r=m+r+1 by omega, Nat.range_succ_eq_Iic]
  have reflection := Finset.sum_range_reflect w m
  have extSum : ∑ j ∈ Finset.range r, w (m+1+j) = ∑ j ∈ Finset.range m, w (m+1+j) := by
    apply Finset.sum_subset (Finset.range_mono hrm)
    intro k _ h
    simp only [Finset.mem_range, not_lt] at h
    simp [w, mass_zero p (by omega : m+r < m+1+k)]
  rw [formula, Finset.sum_range_add, Finset.sum_range_succ, extSum, ← reflection, Finset.sum_add_distrib]
  simp only [w, show (fun j => m-1-j) = fun j => m-(j+1) by funext j; omega,
    show (fun j => m+1+j) = fun j => m+(j+1) by funext j; omega]
  ring

/-- With one crossing from positive to negative, zero first moment forces nonnegative total mass. -/
private theorem sum_nonneg_of_crossing {m : ℕ} {d : ℕ → ℝ}
    (hc : ∀ i j, i ≤ j → j < m → d i < 0 → d j ≤ 0)
    (hz : ∑ i ∈ Finset.range m, ((i:ℝ)+1)*d i = 0) :
    0 ≤ ∑ i ∈ Finset.range m, d i := by
  classical
  by_cases hn : ∃ k, k < m ∧ d k < 0
  · let k := Nat.find hn
    have hk := Nat.find_spec hn
    have bound (i : ℕ) (hi : i < m) : ((i:ℝ)+1)*d i ≤ ((k:ℝ)+1)*d i := by
      rcases lt_or_ge i k with h | h
      · have hd : 0 ≤ d i := by
          by_contra! hneg
          exact (Nat.find_min hn h) ⟨hi,hneg⟩
        gcongr
      · apply mul_le_mul_of_nonpos_right _ (hc k i h hi hk.2)
        gcongr
    have h := Finset.sum_le_sum (s := Finset.range m) (fun i hi => bound i (Finset.mem_range.mp hi))
    rw [hz, ← Finset.mul_sum] at h
    exact nonneg_of_mul_nonneg_right h (by positivity : 0 < (k:ℝ)+1)
  · apply Finset.sum_nonneg
    intro i hi
    exact le_of_not_gt fun h => hn ⟨i,Finset.mem_range.mp hi,h⟩

private def lowerSign (m : ℕ) (k : ℕ) : ℝ := if k < m then 1 else -1
private def upperSign (m : ℕ) (k : ℕ) : ℝ := if k ≤ m then 1 else -1

/-- The two signed tail probabilities when the integer mean is in the right half. -/
private theorem median_right {p : I} {m r : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    (hmn : ((m:ℝ)+r)*p.val = m) :
    (∫ k, lowerSign m k ∂binomial (m+r) p) ≤ 0 ∧ 0 ≤ ∫ k, upperSign m k ∂binomial (m+r) p := by
  let w := mass p (m+r)
  let A (j : ℕ) := w (m+(j+1))
  let B (j : ℕ) := w (m-(j+1))
  have hz : (∫ k : ℕ, (k:ℝ)-m ∂binomial (m+r) p) = 0 := by
    rw [integral_sub (integrable_binomial _) (integrable_const _), integral_binomial_cast]
    simp only [integral_const, probReal_univ, one_smul, Nat.cast_add]
    linarith only [hmn]
  have signed : ∑ j ∈ Finset.range m, ((j:ℝ)+1)*(A j-B j) = 0 := by
    rw [split_at_mean p m r hrm] at hz
    simp only [sub_self, mul_zero, zero_add] at hz
    rw [← hz]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm : j+1 ≤ m := Finset.mem_range.mp hj
    simp only [A, B, w, Nat.cast_sub hjm, Nat.cast_add, Nat.cast_one]
    ring
  have hnon := sum_nonneg_of_crossing (d := fun j => A j-B j) (fun i j hij hj hi =>
    sub_nonpos.mpr (tail_crossing hr hrm hmn (Nat.succ_le_succ hij) (by omega) (sub_neg.mp hi))) signed
  have off : ∑ j ∈ Finset.range m, A j ≤ w m + ∑ j ∈ Finset.range m, B j := by
    have ho := Finset.sum_le_sum (s := Finset.range m) fun j hj =>
      offset_tail hr hrm hmn j (Finset.mem_range.mp hj)
    change ∑ j ∈ Finset.range m, A j ≤ ∑ j ∈ Finset.range m, w (m-j) at ho
    have hsh := Finset.sum_range_succ' (fun j => w (m-j)) m
    rw [Finset.sum_range_succ] at hsh
    change ∑ j ∈ Finset.range m, w (m-j) + w (m-m) = (∑ j ∈ Finset.range m, B j) + w (m-0) at hsh
    simp only [Nat.sub_self, Nat.sub_zero] at hsh
    linarith only [ho, hsh, (show 0 ≤ w 0 from measureReal_nonneg)]
  have split (type : Bool) :
      (∫ k, (if type then upperSign else lowerSign) m k ∂binomial (m+r) p) =
        (if type then w m else -w m) + (∑ j ∈ Finset.range m, B j) - ∑ j ∈ Finset.range m, A j := by
    rw [split_at_mean p m r hrm]
    have aux (j : ℕ) (hj : j ∈ Finset.range m) :
        w (m+(j+1)) * (if type then upperSign else lowerSign) m (m+(j+1)) +
        w (m-(j+1)) * (if type then upperSign else lowerSign) m (m-(j+1)) = B j - A j := by
      have hh := Finset.mem_range.mp hj
      cases type <;> simp [upperSign, lowerSign, A, B, show m-(j+1) < m by omega, sub_eq_neg_add]
    rw [show (∑ j ∈ Finset.range m, _) = ∑ j ∈ Finset.range m, (B j - A j) from Finset.sum_congr rfl aux,
      Finset.sum_sub_distrib]
    cases type <;> simp [upperSign, lowerSign, w] <;> ring
  rw [Finset.sum_sub_distrib] at hnon
  constructor
  · have h := split false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    linarith only [h, hnon, (show 0 ≤ w m from measureReal_nonneg)]
  · have h := split true
    simp only [↓reduceIte] at h
    linarith only [h, off]

private theorem integral_reflect (p : I) (N : ℕ) (f : ℕ → ℝ) :
    (∫ k, f k ∂binomial N p) = ∫ k, f (N-k) ∂binomial N (unitInterval.symm p) := by
  let w (k : ℕ) := mass p N k * f k
  have formula (q : I) (g : ℕ → ℝ) :
      (∫ k, g k ∂binomial N q) = ∑ k ∈ Finset.range (N+1), mass q N k * g k := by
    simp [mass, integral_binomial, Nat.range_succ_eq_Iic, binomial_real_singleton, smul_eq_mul]
  rw [formula, formula]
  change ∑ k ∈ Finset.range (N+1), w k = _
  rw [← Finset.sum_range_reflect w (N+1)]
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_range.mp hk
  have hkN : k ≤ N := by omega
  simp only [w, mass, binomial_real_singleton, Nat.add_sub_cancel, Nat.sub_sub_self hkN,
    Nat.choose_symm hkN, unitInterval.coe_symm_eq, sub_sub_cancel]
  ring

private theorem signs_right {p : I} (m r : ℕ) (hrm : r ≤ m)
    (hmn : ((m:ℝ)+r)*p.val = m) :
    (∫ k, lowerSign m k ∂binomial (m+r) p) ≤ 0 ∧ 0 ≤ ∫ k, upperSign m k ∂binomial (m+r) p := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [binomial_zero, lowerSign, upperSign]
    · have h1 : p.val = 1 := by
        simp only [Nat.cast_zero, add_zero] at hmn
        exact (mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m:ℝ) ≠ 0)) (hmn.trans (mul_one _).symm)
      have hd : binomial m p = Measure.dirac m := by
        apply Measure.ext_of_measureReal_singleton
        intro k
        by_cases h : k = m
        · subst k; simp [h1]
        · by_cases hk : k < m
          · simp [binomial_real_singleton, h1, Ne.symm h, Nat.sub_ne_zero_of_lt hk]
          · simp [binomial_real_singleton, Nat.choose_eq_zero_of_lt (by omega : m < k), Ne.symm h]
      simp [hd, lowerSign, upperSign]
  · exact median_right hr hrm hmn

/-- For an integer binomial mean, the mean is a median. Comparing the masses at
equal distances from the mean and using its zero first centered moment controls
the two tails. This supplies the center CDF estimate in `cor:EW-characteristic`. -/
theorem binomial_integer_mean_median {p : I} (m r : ℕ) (hmn : ((m:ℝ)+r)*p.val = m) :
    (binomial (m+r) p).real (Iio m) ≤ 1/2 ∧ 1/2 ≤ (binomial (m+r) p).real (Iic m) := by
  classical
  let N := m+r
  let μ := binomial N p
  have H : (∫ k, lowerSign m k ∂μ) ≤ 0 ∧ 0 ≤ ∫ k, upperSign m k ∂μ := by
    by_cases h : r ≤ m
    · exact signs_right m r h hmn
    · let q := unitInterval.symm p
      have hq : ((r:ℝ)+m)*q.val = r := by
        change ((r:ℝ)+m)*(1-p.val) = r
        linarith only [hmn]
      have hs := signs_right r m (by omega) hq
      rw [Nat.add_comm r m] at hs
      let ν := binomial N q
      have bound : ∀ᵐ k ∂ν, k ≤ N := ae_le_of_hasLaw_binomial (MeasurePreserving.id _).hasLaw
      have lower : (∫ k, lowerSign m k ∂μ) = -∫ k, upperSign r k ∂ν := by
        rw [show (∫ k, lowerSign m k ∂μ) = ∫ k, lowerSign m (N-k) ∂ν from integral_reflect p N _,
          ← integral_neg]
        apply integral_congr_ae
        filter_upwards [bound] with k hk
        have hiff : N-k < m ↔ ¬k ≤ r := by dsimp [N] at *; omega
        simp only [lowerSign, upperSign, hiff]
        split <;> simp_all
      have upper : (∫ k, upperSign m k ∂μ) = -∫ k, lowerSign r k ∂ν := by
        rw [show (∫ k, upperSign m k ∂μ) = ∫ k, upperSign m (N-k) ∂ν from integral_reflect p N _,
          ← integral_neg]
        apply integral_congr_ae
        filter_upwards [bound] with k hk
        have hiff : N-k ≤ m ↔ ¬k < r := by dsimp [N] at *; omega
        simp only [lowerSign, upperSign, hiff]
        split <;> simp_all
      rw [lower, upper]
      exact ⟨neg_nonpos.mpr hs.2, neg_nonneg.mpr hs.1⟩
  have signInt (s : Set ℕ) (hs : MeasurableSet s) :
      (∫ k, (if k ∈ s then (1:ℝ) else -1) ∂μ) = 2 * μ.real s - 1 := by
    let T := s.indicator (fun _ : ℕ => (1:ℝ))
    have hi : Integrable T μ := (integrable_const _).indicator hs
    have hu : ∫ k, T k ∂μ = μ.real s := integral_indicator_one hs
    have hfun (k : ℕ) : (if k ∈ s then (1:ℝ) else -1) = 2*T k - 1 := by
      by_cases hk : k ∈ s <;> norm_num [T, hk]
    simp_rw [hfun]
    rw [integral_sub (hi.const_mul 2) (integrable_const _), integral_const_mul, hu]
    simp
  have h₁ : (∫ k, lowerSign m k ∂μ) = 2*μ.real (Iio m)-1 := by
    simpa only [lowerSign, Set.mem_Iio] using signInt (Iio m) measurableSet_Iio
  have h₂ : (∫ k, upperSign m k ∂μ) = 2*μ.real (Iic m)-1 := by
    simpa only [upperSign, Set.mem_Iic] using signInt (Iic m) measurableSet_Iic
  change μ.real _ ≤ _ ∧ _ ≤ μ.real _
  constructor <;> linarith only [h₁,h₂,H.1,H.2]

end LatticeGrowth
