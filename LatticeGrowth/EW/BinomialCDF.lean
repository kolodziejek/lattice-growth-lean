module

public import LatticeGrowth.EW.BinomialMedian
import Mathlib.Tactic.Linarith

/-! # The binomial CDF near the mean

Stochastic ordering in the success probability brackets the central CDF by
integer-mean medians at adjacent parameters. The resulting error is bounded
by the size of one binomial atom, as needed in `eq:EW-sharp`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace LatticeGrowth

private theorem integral_antitone_binomial {p q : I} (hpq : p ≤ q) (L : ℕ)
    (f : ℕ → ℝ) (hf : Antitone f) :
    (∫ k, f k ∂binomial L q) ≤ ∫ k, f k ∂binomial L p := by
  induction L generalizing f with
  | zero => simp [binomial_zero]
  | succ L ih =>
    rw [integral_binomial_succ, integral_binomial_succ]
    have h₀ := ih f hf
    have h₁ := ih (fun k => f (k+1)) (fun _ _ h => hf (Nat.succ_le_succ h))
    have step := integral_mono (μ := binomial L p) (integrable_binomial (fun k => f (k+1)))
      (integrable_binomial f) (fun k => hf k.le_succ)
    calc
      _ ≤ (1-q.val) * (∫ k, f k ∂binomial L p) + q.val * ∫ k, f (k+1) ∂binomial L p :=
        add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr q.property.2))
          (mul_le_mul_of_nonneg_left h₁ q.property.1)
      _ ≤ _ := by
        have h := mul_nonneg (sub_nonneg.mpr (show p.val ≤ q.val from hpq)) (sub_nonneg.mpr step)
        linarith

/-- The probability of any lower subset of counts decreases with the binomial
success parameter. -/
theorem binomial_lowerSet_antitone (L : ℕ) {s : Set ℕ} (hs : IsLowerSet s) {p q : I}
    (hpq : p ≤ q) : (binomial L q).real s ≤ (binomial L p).real s := by
  have hf : Antitone (s.indicator (1 : ℕ → ℝ)) := by
    intro a b hab
    by_cases h : b ∈ s
    · simp [Set.indicator, h, hs hab h]
    · by_cases ha : a ∈ s <;> simp [Set.indicator, h, ha]
  simpa only [integral_indicator_one (show MeasurableSet s from s.to_countable.measurableSet)] using
    integral_antitone_binomial hpq L _ hf

/-- The CDF at the integer part of the mean is within one atom-size bound of
one half. The integer-mean median applied at the two adjacent parameters gives
the bracket used in `eq:EW-sharp`. -/
theorem binomial_cdf_error_le_atom_bound
    (p : I) (hq : p.val < 1) (L : ℕ) (hL : 1 ≤ L) {A : ℝ}
    (hA : ∀ k : ℕ, (binomial L p).real {k} ≤ A) :
    |(binomial L p).real (Iic ⌊(L:ℝ)*p.val⌋₊) - 1/2| ≤ A := by
  let d := ⌊(L:ℝ)*p.val⌋₊
  let B := binomial L p
  have hL' : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hc : 0 ≤ (L:ℝ)*p.val := mul_nonneg hL'.le p.property.1
  have hd : d < L := (Nat.floor_lt hc).mpr (by simpa using mul_lt_mul_of_pos_left hq hL')
  let prob (i : ℕ) (hi : i ≤ L) : I :=
    ⟨i / (L:ℝ), div_nonneg (Nat.cast_nonneg _) hL'.le, (div_le_one hL').mpr (by exact_mod_cast hi)⟩
  have med (i : ℕ) (hi : i ≤ L) :
      (binomial L (prob i hi)).real (Iio i) ≤ 1/2 ∧
      1/2 ≤ (binomial L (prob i hi)).real (Iic i) := by
    have heq : i + (L-i) = L := Nat.add_sub_of_le hi
    have h := binomial_integer_mean_median (p := prob i hi) i (L-i) (by
      change ((i:ℝ)+((L-i : ℕ):ℝ))*((i:ℝ)/L) = _
      rw [← Nat.cast_add, heq]
      field_simp)
    simpa only [heq] using h
  have hp₀ : prob d hd.le ≤ p := by
    change (d:ℝ)/L ≤ p.val
    exact (div_le_iff₀ hL').mpr (by rw [mul_comm]; exact Nat.floor_le hc)
  have hp₁ : p ≤ prob (d+1) (by omega) := by
    change p.val ≤ ((d+1 : ℕ):ℝ)/L
    apply (le_div_iff₀ hL').mpr
    rw [mul_comm, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have left := (binomial_lowerSet_antitone L (isLowerSet_Iio d) hp₀).trans (med d hd.le).1
  have right := (med (d+1) (by omega)).2.trans
    (binomial_lowerSet_antitone L (isLowerSet_Iic (d+1)) hp₁)
  have mass (i : ℕ) : B.real (Iic i) = B.real (Iio i) + B.real {i} := by
    have hu : Iic i = Iio i ∪ {i} := by ext x; simp [le_iff_lt_or_eq]
    rw [hu, measureReal_union (by simp) (measurableSet_singleton i)]
  have he : Iio (d+1) = Iic d := by ext x; simp
  change |B.real (Iic d) - 1/2| ≤ A
  change B.real (Iio d) ≤ 1/2 at left
  change 1/2 ≤ B.real (Iic (d+1)) at right
  rw [mass, he] at right
  exact abs_le.mpr ⟨by linarith [hA (d+1)], by linarith [hA d, mass d]⟩

end LatticeGrowth
