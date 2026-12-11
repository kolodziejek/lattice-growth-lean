module

public import LatticeGrowth.EW.BinomialLocal
public import LatticeGrowth.EW.BinomialCenter

/-! # The binomial absolute deviation and the size of its mode -/

public section

open MeasureTheory ProbabilityTheory Real
open scoped unitInterval

namespace LatticeGrowth

private theorem sqrt_normalizer (p x : ℝ) (hx : 0 ≤ x) :
    sqrt (2*π*x*p*(1-p)) = sqrt x * sqrt (2*π*p*(1-p)) := by
  rw [← sqrt_mul hx]
  congr 1
  ring

/-- De Moivre's identity and the quantitative central mass estimate imply `eq:gLp`
with an absolute remainder of order `1/√L` for every positive number of trials. -/
theorem binomial_center_error (p : I) (hp : 0 < p.val) (hq : p.val < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
      |(∫ k, |(k:ℝ)-(L:ℝ)*p.val| ∂binomial L p) - sqrt (2*(L:ℝ)*p.val*(1-p.val)/π)|
        ≤ C/sqrt L := by
  obtain ⟨C,hC,h⟩ := binomial_mass_at_mean p hp hq
  let a := sqrt (2*p.val*(1-p.val)/π)
  let b := sqrt (2*π*p.val*(1-p.val))
  have hq' := sub_pos.mpr hq
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a*b = 2*p.val*(1-p.val) := by
    dsimp [a,b]
    rw [← sqrt_mul (by positivity)]
    rw [show 2*p.val*(1-p.val)/π*(2*π*p.val*(1-p.val)) = (2*p.val*(1-p.val))^2 by field]
    exact sqrt_sq (by positivity)
  refine ⟨a*C, mul_pos ha hC, ?_⟩
  rintro (_|n) hL
  · omega
  let L : ℝ := n+1
  have hL' : 0 < L := by dsimp [L]; positivity
  let mass := (binomial n p).real {⌊L*p.val⌋₊}
  have hm := h (n+1) hL
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hm
  rw [sqrt_normalizer p.val L hL'.le] at hm
  change |sqrt L*b*mass-1| ≤ C/L at hm
  rw [Nat.cast_succ, binomial_abs_deviation_at_mean]
  change |2*L*p.val*(1-p.val)*mass - sqrt (2*L*p.val*(1-p.val)/π)| ≤ _
  rw [show sqrt (2*L*p.val*(1-p.val)/π) = a*sqrt L by
    rw [mul_comm a (sqrt L)]
    dsimp [a]; rw [← sqrt_mul hL'.le]; congr 1; ring]
  have hscale : 2*L*p.val*(1-p.val)*mass - a*sqrt L = (a*sqrt L)*(sqrt L*b*mass-1) := by
    calc
      _ = (a*b)*L*mass-a*sqrt L := by rw [hab]; ring
      _ = _ := by linear_combination -(a*b*mass)*(sq_sqrt hL'.le)
  rw [hscale]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a*sqrt L)]
  calc
    _ ≤ (a*sqrt L)*(C/L) := by gcongr
    _ = a*C/sqrt L := by
      have hs := sqrt_pos.mpr hL'
      field_simp
      nlinarith only [sq_sqrt hL'.le]

/-- The probability of the binomial mode is at most `C/√L`, uniformly in `L≥1`. -/
theorem binomial_mode_upper (p : I) (hp : 0 < p.val) (hq : p.val < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
      (binomial L p).real {⌊((L:ℝ)+1)*p.val⌋₊} ≤ C/sqrt L := by
  obtain ⟨C,hC,h⟩ := binomial_mass_at_mean p hp hq
  let b := sqrt (2*π*p.val*(1-p.val))
  have hq' := sub_pos.mpr hq
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨(1+C)/b, by positivity, ?_⟩
  intro L hL
  let w := (binomial L p).real {⌊((L:ℝ)+1)*p.val⌋₊}
  have hw : 0 ≤ w := measureReal_nonneg
  have hL' : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have he := h (L+1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, sqrt_normalizer p.val _ (by positivity : 0 ≤ (L:ℝ)+1)] at he
  change |sqrt ((L:ℝ)+1)*b*w-1| ≤ C/((L:ℝ)+1) at he
  have hu := (abs_le.mp he).2
  have hC' : C/((L:ℝ)+1) ≤ C := (div_le_self hC.le (by linarith))
  have hs : sqrt (L:ℝ) ≤ sqrt ((L:ℝ)+1) := sqrt_le_sqrt (by linarith)
  apply (le_div_iff₀ (sqrt_pos.mpr hL')).mpr
  apply (le_div_iff₀ hb).mpr
  change w * sqrt (L:ℝ) * b ≤ 1+C
  calc w * sqrt (L:ℝ) * b ≤ w * sqrt ((L:ℝ)+1) * b := by gcongr
       _ ≤ 1+C := by linarith

end LatticeGrowth
