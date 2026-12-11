module

public import LatticeGrowth.EW.BinomialCDF
public import LatticeGrowth.EW.BinomialScale
public import LatticeGrowth.EW.BinomialShift
public import LatticeGrowth.EW.Variance
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Sharp Edwards–Wilkinson variance near the characteristic direction -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace LatticeGrowth

private theorem variance_pos_of_nonDirac {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hn : ∀ a : ℝ, μ ≠ Measure.dirac a) : 0 < Var[id; μ] := by
  apply lt_of_le_of_ne (variance_nonneg ..)
  intro h
  have he := ae_eq_integral_of_variance_eq_zero hμ h.symm
  have hm := Measure.map_congr (mβ := (inferInstance : MeasurableSpace ℝ)) he
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at hm
  exact hn _ hm

private theorem scale_characteristic_error {a b C L n d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) (hL : 0 < L)
    (h : |d - Real.sqrt (2*L*(a/(a+b))*(1-a/(a+b))/Real.pi)| ≤
      C*(1+(n-L*(a/(a+b)))^2)/Real.sqrt L) :
    |(a+b)*d - Real.sqrt (2*a*b*L/Real.pi)| ≤
      (C*((a+b)+1/(a+b))) * (1+((L-n)*a-n*b)^2) / Real.sqrt L := by
  have hc := add_pos ha hb
  have hq : 1 - a/(a+b) = b/(a+b) := by field_simp; ring
  have hscale : Real.sqrt (2*a*b*L/Real.pi) =
      (a+b) * Real.sqrt (2*L*(a/(a+b))*(1-a/(a+b))/Real.pi) := by
    rw [hq]
    rw [← Real.sqrt_sq hc.le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    rw [Real.sqrt_sq hc.le]
    field_simp
  have hgap : n-L*(a/(a+b)) = -(((L-n)*a-n*b)/(a+b)) := by field_simp; ring
  rw [hscale, ← mul_sub, abs_mul, abs_of_pos hc]
  apply le_trans (mul_le_mul_of_nonneg_left h hc.le)
  rw [hgap, neg_sq, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  let Δ := (L-n)*a-n*b
  change (a+b)*(C*(1+(Δ/(a+b))^2)) ≤ C*((a+b)+1/(a+b))*(1+Δ^2)
  have heq : (a+b)*(C*(1+(Δ/(a+b))^2)) = C*((a+b)+(1/(a+b))*Δ^2) := by
    field_simp
  rw [heq]
  calc
    _ ≤ C*((a+b) + 1/(a+b) + ((a+b)+1/(a+b))*Δ^2) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      nlinarith [mul_nonneg hc.le (sq_nonneg Δ), one_div_pos.mpr hc]
    _ = _ := by ring

/-- The expected absolute displacement of a binomial variable from any integer
differs from its Gaussian central value by the sharp error in `cor:EW-characteristic`. -/
theorem binomial_deviation_sharp (p : I) (hp : 0 < p.val) (hq : p.val < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L n : ℕ, 1 ≤ L →
      |(∫ k, |(k:ℝ)-(n:ℝ)| ∂binomial L p) - Real.sqrt (2*(L:ℝ)*p.val*(1-p.val)/Real.pi)| ≤
        C*(1+((n:ℝ)-(L:ℝ)*p.val)^2)/Real.sqrt L := by
  obtain ⟨K,hK,hm⟩ := binomial_mode_upper p hp hq
  obtain ⟨B,hB,hcenter⟩ := binomial_center_error p hp hq
  refine ⟨8*K+B, by positivity, ?_⟩
  intro L n hL
  have hall (k : ℕ) := (binomial_mass_le_mode p hq L k).trans (hm L hL)
  have hc := binomial_cdf_error_le_atom_bound p hq L hL hall
  have hs := binomial_deviation_shift p L n hK.le hc hall
  have h := (abs_sub_le (∫ k, |(k:ℝ)-(n:ℝ)| ∂binomial L p)
    (∫ k, |(k:ℝ)-(L:ℝ)*p.val| ∂binomial L p)
    (Real.sqrt (2*(L:ℝ)*p.val*(1-p.val)/Real.pi))).trans (add_le_add hs (hcenter L hL))
  apply h.trans
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  nlinarith [mul_nonneg hB.le (sq_nonneg ((n:ℝ)-(L:ℝ)*p.val))]

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Sharp variance along the characteristic direction (`cor:EW-characteristic`,
`eq:EW-sharp`). The constant works for every endpoint of positive total length
and every version of the conditional update for the same two boundary laws. -/
theorem heightVariance_characteristic
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (hAR : AffineRegression μ ν)
    (hnμ : ∀ a : ℝ, μ ≠ Measure.dirac a) (hnν : ∀ b : ℝ, ν ≠ Measure.dirac b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ConditionalUpdate μ ν) (m n : ℕ), 1 ≤ m+n →
      |D.heightVariance m n - Real.sqrt (2*Var[id; μ]*Var[id; ν]*(m+n:ℝ)/Real.pi)| ≤
        C*(1+((m:ℝ)*Var[id; μ]-(n:ℝ)*Var[id; ν])^2)/Real.sqrt (m+n:ℝ) := by
  let a := Var[id; μ]
  let b := Var[id; ν]
  have ha : 0 < a := variance_pos_of_nonDirac hμ hnμ
  have hb : 0 < b := variance_pos_of_nonDirac hν hnν
  have hc := add_pos ha hb
  obtain ⟨C,hC,h⟩ := binomial_deviation_sharp (ewProbability μ ν) (div_pos ha hc)
    ((div_lt_one hc).mpr (lt_add_of_pos_right _ hb))
  refine ⟨C*((a+b)+1/(a+b)), by positivity, ?_⟩
  intro D m n hmn
  have hL : 0 < (m:ℝ)+n := by exact_mod_cast (show 0 < m+n by omega)
  have he := h (m+n) n hmn
  rw [Nat.cast_add] at he
  have hs := scale_characteristic_error ha hb hC hL he
  rw [D.heightVariance_eq_binomial hμ hν hAR, variance_gapLaw μ ν hμ hν]
  simpa only [add_sub_cancel_right] using hs

end ConditionalUpdate
end LatticeGrowth
