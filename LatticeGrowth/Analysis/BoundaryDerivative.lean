module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith

/-! # Differentiating a boundary tilt

A square-integrable observable can be correlated with the boundary increment.
Exponential integrability of the boundary increment near zero gives an integrable
majorant for the derivative by Cauchy–Schwarz.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal

namespace LatticeGrowth

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X B : Ω → ℝ}

/-- Differentiation of the mixed exponential moment in `prop:boundary-response`. -/
theorem hasDerivAt_integral_mul_exp (hX : MemLp X 2 P)
    (hB : 0 ∈ interior (integrableExpSet B P)) :
    HasDerivAt (fun s => ∫ ω, X ω * exp (s * B ω) ∂P) (∫ ω, X ω * B ω ∂P) 0 := by
  have hm := aemeasurable_of_mem_interior_integrableExpSet hB
  have hXm := hX.aestronglyMeasurable.aemeasurable
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hB)
  let d := r/8
  have hd : 0 < d := by dsimp [d]; positivity
  let G := fun ω => |B ω| * exp (d * |B ω|)
  have hG : MemLp G 2 P := by
    refine (memLp_two_iff_integrable_sq (f := G) (by dsimp [G]; fun_prop)).mpr ?_
    have hpos : (0:ℝ) + r/2 ∈ integrableExpSet B P := by
      apply hball
      simp only [Metric.mem_ball, Real.dist_eq, zero_add, sub_zero, abs_of_nonneg (by positivity : 0 ≤ r/2)]
      linarith
    have hneg : (0:ℝ) - r/2 ∈ integrableExpSet B P := by
      apply hball
      simp only [Metric.mem_ball, Real.dist_eq, zero_sub, sub_zero, abs_neg, abs_of_nonneg (by positivity : 0 ≤ r/2)]
      linarith
    have h := integrable_pow_abs_mul_exp_add_of_integrable_exp_mul (v := 0) (t := r/2)
      (x := 2*d) (integrable_of_mem_integrableExpSet hpos) (integrable_of_mem_integrableExpSet hneg)
      (by positivity) (by rw [abs_of_pos (by positivity : 0 < r/2)]; dsimp [d]; linarith) 2
    simpa only [G, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, ← mul_assoc, zero_mul,
      zero_add] using h
  have bound : Integrable (fun ω => |X ω| * G ω) P := by
    simpa only [Real.norm_eq_abs, Pi.mul_def] using hX.norm.integrable_mul hG
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := fun s ω => X ω * exp (s * B ω))
    (F' := fun s ω => X ω * B ω * exp (s * B ω))
    (bound := fun ω => |X ω| * G ω) (Metric.ball_mem_nhds (0:ℝ) hd)
    (.of_forall fun _ => by fun_prop)
    (by simpa using hX.integrable (by simp : (1:ℝ≥0∞) ≤ 2))
    (by fun_prop) (ae_of_all _ fun ω s hs => by
      have hs' : |s| < d := by simpa [Real.dist_eq] using hs
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), G, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      calc
        s * B ω ≤ |s * B ω| := le_abs_self _
        _ = |s| * |B ω| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hs'.le (abs_nonneg _))
    bound (ae_of_all _ fun ω s _ => by
      have he := ((hasDerivAt_id s).mul_const (B ω)).exp.const_mul (X ω)
      simpa [mul_assoc, mul_comm, mul_left_comm] using he)
  simpa only [zero_mul, Real.exp_zero, mul_one] using h.2

/-- The derivative of the normalized, tilted expectation at zero is covariance
with the boundary increment (`prop:boundary-response`). -/
theorem hasDerivAt_normalized_boundary_expectation (hX : MemLp X 2 P)
    (hB : 0 ∈ interior (integrableExpSet B P)) :
    HasDerivAt (fun s => (∫ ω, X ω * exp (s * B ω) ∂P) / mgf B P s) cov[X, B; P] 0 := by
  have h := (hasDerivAt_integral_mul_exp hX hB).div (hasDerivAt_mgf hB)
    (by simp : mgf B P 0 ≠ 0)
  rw [covariance_eq_sub hX (memLp_of_mem_interior_integrableExpSet hB 2)]
  simpa [Pi.div_def, Pi.mul_def] using h

end LatticeGrowth
