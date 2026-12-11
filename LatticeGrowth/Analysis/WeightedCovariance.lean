module

public import LatticeGrowth.Analysis.ExitWeights
public import LatticeGrowth.Analysis.WeightedWalk

/-! # Extracting a boundary covariance from its two weighted bounds -/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Measure ℝ} [IsProbabilityMeasure η]

/-- Subtracting the common mean from the weights costs at most the maximal
partial-sum error, even when the tail probabilities depend on all increments. -/
private theorem centered_weight_error {N : ℕ} (X q : Fin N → Ω → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) η P) (hq : ∀ i, Measurable (q i))
    (h01 : ∀ ω i, q i ω ∈ Icc (0 : ℝ) 1) (hdec : ∀ ω, Antitone (fun i => q i ω))
    {W : ℝ → ℝ} (hm : Measurable W) (hW : MemLp W 2 η) {c V : ℝ}
    (hc : ∫ z, W z ∂η = c) (hV : Var[W;η] ≤ V) :
    |(∑ i, ∫ ω, q i ω * W (X i ω) ∂P) - c * (∫ ω, ∑ i, q i ω ∂P)| ≤
      2 * Real.sqrt (N * V) := by
  let Y := fun i ω => W (X i ω) - c
  have hY (i) : MemLp (Y i) 2 P := ((hLaw i).memLp_comp hW).sub (memLp_const c)
  have he (i) : ∫ ω, Y i ω ∂P = 0 := by
    change ∫ ω, (W ∘ X i) ω - c ∂P = 0
    rw [integral_sub ((hLaw i).integrable_comp (hW.integrable (by norm_num))) (integrable_const _),
      (hLaw i).integral_comp hm.aestronglyMeasurable, hc, integral_const, probReal_univ, one_smul,
      sub_self]
  have hv (i) : ∫ ω, (Y i ω)^2 ∂P ≤ V := by
    have tr := (hLaw i).integral_comp (((hm.sub_const c).pow_const 2).aestronglyMeasurable)
    rw [variance_eq_integral hm.aemeasurable, hc] at hV
    exact tr.trans_le hV
  have bound := integral_abs_weighted_sum_le Y q V
    (hi.comp (fun _ z => W z - c) (fun _ => hm.sub_const c)) hY he hv (fun i => (hq i).aemeasurable)
    (ae_of_all _ fun ω => ⟨h01 ω, hdec ω⟩)
  have hqnorm (i) : ∀ᵐ ω ∂P, ‖q i ω‖ ≤ 1 :=
    ae_of_all _ fun ω => by simpa [Real.norm_eq_abs, abs_of_nonneg (h01 ω i).1] using (h01 ω i).2
  have iq (i) : Integrable (q i) P := Integrable.of_bound (hq i).aestronglyMeasurable 1 (hqnorm i)
  have iw (i) : Integrable (fun ω => q i ω * W (X i ω)) P :=
    ((hLaw i).integrable_comp (hW.integrable (by norm_num))).bdd_mul (hq i).aestronglyMeasurable (hqnorm i)
  have iy (i) : Integrable (fun ω => q i ω * Y i ω) P :=
    ((hY i).integrable (by norm_num)).bdd_mul (hq i).aestronglyMeasurable (hqnorm i)
  have hsplit (i) : (∫ ω, q i ω * Y i ω ∂P) =
      (∫ ω, q i ω * W (X i ω) ∂P) - c * ∫ ω, q i ω ∂P := by
    simp only [Y, mul_sub]
    rw [integral_sub (iw i) ((iq i).mul_const c), integral_mul_const, mul_comm c]
  have hsum : (∫ ω, ∑ i, q i ω * Y i ω ∂P) =
      (∑ i, ∫ ω, q i ω * W (X i ω) ∂P) - c * ∫ ω, ∑ i, q i ω ∂P := by
    rw [integral_finsetSum _ (fun i _ => iy i), integral_finsetSum _ (fun i _ => iq i)]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [← hsum]
  exact abs_integral_le_integral_abs.trans bound

/-- Summing the single-coordinate covariance sandwich yields the exit-tail
estimate in `prop:varbound`. Both sides have the same quantitative error
determined solely by the boundary fourth moment. -/
theorem abs_sum_sub_exit_tail_le {N : ℕ} (X q : Fin N → Ω → ℝ) (C : Fin N → ℝ)
    (hi : iIndepFun X P) (hLaw : ∀ i, HasLaw (X i) η P) (hη : MemLp id 4 η)
    (hq : ∀ i, Measurable (q i)) (h01 : ∀ ω i, q i ω ∈ Icc (0 : ℝ) 1)
    (hdec : ∀ ω, Antitone (fun i => q i ω))
    (hcov : ∀ i, (∫ ω, q i ω * exitWeightMinus η (X i ω) ∂P) ≤ C i ∧
                  C i ≤ ∫ ω, q i ω * exitWeightPlus η (X i ω) ∂P) :
    |(∑ i, C i) - Var[id;η] * (∫ ω, ∑ i, q i ω ∂P)| ≤
      8 * Real.sqrt (∫ z, z^4 ∂η) * Real.sqrt N := by
  have h₂ : MemLp id 2 η := hη.mono_exponent (by norm_num)
  have hlo := centered_weight_error X q hi hLaw hq h01 hdec (measurable_exitWeightMinus η)
    (memLp_exitWeightMinus hη) (integral_exitWeightMinus h₂) (variance_exitWeightMinus_le hη)
  have hhi := centered_weight_error X q hi hLaw hq h01 hdec (measurable_exitWeightPlus η)
    (memLp_exitWeightPlus hη) (integral_exitWeightPlus h₂) (variance_exitWeightPlus_le hη)
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hcov i).1)
  have h₂' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hcov i).2)
  have hc : 2 * Real.sqrt ((N:ℝ) * (16 * ∫ z, z^4 ∂η)) =
      8 * Real.sqrt (∫ z, z^4 ∂η) * Real.sqrt N := by
    rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16)]
    rw [show Real.sqrt 16 = 4 by rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  rw [← hc, abs_le]
  exact ⟨(abs_le.mp hlo).1.trans (sub_le_sub_right h₁ _),
    (sub_le_sub_right h₂' _).trans (abs_le.mp hhi).2⟩

end LatticeGrowth
