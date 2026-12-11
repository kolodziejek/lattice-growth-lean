module

public import LatticeGrowth.Analysis.WeightedCovariance
public import LatticeGrowth.Stationary.ExitResampling
public import LatticeGrowth.Stationary.MeanExit

/-! # Covariance with an axis and the expected boundary exit

Summing the replacement bounds over the independent coordinates of an axis
produces the covariance estimates of `prop:varbound`. The tail probabilities
are decreasing in the coordinate index for each fixed environment.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ConditionalUpdate μ ν}
local notation "P" => inputMeasure μ ν

private theorem axis_exit_error (hD : D.MonotoneOnGaps) {m n : ℕ}
    (hH : MemLp (fun ω => D.inputHeight ω m n) 2 P)
    {η : Measure ℝ} [IsProbabilityMeasure η] (hη : MemLp id 4 η)
    (site : ℕ → InputSite) (hinj : Function.Injective site)
    (hlaw : ∀ k, HasLaw (fun ω : InputSite → ℝ => ω (site k)) η P)
    (τ : UpRightPath m n → ℕ) {length : ℕ} (hτ : ∀ π, τ π ≤ length)
    (hs : ∀ k : Fin length,
      let q := fun ω => (quenchedPathMeasure (D.transitionField (D.diniRoute hD) ω) m n).real {π | k.val < τ π}
      (∫ ω, q ω * exitWeightMinus η (ω (site k)) ∂P) ≤
          cov[fun ω => D.inputHeight ω m n, fun ω => ω (site k); P] ∧
        cov[fun ω => D.inputHeight ω m n, fun ω => ω (site k); P] ≤
          ∫ ω, q ω * exitWeightPlus η (ω (site k)) ∂P) :
    |cov[fun ω => D.inputHeight ω m n, fun ω => ∑ i ∈ Finset.range length, ω (site i); P] -
      Var[id;η] * D.annealedExit hD τ| ≤ 8 * Real.sqrt (∫ z, z^4 ∂η) * Real.sqrt length := by
  let X := fun k : ℕ => fun ω : InputSite → ℝ => ω (site k)
  let q := fun (k : ℕ) (ω : InputSite → ℝ) =>
    (quenchedPathMeasure (D.transitionField (D.diniRoute hD) ω) m n).real {π | k < τ π}
  let C := fun k : ℕ => cov[fun ω => D.inputHeight ω m n, X k;P]
  have hi : iIndepFun (fun k : Fin length => X k.val) P :=
    (iIndepFun_inputCoordinate μ ν).precomp (hinj.comp Fin.val_injective)
  have hq (k : Fin length) : Measurable (q k) :=
    (measurable_real_quenchedPathMeasure {π : UpRightPath m n | k.val < τ π}).comp
      (D.measurable_transitionField (measurable_diniRoute hD))
  have h01 (ω : InputSite → ℝ) (k : Fin length) : q k ω ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hdec (ω : InputSite → ℝ) : Antitone (fun k : Fin length => q k ω) := by
    intro i j hij
    exact measureReal_mono (μ := quenchedPathMeasure (D.transitionField (D.diniRoute hD) ω) m n)
      (fun π hj => lt_of_le_of_lt (show i.val ≤ j.val from hij) hj)
  have h := abs_sum_sub_exit_tail_le (fun k : Fin length => X k.val) (fun k => q k.val)
    (fun k => C k.val) hi (fun k => hlaw k) hη hq h01 hdec hs
  have h₂ : MemLp id 2 η := hη.mono_exponent (by norm_num)
  rw [covariance_fun_sum_right' (X := X) (fun k _ => (hlaw k).memLp h₂) hH,
    D.annealedExit_eq_sum hD τ hτ]
  have hsum (ω : InputSite → ℝ) : (∑ k : Fin length, q k.val ω) = ∑ k ∈ Finset.range length, q k ω :=
    Fin.sum_univ_eq_sum_range (fun k => q k ω) length
  simpa only [hsum, Fin.sum_univ_eq_sum_range] using h

/-- The expected horizontal and vertical exit lengths approximate the two
axis covariances, with errors bounded by the corresponding fourth moments.
This is the covariance estimate in the proof of `prop:varbound`. -/
theorem covariance_exit_lengths (hC : D.ConvexOnGaps) (hμ : MemLp id 4 μ) (hν : MemLp id 4 ν)
    (m n : ℕ) :
    |cov[fun ω => D.inputHeight ω m n, fun ω => D.inputHeight ω m 0; P] -
      Var[id;μ] * D.meanExitX hC.monotoneOnGaps m n| ≤ 8 * Real.sqrt (∫ z, z^4 ∂μ) * Real.sqrt m ∧
    |cov[fun ω => D.inputHeight ω m n, fun ω => D.inputHeight ω 0 n; P] -
      Var[id;ν] * D.meanExitY hC.monotoneOnGaps m n| ≤ 8 * Real.sqrt (∫ z, z^4 ∂ν) * Real.sqrt n := by
  have hμ₂ : MemLp id 2 μ := hμ.mono_exponent (by norm_num)
  have hν₂ : MemLp id 2 ν := hν.mono_exponent (by norm_num)
  have hH := (D.height_covariance hμ₂ hν₂ m n).1
  constructor
  · simpa only [D.inputHeight_bottom] using
      axis_exit_error hC.monotoneOnGaps hH hμ InputSite.bottom (fun _ _ h => InputSite.bottom.inj h)
        (fun k => inputCoordinate_hasLaw μ ν (.bottom k)) (fun π => π.exit.1) (fun π => π.exit_le.1)
        (fun k => covariance_bottom_exit_sandwich hC hμ₂ hν₂ m n k)
  · simpa only [D.inputHeight_left] using
      axis_exit_error hC.monotoneOnGaps hH hν InputSite.left (fun _ _ h => InputSite.left.inj h)
        (fun k => inputCoordinate_hasLaw μ ν (.left k)) (fun π => π.exit.2) (fun π => π.exit_le.2)
        (fun k => covariance_left_exit_sandwich hC hμ₂ hν₂ m n k)

end LatticeGrowth.ConditionalUpdate
