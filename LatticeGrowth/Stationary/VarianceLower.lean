module

public import LatticeGrowth.Analysis.CoordinateCovariance
public import LatticeGrowth.Model.HeightMonotonicity
public import LatticeGrowth.Stationary.Moments

/-! # The variance imbalance lower bound under monotonicity -/

public section

open MeasureTheory ProbabilityTheory

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} {D : ConditionalUpdate μ ν}

private theorem resampled_height_sign (hD : D.MonotoneOnGaps) (s : InputSite)
    (hs : ∀ i j, InputSite.bulk i j ≠ s) (ω : InputSite → ℝ)
    (hω : ∀ t, ω t ∈ inputDomain μ ν t) (z : ℝ) (hz : z ∈ inputDomain μ ν s) (m n : ℕ) :
    0 ≤ (D.inputHeight ω m n - D.inputHeight (Function.update ω s z) m n) * (ω s - z) := by
  let η := Function.update ω s z
  have hη (t : InputSite) : η t ∈ inputDomain μ ν t := by
    by_cases h : t = s
    · subst t; simpa [η] using hz
    · simpa [η, Function.update_of_ne h] using hω t
  have hu (i j : ℕ) : η (.bulk i j) = ω (.bulk i j) := Function.update_of_ne (hs i j) ..
  rcases le_total z (ω s) with h | h
  · have hle (t : InputSite) : η t ≤ ω t := by
      by_cases he : t = s
      · subst t; simpa [η] using h
      · simp [η, Function.update_of_ne he]
    exact mul_nonneg (sub_nonneg.mpr (inputHeight_mono_boundaries hD hη hω
      (fun i => hle (.bottom i)) (fun j => hle (.left j)) hu m n)) (sub_nonneg.mpr h)
  · have hle (t : InputSite) : ω t ≤ η t := by
      by_cases he : t = s
      · subst t; simpa [η] using h
      · simp [η, Function.update_of_ne he]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (inputHeight_mono_boundaries hD hω hη
      (fun i => hle (.bottom i)) (fun j => hle (.left j)) (fun i j => (hu i j).symm) m n))
      (sub_nonpos.mpr h)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
local notation "P" => inputMeasure μ ν

/-- Both boundary covariances in `eq:Covge0` are nonnegative if the chosen update
satisfies M and the two boundary laws have finite second moments. -/
theorem boundary_covariance_nonneg (hD : D.MonotoneOnGaps) (hμ : MemLp id 2 μ)
    (hν : MemLp id 2 ν) (m n : ℕ) :
    0 ≤ cov[fun ω => D.inputHeight ω m n, fun ω => D.inputHeight ω m 0; P] ∧
    0 ≤ cov[fun ω => D.inputHeight ω m n, fun ω => D.inputHeight ω 0 n; P] := by
  let H := fun ω => D.inputHeight ω m n
  have hH : MemLp H 2 P := (D.height_covariance hμ hν m n).1
  have coord (s : InputSite) (hs : ∀ i j, InputSite.bulk i j ≠ s)
      (hm : MemLp id 2 (inputMarginal μ ν s)) : 0 ≤ cov[H, fun ω => ω s; P] := by
    apply covariance_inputCoordinate_nonneg μ ν s (D.measurable_inputHeight m n) hH hm
    filter_upwards [ae_input_mem_domains μ ν] with ω hω
    filter_upwards [ae_mem_inputDomain μ ν s] with z hz
    exact resampled_height_sign hD s hs ω hω z hz m n
  have sum_nonneg (s : ℕ → InputSite) (length : ℕ)
      (hs : ∀ k i j, InputSite.bulk i j ≠ s k) (hm : ∀ k, MemLp id 2 (inputMarginal μ ν (s k))) :
      0 ≤ cov[H, fun ω => ∑ k ∈ Finset.range length, ω (s k); P] := by
    rw [covariance_fun_sum_right' (X := fun k (ω : InputSite → ℝ) => ω (s k))
      (fun k _ => (inputCoordinate_hasLaw μ ν (s k)).memLp (hm k)) hH]
    exact Finset.sum_nonneg fun k _ => coord _ (hs k) (hm k)
  constructor
  · simpa only [D.inputHeight_bottom] using
      sum_nonneg InputSite.bottom m (fun _ _ _ => by simp) (fun _ => hμ)
  · simpa only [D.inputHeight_left] using
      sum_nonneg InputSite.left n (fun _ _ _ => by simp) (fun _ => hν)

/-- The absolute variance imbalance bounds the endpoint variance from below at
every lattice site under M (`cor:variance-lower-bound`). -/
theorem variance_ge_abs_imbalance (hD : D.MonotoneOnGaps) (hμ : MemLp id 2 μ)
    (hν : MemLp id 2 ν) (m n : ℕ) :
    |(m:ℝ)*Var[id; μ] - (n:ℝ)*Var[id; ν]| ≤ Var[fun ω => D.inputHeight ω m n; P] := by
  obtain ⟨_, hsum, hdiff⟩ := D.height_covariance hμ hν m n
  obtain ⟨hx,hy⟩ := boundary_covariance_nonneg hD hμ hν m n
  rw [hsum, hdiff, abs_le]
  exact ⟨by linarith, by linarith⟩

end LatticeGrowth.ConditionalUpdate
