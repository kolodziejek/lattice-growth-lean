module

public import Mathlib.Probability.Moments.Tilted

/-! # Fourth moments on compact tilt intervals

The fourth raw moment under a tilt is the fourth derivative of the original
moment-generating function divided by that function. A compact subset of the
opposite-tilt domain therefore gives one fourth-moment bound for both boundary
laws in `prop:varbound`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth

/-- Fourth raw moment of the tilted boundary increment at an interior tilt. -/
theorem tilted_fourthMoment_eq (η : Measure ℝ) {s : ℝ} (hs : s ∈ interior (integrableExpSet id η)) :
    (∫ x, x^4 ∂η.tilted (fun x => s*x)) = iteratedDeriv 4 (mgf id η) s / mgf id η s := by
  have h := integral_tilted_mul_eq_mgf (μ := η) (X := id) (t := s) (fun x : ℝ => x^4)
  simp only [id_eq] at h
  rw [h, iteratedDeriv_mgf hs 4, ← integral_div]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul, id_eq]
  ring

/-- The exponentially tilted fourth raw moment varies continuously throughout
the interior of the exponential-moment domain. -/
theorem continuousOn_tilted_fourthMoment (η : Measure ℝ) [IsProbabilityMeasure η] :
    ContinuousOn (fun s : ℝ => ∫ x, x^4 ∂η.tilted (fun x => s*x))
      (interior (integrableExpSet id η)) := by
  apply ContinuousOn.congr _ (fun s hs => tilted_fourthMoment_eq η hs)
  apply ContinuousOn.div (fun s hs => (hasDerivAt_iteratedDeriv_mgf hs 4).continuousAt.continuousWithinAt)
    continuousOn_mgf
  exact fun s hs => (mgf_pos (interior_subset (s := integrableExpSet id η) hs)).ne'

/-- One compact set, including the empty one, admits a common nonnegative
fourth-moment bound for all its tilted laws. -/
theorem exists_uniform_fourthMoment_tilted (η : Measure ℝ) [IsProbabilityMeasure η]
    {K : Set ℝ} (hK : IsCompact K) (hdom : K ⊆ interior (integrableExpSet id η)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K, (∫ x, x^4 ∂η.tilted (fun x => s*x)) ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image ((continuousOn_tilted_fourthMoment η).mono hdom)
  exact ⟨max 0 C, le_max_left .., fun s hs => (hC (mem_image_of_mem _ hs)).trans (le_max_right ..)⟩

/-- Uniform fourth moments for both opposite boundary tilts on any compact
subset of the manuscript's domain `𝒥`. -/
theorem exists_uniform_fourthMoment_opposite_tilts (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K : Set ℝ} (hK : IsCompact K)
    (hdom : K ⊆ interior (integrableExpSet id μ ∩ (fun t : ℝ => -t) ⁻¹' integrableExpSet id ν)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K,
      (∫ x, x^4 ∂μ.tilted (fun x => s*x)) ≤ C ∧ (∫ y, y^4 ∂ν.tilted (fun y => -s*y)) ≤ C := by
  rw [interior_inter] at hdom
  obtain ⟨A, hA, hb⟩ := exists_uniform_fourthMoment_tilted μ hK (fun s hs => (hdom hs).1)
  have hν : (fun t : ℝ => -t) '' K ⊆ interior (integrableExpSet id ν) := by
    rintro _ ⟨s, hs, rfl⟩
    exact (Homeomorph.neg ℝ).isOpenMap.interior_preimage_subset_preimage_interior (hdom hs).2
  obtain ⟨B, _, hl⟩ := exists_uniform_fourthMoment_tilted ν (hK.image continuous_neg) hν
  refine ⟨max A B, hA.trans (le_max_left ..), fun s hs => ?_⟩
  exact ⟨(hb s hs).trans (le_max_left ..),
    (hl (-s) (mem_image_of_mem _ hs)).trans (le_max_right ..)⟩

end LatticeGrowth
