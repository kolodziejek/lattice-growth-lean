module

public import LatticeGrowth.Stationary.VarianceExit
public import LatticeGrowth.Stationary.TiltedVarianceLower
public import LatticeGrowth.Analysis.TiltedFourthMoment

/-! # Variance and exit lengths at opposite boundary tilts

The coupled height and path law use the original update and the common
uniform environment. Opposite tilting preserves the entire Dini routing
function, including its values at exceptional gaps and finite endpoints. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ConditionalUpdate μ ν}

private theorem tilt_support_eq {η : Measure ℝ} {a : ℝ}
    (h : Integrable (fun x => Real.exp (a*x)) η) :
    (η.tilted (fun x => a*x)).support = η.support :=
  Set.Subset.antisymm (tilted_absolutelyContinuous _ _).support_mono
    (absolutelyContinuous_tilted h).support_mono

/-- Average of a quenched exit observable over the common uniforms used for the tilts. -/
@[expose] noncomputable def coupledAnnealedExit (D : ConditionalUpdate μ ν) (hD : D.MonotoneOnGaps)
    (a b : ℝ) {m n : ℕ} (τ : UpRightPath m n → ℕ) : ℝ :=
  ∫ ω, ∫ π, (τ π : ℝ) ∂D.diniPathMeasure hD a b ω m n ∂uniformInputMeasure

/-- Variance of the actual height in the common-uniform coupling. -/
noncomputable abbrev coupledHeightVariance (D : ConditionalUpdate μ ν) (a b : ℝ) (m n : ℕ) : ℝ :=
  Var[fun ω => D.inputHeight (boundaryQuantileEnvironment
    (μ.tilted (fun x => a*x)) (ν.tilted (fun y => b*y)) ω) m n; uniformInputMeasure]

variable (s : ℝ)
local notation "μs" => μ.tilted (fun x => s*x)
local notation "νs" => ν.tilted (fun y => -s*y)

/-- The chosen update stays convex at every admissible opposite tilt. -/
theorem ConvexOnGaps.oppositeTilt (hC : D.ConvexOnGaps)
    (hμ : Integrable (fun x => Real.exp (s*x)) μ)
    (hν : Integrable (fun y => Real.exp (-s*y)) ν) :
    (D.oppositeTilt s hμ hν).ConvexOnGaps := by
  simpa only [ConvexOnGaps, tilt_support_eq hμ, tilt_support_eq hν, theta_oppositeTilt] using hC

/-- Opposite tilting leaves the selected local Dini routing rule equal pointwise. -/
theorem diniRoute_oppositeTilt (hD : D.MonotoneOnGaps)
    (hμ : Integrable (fun x => Real.exp (s*x)) μ)
    (hν : Integrable (fun y => Real.exp (-s*y)) ν) [IsProbabilityMeasure μs] [IsProbabilityMeasure νs] :
    (D.oppositeTilt s hμ hν).diniRoute (hD.oppositeTilt s hμ hν) = D.diniRoute hD := by
  funext z
  apply Subtype.ext
  simp only [diniRoute, interpolatedTheta, tilt_support_eq hμ, tilt_support_eq hν, theta_oppositeTilt]

/-- Transport the full annealed exit expectation at opposite tilts to its own
stationary product input law, for either coordinate or any other exit observable. -/
theorem coupledAnnealedExit_oppositeTilt (hD : D.MonotoneOnGaps)
    (hμ : Integrable (fun x => Real.exp (s*x)) μ)
    (hν : Integrable (fun y => Real.exp (-s*y)) ν) [IsProbabilityMeasure μs] [IsProbabilityMeasure νs]
    {m n : ℕ} (τ : UpRightPath m n → ℕ) :
    D.coupledAnnealedExit hD s (-s) τ =
      (D.oppositeTilt s hμ hν).annealedExit (hD.oppositeTilt s hμ hν) τ := by
  rw [annealedExit, diniRoute_oppositeTilt]
  exact (measurePreserving_boundaryQuantileEnvironment μs νs).hasLaw.integral_comp
    (((measurable_integral_quenchedPathMeasure (fun π => (τ π : ℝ))).comp
      (D.measurable_transitionField (measurable_diniRoute hD))).aestronglyMeasurable)

/-- Both variance-exit remainders for the actual common-uniform opposite-tilt
path law, with the respective fourth moments of its tilted boundaries. -/
theorem tilted_variance_exit_lengths (hC : D.ConvexOnGaps)
    (hμ : Integrable (fun x => Real.exp (s*x)) μ)
    (hν : Integrable (fun y => Real.exp (-s*y)) ν)
    (hμ₄ : MemLp id 4 μs) (hν₄ : MemLp id 4 νs) (m n : ℕ) :
    let Δ := (m : ℝ)*Var[id; μs] - (n : ℝ)*Var[id; νs]
    let E := D.coupledAnnealedExit hC.monotoneOnGaps s (-s) (m := m) (n := n)
    let V := D.coupledHeightVariance s (-s) m n
    |V - (Δ + 2*Var[id; νs]*E (fun π => π.exit.2))| ≤
        16 * Real.sqrt (∫ z, z^4 ∂νs) * Real.sqrt n ∧
    |V - (-Δ + 2*Var[id; μs]*E (fun π => π.exit.1))| ≤
        16 * Real.sqrt (∫ z, z^4 ∂μs) * Real.sqrt m := by
  let := isProbabilityMeasure_tilted hμ
  let := isProbabilityMeasure_tilted hν
  have law := (measurePreserving_boundaryQuantileEnvironment μs νs).hasLaw.identDistrib
    (MeasurePreserving.id (inputMeasure μs νs)).hasLaw
  have hV : D.coupledHeightVariance s (-s) m n =
      Var[fun ω => (D.oppositeTilt s hμ hν).inputHeight ω m n; inputMeasure μs νs] :=
    (law.comp (D.measurable_inputHeight m n)).variance_eq
  dsimp only
  rw [hV, coupledAnnealedExit_oppositeTilt s hC.monotoneOnGaps hμ hν,
    coupledAnnealedExit_oppositeTilt s hC.monotoneOnGaps hμ hν]
  exact variance_exit_lengths (hC.oppositeTilt s hμ hν) hμ₄ hν₄ m n

/-- One constant controls the vertical and horizontal remainders at every
tilt of a compact subset of the common moment-generating-function domain.
The variance coefficients are the second derivatives of the untilted CGFs. -/
theorem exists_uniform_tilted_variance_exit_lengths (hC : D.ConvexOnGaps) {K : Set ℝ}
    (hK : IsCompact K)
    (hdom : K ⊆ interior (integrableExpSet id μ ∩ (fun t : ℝ => -t) ⁻¹' integrableExpSet id ν)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K, ∀ m n : ℕ,
      let vx := iteratedDeriv 2 (cgf id μ) s
      let vy := iteratedDeriv 2 (cgf id ν) (-s)
      let Δ := (m : ℝ)*vx - (n : ℝ)*vy
      let E := D.coupledAnnealedExit hC.monotoneOnGaps s (-s) (m := m) (n := n)
      let V := D.coupledHeightVariance s (-s) m n
      |V - (Δ + 2*vy*E (fun π => π.exit.2))| ≤ C * Real.sqrt n ∧
      |V - (-Δ + 2*vx*E (fun π => π.exit.1))| ≤ C * Real.sqrt m := by
  obtain ⟨B, _, hB⟩ := exists_uniform_fourthMoment_opposite_tilts μ ν hK hdom
  refine ⟨16 * Real.sqrt B, by positivity, ?_⟩
  intro t ht m n
  have ht' := hdom ht
  rw [interior_inter] at ht'
  have hμ : t ∈ interior (integrableExpSet id μ) := ht'.1
  have hν : -t ∈ interior (integrableExpSet id ν) :=
    (Homeomorph.neg ℝ).isOpenMap.interior_preimage_subset_preimage_interior ht'.2
  dsimp only
  rw [← variance_tilted_mul hμ, ← variance_tilted_mul hν]
  obtain ⟨hy,hx⟩ := tilted_variance_exit_lengths t hC
    (interior_subset (s := integrableExpSet id μ) hμ) (interior_subset (s := integrableExpSet id ν) hν)
    (memLp_tilted_mul hμ 4) (memLp_tilted_mul hν 4) m n
  refine ⟨hy.trans ?_, hx.trans ?_⟩
  · gcongr; exact (hB t ht).2
  · gcongr; exact (hB t ht).1

end LatticeGrowth.ConditionalUpdate
