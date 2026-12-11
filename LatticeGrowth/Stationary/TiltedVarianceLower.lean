module

public import LatticeGrowth.Model.BoundaryCoupling
public import LatticeGrowth.Model.OppositeTilts
public import LatticeGrowth.Stationary.VarianceLower
public import Mathlib.Probability.Moments.Tilted

/-! # Variance imbalance for opposite boundary tilts

The bound in the lower half of `eq:variance-upper` applies to the common-uniform
height built from the original update. At interior tilts its imbalance is the
difference of the two boundary cumulant curvatures weighted by the side lengths.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ConditionalUpdate μ ν}

variable (s : ℝ)

local notation "μs" => μ.tilted (fun x => s * x)
local notation "νs" => ν.tilted (fun y => -s * y)

/-- Assumption M persists at every admissible opposite tilt, including at null gaps. -/
theorem MonotoneOnGaps.oppositeTilt (hD : D.MonotoneOnGaps)
    (hμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hν : Integrable (fun y => Real.exp (-s * y)) ν) :
    (D.oppositeTilt s hμ hν).MonotoneOnGaps := by
  have supp {η : Measure ℝ} {a : ℝ} (h : Integrable (fun x => Real.exp (a * x)) η) :
      (η.tilted (fun x => a * x)).support = η.support :=
    Set.Subset.antisymm (tilted_absolutelyContinuous _ _).support_mono
      (absolutelyContinuous_tilted h).support_mono
  simpa only [MonotoneOnGaps, supp hμ, supp hν, theta_oppositeTilt] using hD

/-- Opposite-tilt variance imbalance on the common uniforms, assuming finite second
moments of the tilted boundary laws. This includes every site on the axes. -/
theorem tilted_variance_ge_abs_imbalance (hD : D.MonotoneOnGaps)
    (hμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hν : Integrable (fun y => Real.exp (-s * y)) ν)
    (hμ₂ : MemLp id 2 μs) (hν₂ : MemLp id 2 νs) (m n : ℕ) :
    |(m : ℝ) * Var[id; μs] - (n : ℝ) * Var[id; νs]| ≤
      Var[fun ω => D.inputHeight (boundaryQuantileEnvironment μs νs ω) m n;
        uniformInputMeasure] := by
  let := isProbabilityMeasure_tilted hμ
  let := isProbabilityMeasure_tilted hν
  have law := (measurePreserving_boundaryQuantileEnvironment μs νs).hasLaw.identDistrib
    (MeasurePreserving.id (inputMeasure μs νs)).hasLaw
  have heightLaw := law.comp (D.measurable_inputHeight m n)
  exact (variance_ge_abs_imbalance (hD.oppositeTilt s hμ hν) hμ₂ hν₂ m n).trans_eq
    heightLaw.variance_eq.symm

/-- The lower half of `eq:variance-upper` in `cor:variance-exits`, in the
cumulant-derivative form of `eq:Delta_s`, for every tilt in the manuscript's
open domain `𝒥`. -/
theorem tilted_variance_ge_abs_cgf_imbalance (hD : D.MonotoneOnGaps)
    (hs : s ∈ interior (integrableExpSet id μ ∩ (fun t : ℝ => -t) ⁻¹' integrableExpSet id ν))
    (m n : ℕ) :
    |(m : ℝ) * iteratedDeriv 2 (cgf id μ) s - (n : ℝ) * iteratedDeriv 2 (cgf id ν) (-s)| ≤
      Var[fun ω => D.inputHeight (boundaryQuantileEnvironment μs νs ω) m n;
        uniformInputMeasure] := by
  rw [interior_inter] at hs
  have hμ : s ∈ interior (integrableExpSet id μ) := hs.1
  have hν : -s ∈ interior (integrableExpSet id ν) :=
    (Homeomorph.neg ℝ).isOpenMap.interior_preimage_subset_preimage_interior hs.2
  rw [← variance_tilted_mul hμ, ← variance_tilted_mul hν]
  exact tilted_variance_ge_abs_imbalance s hD (interior_subset (s := integrableExpSet id μ) hμ)
    (interior_subset (s := integrableExpSet id ν) hν)
    (memLp_tilted_mul hμ 2) (memLp_tilted_mul hν 2) m n

end LatticeGrowth.ConditionalUpdate
