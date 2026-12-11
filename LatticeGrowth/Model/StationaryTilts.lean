module

public import LatticeGrowth.Model.DownRight
public import LatticeGrowth.Model.OppositeTilts
public import LatticeGrowth.Model.Stationarity

/-! # Version independence and stationarity under opposite boundary tilts

The common-input comparison uses only the one-cell incoming gap law. Its
countable intersection puts the entire quadrant on one probability-one event.
-/

public section

open MeasureTheory ProbabilityTheory

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : ConditionalUpdate μ ν)

/-- Quantile versions for admissible opposite tilts agree for almost every original
gap, simultaneously at all uniform levels (`eq:theta-tilt-invariance`). -/
theorem ae_theta_opposite_tilts (s : ℝ)
    (hμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hν : Integrable (fun y => Real.exp (-s * y)) ν)
    (E : ConditionalUpdate (μ.tilted (fun x => s*x)) (ν.tilted (fun y => -s*y))) :
    ∀ᵐ v ∂gapLaw μ ν, ∀ u, D.theta u v = E.theta u v :=
  D.disintegrates.ae_lowerQuantile_opposite_tilts s hμ hν E.disintegrates

/-- The gap presented to each cell has the same distribution as an independent
horizontal boundary increment minus an independent vertical one (`eq:local-stationarity`). -/
theorem incomingGap_hasLaw (i j : ℕ) :
    HasLaw (fun ω => D.inputHeight ω (i+1) j - D.inputHeight ω i (j+1))
      (gapLaw μ ν) (inputMeasure μ ν) := by
  have hg : HasLaw (fun p : ℝ × ℝ => p.1 - p.2) (gapLaw μ ν) (μ.prod ν) :=
    ⟨(measurable_fst.sub measurable_snd).aemeasurable, (gapLaw_eq_map μ ν).symm⟩
  simpa only [Function.comp_def, incoming_gap] using hg.comp (D.incomingPair_hasLaw i j)

/-- Two conditional-quantile versions yield almost surely the same *entire* height
field on a common independent environment (`def:field`). No pointwise regularity
of either version is required. -/
theorem inputHeight_ae_eq (E : ConditionalUpdate μ ν) :
    D.inputHeight =ᵐ[inputMeasure μ ν] E.inputHeight := by
  have hc (i j : ℕ) : ∀ᵐ ω ∂inputMeasure μ ν, ∀ u,
      D.theta u (D.inputHeight ω (i+1) j - D.inputHeight ω i (j+1)) =
      E.theta u (D.inputHeight ω (i+1) j - D.inputHeight ω i (j+1)) := by
    apply ae_of_ae_map (p := fun v => ∀ u, D.theta u v = E.theta u v) (D.incomingGap_hasLaw i j).aemeasurable
    rw [(D.incomingGap_hasLaw i j).map_eq]
    exact D.ae_theta_eq E
  have hall := ae_all_iff.mpr fun i => ae_all_iff.mpr (hc i)
  filter_upwards [hall] with ω hω
  apply height_unique
  · exact height_origin ..
  · exact fun _ => height_bottom_succ ..
  · exact fun _ => height_left_succ ..
  · intro i j
    have h := height_cell_succ (fun i => ω (.bottom i)) (fun j => ω (.left j))
      (fun i j => D.theta (ω (.bulk i j))) i j
    change D.inputHeight ω (i+1) (j+1) = D.inputHeight ω i (j+1) +
      D.theta (ω (.bulk i j)) (D.inputHeight ω (i+1) j - D.inputHeight ω i (j+1)) at h
    exact h.trans (congrArg (D.inputHeight ω i (j+1) + ·) (hω i j _))

section TiltedField

variable (s : ℝ) (hμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hν : Integrable (fun y => Real.exp (-s * y)) ν)

local notation "μs" => μ.tilted (fun x => s*x)
local notation "νs" => ν.tilted (fun y => -s*y)
local notation "Pₛ" => @inputMeasure μs νs (isProbabilityMeasure_tilted hμ)
  (isProbabilityMeasure_tilted hν)

/-- A separately chosen tilted kernel gives the same whole field as the original
update on a common sample of the opposite-tilted boundary inputs (`cor:opposite-tilts`). -/
theorem inputHeight_opposite_tilts_ae_eq (E : ConditionalUpdate μs νs) :
    D.inputHeight =ᵐ[Pₛ] E.inputHeight := by
  have := isProbabilityMeasure_tilted hμ
  have := isProbabilityMeasure_tilted hν
  exact (D.oppositeTilt s hμ hν).inputHeight_ae_eq E

/-- Under admissible opposite tilts the field using the original update has mutually
independent increments along every down-right path, with the tilted edge marginals
(`cor:opposite-tilts`). -/
theorem downRight_opposite_tilts {ι : Type*} [LinearOrder ι]
    {e : ι → DownRightEdge} (he : IsDownRightFamily e) :
    iIndepFun (fun a ω => (e a).increment (D.inputHeight ω)) Pₛ ∧
      ∀ a, HasLaw (fun ω => (e a).increment (D.inputHeight ω))
        (inputMarginal μs νs (e a).site) Pₛ := by
  have := isProbabilityMeasure_tilted hμ
  have := isProbabilityMeasure_tilted hν
  exact (D.oppositeTilt s hμ hν).downRight he

/-- Under opposite boundary tilts the full recentered height field built with the
original update retains its joint law under every quadrant translation
(`cor:opposite-tilts`, `eq:height-stationarity`). -/
theorem height_stationarity_opposite_tilts (k l : ℕ) :
    IdentDistrib (fun ω i j => D.inputHeight ω (k+i) (l+j) - D.inputHeight ω k l)
      D.inputHeight Pₛ Pₛ := by
  have := isProbabilityMeasure_tilted hμ
  have := isProbabilityMeasure_tilted hν
  exact (D.oppositeTilt s hμ hν).height_stationarity k l

/-- All translated horizontal and vertical increments under opposite boundary tilts
retain their joint law (`cor:opposite-tilts`, `eq:edge-stationarity`). -/
theorem edge_stationarity_opposite_tilts (k l : ℕ) :
    IdentDistrib (fun ω i j => (horizontal (D.inputHeight ω) (k+i) (l+j),
      vertical (D.inputHeight ω) (k+i) (l+j)))
      (fun ω i j => (horizontal (D.inputHeight ω) i j, vertical (D.inputHeight ω) i j))
      Pₛ Pₛ := by
  have := isProbabilityMeasure_tilted hμ
  have := isProbabilityMeasure_tilted hν
  exact (D.oppositeTilt s hμ hν).edge_stationarity k l

end TiltedField
end LatticeGrowth.ConditionalUpdate
