module

public import LatticeGrowth

/-! # Proofs of the eight independent statements in Challenge.lean -/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ProbabilityTheory unitInterval
namespace LatticeGrowth

namespace Palomar
variable {μ ν : Measure ℝ}

/-- Build column zero from the left boundary. Each next column starts with the
bottom increment, then uses the height to the west and the gap south minus west. -/
@[expose] def grid (bottom left : ℕ → ℝ) (rule : ℕ → ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℕ → ℝ)
    (Nat.rec (motive := fun _ => ℝ) 0 (fun j y => y + left j))
    (fun i west => Nat.rec (motive := fun _ => ℝ) (west 0 + bottom i)
      (fun j south => west (j+1) + rule i j (south - west (j+1))))

/-- Stationary boundaries. -/
@[expose] def stationary (D : ConditionalUpdate μ ν) (ω : InputSite → ℝ) :=
  grid (fun i => ω (.bottom i)) (fun j => ω (.left j)) (fun i j => D.theta (ω (.bulk i j)))

/-- Independent uniform array. The point source ignores the two boundary arrays. -/
@[expose] def uniforms : Measure (InputSite → ℝ) :=
  letI : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
  Measure.infinitePi (fun _ : InputSite => volume.restrict (Ioo (0 : ℝ) 1))

/-- Displacement from (1,1). The uniform at the source is unused. -/
@[expose] def fromSource (D : ConditionalUpdate μ ν) (ω : InputSite → ℝ) :=
  grid (fun i => D.rewardA (ω (.bulk (i+1) 0))) (fun j => D.rewardB (ω (.bulk 0 (j+1))))
    (fun i j => D.theta (ω (.bulk (i+1) (j+1))))

/-- Absolute coordinates. The real representative uses zero before the floors are positive. -/
@[expose] def atSite (D : ConditionalUpdate μ ν) (ω : InputSite → ℝ) (m n : ℕ) : ℝ :=
  if 1 ≤ m ∧ 1 ≤ n then fromSource D ω (m - 1) (n - 1) else 0

/-- The upper Dini slope from the right, or from the left at a greatest gap.
APC assumes that the attainable set is an interval. -/
@[expose] def slopeAt (D : ConditionalUpdate μ ν) (u v : ℝ) : ℝ := by
  classical
  let f := fun w => (D.theta u w - D.theta u v) / (w - v)
  exact if IsGreatest (gapSet μ.support ν.support) v then limsup f (𝓝[<] v)
    else limsup f (𝓝[>] v)

/-- Approximate polymer convexity for ordered gaps in the logarithmic cutoff. -/
@[expose] def APC (D : ConditionalUpdate μ ν) : Prop :=
  ∃ r₀ C : ℝ, D.MonotoneOnGaps ∧ Convex ℝ (gapSet μ.support ν.support) ∧
    r₀ ∈ Ioo 0 (Real.exp (-1)) ∧ 0 ≤ C ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioc 0 r₀,
      ∀ v ∈ gapSet μ.support ν.support, ∀ w ∈ gapSet μ.support ν.support,
        -(Real.log (1 / r)) ^ 2 ≤ v → v ≤ w →
        (1 - slopeAt D u v) * Real.exp (r * (D.theta u v - D.theta u w)) +
          slopeAt D u v * Real.exp (r * (D.theta u v - v - D.theta u w + w)) ≤ Real.exp (C * r ^ 3)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem apc_of_slopeAt {D : ConditionalUpdate μ ν}
    (h : APC D) : D.ApproxPolymerConvexOnGaps := by
  obtain ⟨r₀, C, hM, hS, hr₀, hC, hbound⟩ := h
  refine ⟨r₀, C, hM, hS, hr₀, hC, ?_⟩
  intro u hu r hr v hv w hw hcut hvw
  rcases hvw.eq_or_lt with rfl | hlt
  · rw [D.polymerFactor_self]
    exact Real.one_le_exp_iff.mpr (mul_nonneg hC (pow_nonneg hr.1.le _))
  have hs : (D.diniRoute hM (u, v)).val = slopeAt D u v := by
    have hmax : ¬IsGreatest (gapSet μ.support ν.support) v :=
      fun h => hlt.not_ge (h.2 hw)
    rw [D.diniRoute_of_lt hM u hw hlt]
    simp only [slopeAt, ite_eq_right hmax, rightDiniSlope]
    apply Filter.limsup_congr
    filter_upwards [Ioo_mem_nhdsGT hlt] with z hz
    have hzS := hS.ordConnected.out hv hw (show z ∈ Icc v w from ⟨hz.1.le, hz.2.le⟩)
    rw [D.interpolatedTheta_eq u hzS, D.interpolatedTheta_eq u hv]
  unfold ConditionalUpdate.polymerFactor
  simp only [hs]
  exact hbound u hu r hr v hv w hw hcut hlt.le

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem grid_eq (bottom left : ℕ → ℝ) (rule : ℕ → ℕ → ℝ → ℝ) :
    grid bottom left rule = height bottom left rule :=
  height_unique _ _ _ _ rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem stationary_eq (D : ConditionalUpdate μ ν) :
    stationary D = D.inputHeight := by
  funext ω
  unfold stationary
  rw [grid_eq]
  rfl

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem fromSource_eq (D : ConditionalUpdate μ ν) :
    fromSource D = D.pointSourceHeight := by
  funext ω
  unfold fromSource
  rw [grid_eq]
  rfl

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem atSite_eq (D : ConditionalUpdate μ ν) :
    atSite D = D.pointSourceAbsHeight := by
  funext ω m n
  unfold atSite
  rw [fromSource_eq]
  rfl

private theorem uniforms_eq : uniforms = uniformInputMeasure := rfl

/-- Exact stationary variance under affine regression (Proposition 8.4, prop:EW-variance). -/
theorem ewVariance (D : ConditionalUpdate μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    (hAR : AffineRegression μ ν) (p : I) (hp : p.val = ewSlope μ ν) (m n : ℕ) :
    Var[fun ω => stationary D ω m n; inputMeasure μ ν] =
      (Var[id; μ] + Var[id; ν]) * ∫ k, |(k : ℝ) - (n : ℝ)| ∂binomial (m + n) p := by
  rw [stationary_eq]
  have he : p = ewProbability μ ν := Subtype.ext hp
  rw [he, ← variance_gapLaw μ ν hμ hν]
  exact D.heightVariance_eq_binomial hμ hν hAR m n

/-- Sharp square-root leading term and uniform error (Corollary 8.5, cor:EW-characteristic). -/
theorem ewCharacteristic (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (hAR : AffineRegression μ ν)
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y) :
    ∃ C > (0 : ℝ), ∀ (D : ConditionalUpdate μ ν) (m n : ℕ), 1 ≤ m + n →
      |Var[fun ω => stationary D ω m n; inputMeasure μ ν] -
          Real.sqrt (2 * Var[id; μ] * Var[id; ν] * (m + n : ℝ) / Real.pi)| ≤
        C * (1 + ((m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]) ^ 2) / Real.sqrt (m + n : ℝ) := by
  simp only [stationary_eq]
  exact
    ConditionalUpdate.heightVariance_characteristic hμ hν hAR hnμ hnν

/-- Affine regression, proportional centered CGFs and higher cumulants (Proposition 8.2, prop:EW-affine-regression). -/
theorem regression
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hdom : (0 : ℝ) ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν)) :
    (AffineRegression μ ν ↔
      ∃ r > 0, centeredCGF (reflectMeasure ν) =ᶠ[𝓝 (0 : ℝ)] fun t => r * centeredCGF μ t) ∧
    (AffineRegression μ ν ↔ ∀ k : ℕ, 3 ≤ k → cumulantCoeff k μ ν = 0) ∧
    (∀ r : ℝ, (centeredCGF (reflectMeasure ν) =ᶠ[𝓝 (0 : ℝ)] fun t => r * centeredCGF μ t) →
      r = Var[id; ν] / Var[id; μ]) := by
  obtain ⟨h, _, h'⟩ := affineRegression_cumulant_characterization hnμ hnν hdom
  exact ⟨h, h', fun _ hr => centeredCGF_ratio_eq_variance_div hnμ hdom hr⟩

/-- Classification at zero nonlinearity and strict positivity under APC (Proposition 7.2, prop:cumulant-dichotomy). -/
theorem dichotomy (D : ConditionalUpdate μ ν)
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hμ : MemLp id 3 μ) (hν : MemLp id 3 ν) :
    (D.ConvexOnGaps →
      0 ≤ nonlinearityCoeff μ ν ∧
      (nonlinearityCoeff μ ν = 0 ↔
        ∀ u ∈ Ioo (0 : ℝ) 1, ∃ a b : ℝ, ∀ v ∈ gapSet μ.support ν.support, D.theta u v = a + b * v) ∧
      (nonlinearityCoeff μ ν = 0 ↔ GaussianOrShiftedGammaPair μ ν)) ∧
    (APC D → 0 < nonlinearityCoeff μ ν) := by
  obtain ⟨h, h'⟩ := D.cumulant_dichotomy hnμ hnν hμ hν
  exact ⟨fun hc => ⟨(h hc).1, (h hc).2.1, (h hc).2.2.2⟩, fun ha => h' (apc_of_slopeAt ha)⟩

/-- Matching stationary variance bounds throughout the characteristic window (Theorem 10.1, thm:variance). -/
theorem kpzVariance (D : ConditionalUpdate μ ν)
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hdom : (0 : ℝ) ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν))
    {c₀ C₀ A : ℝ} (hc : 0 < c₀) (hC : c₀ ≤ C₀) (hA : 0 ≤ A)
    (hAPC : APC D) :
    ∃ c > 0, ∃ C > 0, ∃ N₀ ≥ (1 : ℝ), ∀ N ≥ N₀, ∀ m n : ℕ,
      max (m : ℝ) (n : ℝ) ∈ Icc (c₀ * N) (C₀ * N) →
      |(m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]| ≤ A * N ^ (2 / 3 : ℝ) →
      Var[fun ω => stationary D ω m n; inputMeasure μ ν] ∈
        Icc (c * N ^ (2 / 3 : ℝ)) (C * N ^ (2 / 3 : ℝ)) := by
  rw [stationary_eq]
  obtain ⟨c, pc, C, pC, N₀, h₀, H⟩ :=
    D.characteristic_variance_matching hnμ hnν (apc_of_slopeAt hAPC) hdom hc hC hA
  exact ⟨c, pc, C, pC, N₀, h₀, fun _ hN _ _ hw hΔ => H hN hw.1 hw.2 hΔ⟩

/-- Both bounds concern the same upper-tail event (Theorem 9.1, thm:tails). -/
theorem upperTail (D : ConditionalUpdate μ ν)
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hdom : (0 : ℝ) ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν))
    {c₀ C₀ A : ℝ} (hc : 0 < c₀) (hC : c₀ ≤ C₀) (hA : 0 ≤ A)
    (hPC : D.PolymerConvexOnGaps) :
    ∃ c > 0, ∃ C > 0, ∀ N ≥ (1 : ℝ), ∀ m n : ℕ,
      max (m : ℝ) (n : ℝ) ∈ Icc (c₀ * N) (C₀ * N) →
      |(m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]| ≤ A * N ^ (2 / 3 : ℝ) →
      ∀ t ∈ Icc 1 (c * N ^ (2 / 3 : ℝ)),
      (inputMeasure μ ν).real {ω | stationary D ω m n -
        (∫ η, stationary D η m n ∂inputMeasure μ ν) ≥ t * N ^ (1 / 3 : ℝ)} ∈
        Icc (c * Real.exp (-C * t ^ (3 / 2 : ℝ))) (C * Real.exp (-c * t ^ (3 / 2 : ℝ))) := by
  rw [stationary_eq]
  obtain ⟨c, pc, C, pC, H⟩ :=
    D.characteristic_upper_tail_moderate_deviations hnμ hnν hPC hdom hc hC hA
  exact ⟨c, pc, C, pC, fun _ hN _ _ hw hΔ _ ht => H hN hw.1 hw.2 hΔ ht.1 ht.2⟩

/-- Mean-square and variance bounds from (1,1) on compact characteristic sectors (Theorem 11.5, bf:thm:main). -/
theorem pointSource (D : ConditionalUpdate μ ν)
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hPC : D.PolymerConvexOnGaps)
    (hBI : D.BoundaryIntegrable)
    (hJ_ne : (stationaryTiltDomain μ ν).Nonempty)
    {J₀ : Set ℝ} (hJ₀_comp : IsCompact J₀) (hJ₀_sub : J₀ ⊆ stationaryTiltDomain μ ν) :
    ∃ C > 0, ∃ L₀ : ℕ, ∀ z : ℕ × ℕ, 0 < z.1 → 0 < z.2 → L₀ ≤ z.1 + z.2 →
      (z.1 : ℝ) / (z.2 : ℝ) ∈ characteristicRatio μ ν '' J₀ →
      MemLp (fun ω => fromSource D ω z.1 z.2) 2 uniforms ∧
      (∫ ω, (fromSource D ω z.1 z.2 -
        shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) ^ 2 ∂uniforms) ≤
        C * ((z.1 + z.2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ∧
      Var[fun ω => fromSource D ω z.1 z.2; uniforms] ≤
        C * ((z.1 + z.2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
  rw [fromSource_eq, uniforms_eq]
  exact D.pointSource_shape_bound hnμ hnν hPC hBI hJ_ne hJ₀_comp hJ₀_sub

/-- Shape identification, L² and almost sure convergence along a fixed ray (Corollary 11.9, bf:cor:lln). -/
theorem lawOfLargeNumbers (D : ConditionalUpdate μ ν)
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hPC : D.PolymerConvexOnGaps)
    (hBI : D.BoundaryIntegrable)
    {lam x y : ℝ} (hlam : lam ∈ stationaryTiltDomain μ ν)
    (hx : 0 < x) (hy : 0 < y) (hxy : x / y = characteristicRatio μ ν lam) :
    shapeFunction μ ν (x, y) = shapeLinear μ ν lam (x, y) ∧
    (∀ᶠ N : ℕ in atTop, 1 ≤ Nat.floor ((N : ℝ) * x) ∧ 1 ≤ Nat.floor ((N : ℝ) * y)) ∧
    (∀ N : ℕ, MemLp (fun ω =>
        atSite D ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) / (N : ℝ))
      2 uniforms) ∧
    Tendsto (fun N : ℕ => eLpNorm (fun ω =>
        atSite D ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) / (N : ℝ) -
          shapeFunction μ ν (x, y)) 2 uniforms) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => ∫ ω,
        (atSite D ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) / (N : ℝ) -
          shapeFunction μ ν (x, y)) ^ 2 ∂uniforms) atTop (𝓝 0) ∧
    ∀ᵐ ω ∂uniforms,
      Tendsto (fun N : ℕ =>
        atSite D ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) / (N : ℝ))
        atTop (𝓝 (shapeFunction μ ν (x, y))) := by
  rw [atSite_eq, uniforms_eq]
  exact D.pointSource_law_of_large_numbers hnμ hnν hPC hBI hlam hx hy hxy

end Palomar
end LatticeGrowth
