module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Variance

/-!
# Lattice growth from a conditional quantile

These eight statements are for independent comparison. Only their proofs are holes.
The project library and Solution contain the proofs. Indices of input edges and cells
start at zero. A bulk index (i,j) supplies the cell ending at (i+1,j+1).
-/

set_option warningAsError false

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ProbabilityTheory unitInterval
namespace LatticeGrowth

/- The chosen conditional kernel, supported on every attainable fiber. -/
def gapSet (A B : Set ℝ) : Set ℝ := {v | ∃ x ∈ A, x - v ∈ B}
@[expose] def gapLaw (μ ν : Measure ℝ) : Measure ℝ :=
  (μ.prod ν).map (fun p : ℝ × ℝ => p.1 - p.2)
@[expose] def IsGapKernel (μ ν : Measure ℝ) (K : Kernel ℝ ℝ) : Prop :=
  (μ.prod ν).map (fun p : ℝ × ℝ => (p.1 - p.2, p.1)) = gapLaw μ ν ⊗ₘ K
structure ConditionalUpdate (μ ν : Measure ℝ) where
  kernel : Kernel ℝ ℝ
  markov : IsMarkovKernel kernel
  disintegrates : IsGapKernel μ ν kernel
  fiber : ∀ v ∈ gapSet μ.support ν.support, ∀ᵐ x ∂kernel v, x ∈ μ.support ∧ x - v ∈ ν.support
def lowerQuantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then sInf {x : ℝ | u ≤ cdf μ x} else 0

/- Independent boundaries and independent uniform bulk levels. -/
inductive InputSite where
  | bottom (i : ℕ)
  | left (j : ℕ)
  | bulk (i j : ℕ)
@[expose] def inputMarginal (μ ν : Measure ℝ) : InputSite → Measure ℝ
  | .bottom _ => μ
  | .left _ => ν
  | .bulk _ _ => volume.restrict (Ioo (0 : ℝ) 1)
instance (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i : InputSite) :
    IsProbabilityMeasure (inputMarginal μ ν i) := by
  cases i with
  | bottom _ => exact inferInstanceAs (IsProbabilityMeasure μ)
  | left _ => exact inferInstanceAs (IsProbabilityMeasure ν)
  | bulk _ _ => exact ⟨by simp [inputMarginal, Real.volume_Ioo]⟩
@[expose] def inputMeasure (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : Measure (InputSite → ℝ) :=
  Measure.infinitePi (inputMarginal μ ν)
local notation "𝒰" => (volume.restrict (Ioo (0 : ℝ) 1))

namespace ConditionalUpdate
variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)
local notation "S" => gapSet μ.support ν.support
@[expose] def theta (u v : ℝ) : ℝ := lowerQuantile (D.kernel v) u

/- Point-source rewards are extended infima. BI includes their finiteness. -/
@[expose] def rewardA_ereal (u : ℝ) : EReal :=
  ⨅ v ∈ S, (D.theta u v : EReal)
@[expose] def rewardB_ereal (u : ℝ) : EReal :=
  ⨅ v ∈ S, ((D.theta u v - v : ℝ) : EReal)
@[expose] def rewardA (u : ℝ) : ℝ :=
  (D.rewardA_ereal u).toReal
@[expose] def rewardB (u : ℝ) : ℝ :=
  (D.rewardB_ereal u).toReal
structure BoundaryIntegrable : Prop where
  ae_finite_a : ∀ᵐ u ∂𝒰, D.rewardA_ereal u ≠ ⊥ ∧ D.rewardA_ereal u ≠ ⊤
  ae_finite_b : ∀ᵐ u ∂𝒰, D.rewardB_ereal u ≠ ⊥ ∧ D.rewardB_ereal u ≠ ⊤
  memLp_a : MemLp D.rewardA 2 𝒰
  memLp_b : MemLp D.rewardB 2 𝒰

/- Conditions M, C and PC on this very same update. -/
@[expose] def MonotoneOnGaps (D : ConditionalUpdate μ ν) : Prop :=
  ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ gapSet μ.support ν.support, ∀ w ∈ gapSet μ.support ν.support,
    v < w → 0 ≤ D.theta u w - D.theta u v ∧ D.theta u w - D.theta u v ≤ w - v
@[expose] def ConvexOnGaps (D : ConditionalUpdate μ ν) : Prop :=
  ∀ u ∈ Ioo (0 : ℝ) 1, ConvexOn ℝ (gapSet μ.support ν.support) (D.theta u) ∧
    ContinuousOn (D.theta u) (gapSet μ.support ν.support)
@[expose] def polymerDomain (μ ν : Measure ℝ) (γ : ℝ) : Set ℝ :=
  (fun v => Real.exp (γ * v)) '' gapSet μ.support ν.support
@[expose] def polymerPhi (D : ConditionalUpdate μ ν) (γ u r : ℝ) : ℝ :=
  Real.exp (γ * D.theta u (γ⁻¹ * Real.log r))
@[expose] def PolymerConvexWith (D : ConditionalUpdate μ ν) (γ : ℝ) : Prop :=
  0 < γ ∧ D.MonotoneOnGaps ∧
    ∀ u ∈ Ioo (0 : ℝ) 1,
      ConvexOn ℝ (polymerDomain μ ν γ) (D.polymerPhi γ u) ∧
      ContinuousOn (D.polymerPhi γ u) (polymerDomain μ ν γ)
@[expose] def PolymerConvexOnGaps (D : ConditionalUpdate μ ν) : Prop :=
  ∃ γ, D.PolymerConvexWith γ
end ConditionalUpdate

/- Deterministic shape from the two opposite exponential tilts. -/
abbrev stationaryTiltDomain (μ ν : Measure ℝ) : Set ℝ :=
  interior (integrableExpSet id μ ∩ (fun t : ℝ => -t) ⁻¹' integrableExpSet id ν)
@[expose] def characteristicRatio (μ ν : Measure ℝ) (s : ℝ) : ℝ :=
  iteratedDeriv 2 (cgf id ν) (-s) / iteratedDeriv 2 (cgf id μ) s
@[expose] def shapeLinear (μ ν : Measure ℝ) (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1 * deriv (cgf id μ) s + z.2 * deriv (cgf id ν) (-s)
@[expose] def shapeFunction (μ ν : Measure ℝ) (z : ℝ × ℝ) : ℝ :=
  sInf ((fun s => shapeLinear μ ν s z) '' stationaryTiltDomain μ ν)

/- Regression is an almost sure identity on the joint product law. -/
@[expose] def ewSlope (μ ν : Measure ℝ) : ℝ :=
  Var[id; μ] / (Var[id; μ] + Var[id; ν])
@[expose] def AffineRegression (μ ν : Measure ℝ) : Prop :=
  let V := fun p : ℝ × ℝ => p.1 - p.2
  (μ.prod ν)[Prod.fst | MeasurableSpace.comap V inferInstance] =ᵐ[μ.prod ν]
    fun p => (∫ x, x ∂μ) + ewSlope μ ν * (V p - ∫ z, z ∂gapLaw μ ν)
@[expose] def reflectMeasure (η : Measure ℝ) : Measure ℝ :=
  η.map Neg.neg
@[expose] def centeredCGF (η : Measure ℝ) (t : ℝ) : ℝ :=
  cgf id η t - (∫ x, x ∂η) * t
@[expose] def cumulantCoeff (k : ℕ) (μ ν : Measure ℝ) : ℝ :=
  iteratedDeriv k (cgf id μ) 0 / Var[id; μ] +
    (-1 : ℝ) ^ (k + 1) * iteratedDeriv k (cgf id ν) 0 / Var[id; ν]
@[expose] def thirdCumulant (η : Measure ℝ) : ℝ :=
  ∫ x, (x - ∫ z, z ∂η) ^ 3 ∂η
@[expose] def nonlinearityCoeff (μ ν : Measure ℝ) : ℝ :=
  thirdCumulant μ / Var[id; μ] + thirdCumulant ν / Var[id; ν]
@[expose] def GaussianOrShiftedGammaPair (μ ν : Measure ℝ) : Prop :=
  (∃ (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0), 0 < v₁ ∧ 0 < v₂ ∧
    μ = gaussianReal m₁ v₁ ∧ ν = gaussianReal m₂ v₂) ∨
  (∃ (τ₁ τ₂ a₁ a₂ r : ℝ), 0 < a₁ ∧ 0 < a₂ ∧ 0 < r ∧
    μ = (gammaMeasure a₁ r).map (fun x => τ₁ + x) ∧
    ν = (gammaMeasure a₂ r).map (fun y => τ₂ - y)) ∨
  (∃ (τ₁ τ₂ a₁ a₂ r : ℝ), 0 < a₁ ∧ 0 < a₂ ∧ 0 < r ∧
    μ = (gammaMeasure a₁ r).map (fun x => τ₁ - x) ∧
    ν = (gammaMeasure a₂ r).map (fun y => τ₂ + y))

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

/-- Exact stationary variance under affine regression (Proposition 8.4, prop:EW-variance). -/
theorem ewVariance (D : ConditionalUpdate μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    (hAR : AffineRegression μ ν) (p : I) (hp : p.val = ewSlope μ ν) (m n : ℕ) :
    Var[fun ω => stationary D ω m n; inputMeasure μ ν] =
      (Var[id; μ] + Var[id; ν]) * ∫ k, |(k : ℝ) - (n : ℝ)| ∂binomial (m + n) p := by sorry

/-- Sharp square-root leading term and uniform error (Corollary 8.5, cor:EW-characteristic). -/
theorem ewCharacteristic (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (hAR : AffineRegression μ ν)
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y) :
    ∃ C > (0 : ℝ), ∀ (D : ConditionalUpdate μ ν) (m n : ℕ), 1 ≤ m + n →
      |Var[fun ω => stationary D ω m n; inputMeasure μ ν] -
          Real.sqrt (2 * Var[id; μ] * Var[id; ν] * (m + n : ℝ) / Real.pi)| ≤
        C * (1 + ((m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]) ^ 2) / Real.sqrt (m + n : ℝ) := by sorry

/-- Affine regression, proportional centered CGFs and higher cumulants (Proposition 8.2, prop:EW-affine-regression). -/
theorem regression
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hdom : (0 : ℝ) ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν)) :
    (AffineRegression μ ν ↔
      ∃ r > 0, centeredCGF (reflectMeasure ν) =ᶠ[𝓝 (0 : ℝ)] fun t => r * centeredCGF μ t) ∧
    (AffineRegression μ ν ↔ ∀ k : ℕ, 3 ≤ k → cumulantCoeff k μ ν = 0) ∧
    (∀ r : ℝ, (centeredCGF (reflectMeasure ν) =ᶠ[𝓝 (0 : ℝ)] fun t => r * centeredCGF μ t) →
      r = Var[id; ν] / Var[id; μ]) := by sorry

/-- Classification at zero nonlinearity and strict positivity under APC (Proposition 7.2, prop:cumulant-dichotomy). -/
theorem dichotomy (D : ConditionalUpdate μ ν)
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hμ : MemLp id 3 μ) (hν : MemLp id 3 ν) :
    (D.ConvexOnGaps →
      0 ≤ nonlinearityCoeff μ ν ∧
      (nonlinearityCoeff μ ν = 0 ↔
        ∀ u ∈ Ioo (0 : ℝ) 1, ∃ a b : ℝ, ∀ v ∈ gapSet μ.support ν.support, D.theta u v = a + b * v) ∧
      (nonlinearityCoeff μ ν = 0 ↔ GaussianOrShiftedGammaPair μ ν)) ∧
    (APC D → 0 < nonlinearityCoeff μ ν) := by sorry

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
        Icc (c * N ^ (2 / 3 : ℝ)) (C * N ^ (2 / 3 : ℝ)) := by sorry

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
        Icc (c * Real.exp (-C * t ^ (3 / 2 : ℝ))) (C * Real.exp (-c * t ^ (3 / 2 : ℝ))) := by sorry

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
        C * ((z.1 + z.2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by sorry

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
        atTop (𝓝 (shapeFunction μ ν (x, y))) := by sorry

end Palomar
end LatticeGrowth
