module

public import LatticeGrowth.EW.AffineRegression
public import LatticeGrowth.EW.Binomial
public import LatticeGrowth.EW.CellCovariance
public import LatticeGrowth.EW.FreshCell
public import LatticeGrowth.Model.StationaryTilts
public import LatticeGrowth.Stationary.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact Edwards–Wilkinson variance under affine regression -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace LatticeGrowth

private theorem ewSlope_mul_total (μ ν : Measure ℝ) :
    ewSlope μ ν * (Var[id; μ] + Var[id; ν]) = Var[id; μ] := by
  by_cases h : Var[id; μ] + Var[id; ν] = 0
  · rw [h, mul_zero]
    linarith [variance_nonneg id μ, variance_nonneg id ν]
  · exact div_mul_cancel₀ _ h

/-- The probability `p` in the binomial law of `eq:EW-binomial-variance`. -/
@[expose] noncomputable def ewProbability (μ ν : Measure ℝ) : I :=
  ⟨ewSlope μ ν, div_nonneg (variance_nonneg ..) (add_nonneg (variance_nonneg ..) (variance_nonneg ..)),
    by
      by_cases h : 0 < Var[id; μ] + Var[id; ν]
      · exact (div_le_one h).mpr (le_add_of_nonneg_right (variance_nonneg ..))
      · have hz : Var[id; μ] + Var[id; ν] = 0 := by
          linarith [variance_nonneg id μ, variance_nonneg id ν]
        simp [ewSlope, hz]⟩

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : ConditionalUpdate μ ν)

local notation "P" => inputMeasure μ ν

/-- Stationary endpoint variance `v_{m,n}` in `prop:EW-variance`. -/
@[expose] noncomputable def heightVariance (i j : ℕ) : ℝ :=
  Var[fun ω => D.inputHeight ω i j; P]

/-- The two-neighbor recursion in `prop:EW-variance`, obtained by integrating the
fresh cell over its uniform level while keeping both predecessor heights fixed. -/
theorem heightVariance_succ_succ (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    (hAR : AffineRegression μ ν) (i j : ℕ) :
    D.heightVariance (i+1) (j+1) =
      (1-ewSlope μ ν) * D.heightVariance i (j+1) + ewSlope μ ν * D.heightVariance (i+1) j := by
  let W := fun ω => D.inputHeight ω i (j+1)
  let S := fun ω => D.inputHeight ω (i+1) j
  let H := fun ω => D.inputHeight ω (i+1) (j+1)
  let V := S - W
  let X := H - W
  let U := fun ω : InputSite → ℝ => ω (.bulk i j)
  let p := ewSlope μ ν
  have hW : MemLp W 2 P := (D.height_covariance hμ hν i (j+1)).1
  have hS : MemLp S 2 P := (D.height_covariance hμ hν (i+1) j).1
  have hH : MemLp H 2 P := (D.height_covariance hμ hν (i+1) (j+1)).1
  have hu : HasLaw U (volume.restrict (Ioo (0:ℝ) 1)) P := inputCoordinate_hasLaw μ ν (.bulk i j)
  have hv : HasLaw V (gapLaw μ ν) P := D.incomingGap_hasLaw i j
  have hx : HasLaw X μ P :=
    (measurePreserving_fst (μ := μ) (ν := ν)).hasLaw.comp (D.outgoingPair_hasLaw i j)
  have huwv : IndepFun U (fun ω => (W ω, V ω)) P :=
    (D.indepFun_uniform_predecessors i j).comp measurable_id
      (measurable_fst.prodMk (measurable_snd.sub measurable_fst))
  have update : (fun ω => D.theta (U ω) (V ω)) = X := by
    funext ω
    have hc := height_cell_succ (fun i => ω (.bottom i)) (fun j => ω (.left j))
      (fun i j => D.theta (ω (.bulk i j))) i j
    change H ω = W ω + D.theta (U ω) (V ω) at hc
    exact (eq_sub_of_add_eq' hc.symm)
  have hX : MemLp (fun ω => D.theta (U ω) (V ω)) 2 P := update ▸ hH.sub hW
  have ha := D.ae_integral_theta_of_affineRegression hμ hAR
  let c := (∫ x, x ∂μ) - p * ∫ v, v ∂gapLaw μ ν
  have havg : ∀ᵐ v ∂gapLaw μ ν, (∫ u, D.theta u v ∂volume.restrict (Ioo (0:ℝ) 1)) = c+p*v := by
    filter_upwards [ha] with v h
    rw [h]
    dsimp [c,p]
    ring
  have hcov := covariance_cell_of_affine_average D.measurable_theta hu hv huwv hW (hS.sub hW)
    hX havg
  rw [update] at hcov
  have hxvar := variance_add hW (hH.sub hW)
  have hvvar := variance_add hW (hS.sub hW)
  change Var[W+X; P] = Var[W; P] + 2 * cov[W,X; P] + Var[X; P] at hxvar
  change Var[W+V; P] = Var[W; P] + 2 * cov[W,V; P] + Var[V; P] at hvvar
  rw [show W + X = H by dsimp [X]; abel, hx.variance_eq] at hxvar
  rw [show W + V = S by dsimp [V]; abel, hv.variance_eq, variance_gapLaw μ ν hμ hν] at hvvar
  change Var[H; P] = (1-p)*Var[W; P] + p*Var[S; P]
  linear_combination hxvar - p * hvvar + 2 * hcov - ewSlope_mul_total μ ν

/-- Exact stationary variance for every endpoint, including both axes and the origin
(`prop:EW-variance`, `eq:EW-binomial-variance`). The binomial expectation is taken
under the law with `m+n` trials and success probability `Var μ / Var ρ`. -/
theorem heightVariance_eq_binomial (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    (hAR : AffineRegression μ ν) (m n : ℕ) :
    D.heightVariance m n = Var[id; gapLaw μ ν] *
      ∫ k, |(k:ℝ) - (n:ℝ)| ∂binomial (m+n) (ewProbability μ ν) := by
  apply eq_mul_binomialDeviation (ewProbability μ ν)
  · intro i
    change D.heightVariance i 0 = Var[id; gapLaw μ ν] * (i * ewSlope μ ν)
    rw [heightVariance, (D.bottom_variance hμ i).2, variance_gapLaw μ ν hμ hν]
    linear_combination -(i:ℝ) * ewSlope_mul_total μ ν
  · intro j
    change D.heightVariance 0 j = Var[id; gapLaw μ ν] * (j * (1-ewSlope μ ν))
    rw [heightVariance, (D.left_variance hν j).2, variance_gapLaw μ ν hμ hν]
    linear_combination (j:ℝ) * ewSlope_mul_total μ ν
  · exact D.heightVariance_succ_succ hμ hν hAR

end ConditionalUpdate
end LatticeGrowth
