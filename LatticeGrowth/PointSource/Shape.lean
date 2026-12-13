module

public import LatticeGrowth.PointSource.Field
public import LatticeGrowth.PointSource.StationaryInput
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic variational shape and quadratic tangent-plane estimates (`bf:eq:shape`, `bf:lem:shape`)

This module formalizes Section `sec:point-source` (`bf:eq:shape`, `eq:point-source-shape-growth`,
`eq:point-source-mean-derivative`, `eq:fraks`) and Appendix Lemma `bf:lem:shape` (`bf:eq:plane`,
`bf:eq:window-plane`):

1. Defines the tangent linear functional `shapeLinear μ ν s z = z.1 K_μ'(s) + z.2 K_ν'(-s)`, the
   variational shape `shapeFunction μ ν z = inf_{s ∈ 𝒥} ℓ_s(z)`, the real-coordinate imbalance
   `realImbalance μ ν s z = z.1 K_μ''(s) - z.2 K_ν''(-s)`, the normalized direction
   `normalizedAngle z = z.1 / (z.1 + z.2)`, the normalized characteristic angle
   `normalizedCharacteristicAngle μ ν s = χ(s) / (1 + χ(s))`, and the unique characteristic tilt
   `characteristicTilt μ ν z` on `characteristicSector μ ν`.
2. Uses Assumption `BI` via `integral_rewards_le_deriv_cgf` to establish a genuine lower bound on
   `{ℓ_s(z) | s ∈ 𝒥}`, proving finiteness, linear growth `|f(z)| ≤ C (z.1 + z.2)`, concavity, and
   positive homogeneity on the nonnegative quadrant `[0, ∞)^2`.
3. Proves that `s(z)` is the unique minimizer on `characteristicSector μ ν` with `f(z) = ℓ_{s(z)}(z)`
   and `Δ_{s(z)}(z) = 0`, and that `f` is `C^2` (in fact `C^∞`) on `characteristicSector μ ν`
   (`bf:lem:shape` (i)).
4. Proves the uniform quadratic tangent-plane estimate `0 ≤ ℓ_s(w) - f(w) ≤ C |w - d|_1^2 / L`
   (`bf:lem:shape` (ii), `bf:eq:plane`, allowing `w` outside the characteristic sector), the
   imbalance bound `0 ≤ ℓ_s(z) - f(z) ≤ C |Δ_s(z)|^2 / |z|_1` (`bf:lem:shape` (iii),
   `bf:eq:window-plane`), and local Lipschitz continuity on compact characteristic sectors.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LatticeGrowth

local notation "𝒰" => (volume.restrict (Ioo (0 : ℝ) 1))

/-! ### 1. Definitions (`bf:eq:shape`, `eq:alpha_v_F_def`) -/

/-- The tangent linear functional `ℓ_s(z) = z_1 K_μ'(s) + z_2 K_ν'(-s)` (`bf:eq:shape`). -/
@[expose] noncomputable def shapeLinear (μ ν : Measure ℝ) (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1 * deriv (cgf id μ) s + z.2 * deriv (cgf id ν) (-s)

/-- The variational shape `𝔣(z) = inf_{s ∈ 𝒥} ℓ_s(z)` (`bf:eq:shape`). -/
@[expose] noncomputable def shapeFunction (μ ν : Measure ℝ) (z : ℝ × ℝ) : ℝ :=
  sInf ((fun s => shapeLinear μ ν s z) '' stationaryTiltDomain μ ν)

/-- Real-coordinate extension `Δ_s(z_1, z_2) = z_1 K_μ''(s) - z_2 K_ν''(-s)` of `cgfImbalance`
(`eq:point-source-mean-derivative`). -/
@[expose] noncomputable def realImbalance (μ ν : Measure ℝ) (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1 * iteratedDeriv 2 (cgf id μ) s - z.2 * iteratedDeriv 2 (cgf id ν) (-s)

/-- The open characteristic sector `{z ∈ (0, ∞)^2 : z_1 / z_2 ∈ χ(𝒥)}` (`bf:lem:shape`). -/
@[expose] def characteristicSector (μ ν : Measure ℝ) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 / z.2 ∈ characteristicRatio μ ν '' stationaryTiltDomain μ ν}

/-- The unique characteristic tilt `s(z) ∈ 𝒥` solving `χ(s(z)) = z_1 / z_2` on the characteristic
sector (`eq:fraks`). -/
@[expose] noncomputable def characteristicTilt (μ ν : Measure ℝ) (z : ℝ × ℝ) : ℝ :=
  Function.invFunOn (characteristicRatio μ ν) (stationaryTiltDomain μ ν) (z.1 / z.2)

/-- The normalized direction `α(z) = z_1 / (z_1 + z_2)` (`eq:alpha_v_F_def`). -/
@[expose] noncomputable def normalizedAngle (z : ℝ × ℝ) : ℝ :=
  z.1 / (z.1 + z.2)

/-- The normalized characteristic direction `υ(s) = χ(s) / (1 + χ(s))` (`eq:alpha_v_F_def`). -/
@[expose] noncomputable def normalizedCharacteristicAngle (μ ν : Measure ℝ) (s : ℝ) : ℝ :=
  characteristicRatio μ ν s / (1 + characteristicRatio μ ν s)

/-- `ℓ^1` norm `|z|_1 = |z_1| + |z_2|` on `ℝ × ℝ`. -/
@[expose] def l1Norm (z : ℝ × ℝ) : ℝ :=
  |z.1| + |z.2|

theorem realImbalance_nat (μ ν : Measure ℝ) (s : ℝ) (m n : ℕ) :
    realImbalance μ ν s ((m : ℝ), (n : ℝ)) = cgfImbalance μ ν s m n := rfl

theorem shapeLinear_nat_eq_tiltedMeanPhi (μ ν : Measure ℝ) (s : ℝ) (m n : ℕ) :
    shapeLinear μ ν s ((m : ℝ), (n : ℝ)) = tiltedMeanPhi μ ν m n s := rfl

/-! ### 2. Derivative of `s ↦ ℓ_s(z)` and lower bounds from `BI` -/

theorem hasDerivAt_shapeLinear {μ ν : Measure ℝ} {s : ℝ}
    (hs : s ∈ stationaryTiltDomain μ ν) (z : ℝ × ℝ) :
    HasDerivAt (fun r => shapeLinear μ ν r z) (realImbalance μ ν s z) s := by
  obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  have hdμ : HasDerivAt (deriv (cgf id μ)) (iteratedDeriv 2 (cgf id μ) s) s := by
    have h1 := (analyticOnNhd_iteratedDeriv_cgf id μ 1 s hsμ).differentiableAt.hasDerivAt
    rw [← iteratedDeriv_succ, iteratedDeriv_one] at h1
    exact h1
  have hdν0 : HasDerivAt (deriv (cgf id ν)) (iteratedDeriv 2 (cgf id ν) (-s)) (-s) := by
    have h1 := (analyticOnNhd_iteratedDeriv_cgf id ν 1 (-s) hsν).differentiableAt.hasDerivAt
    rw [← iteratedDeriv_succ, iteratedDeriv_one] at h1
    exact h1
  have hdν : HasDerivAt (fun r => deriv (cgf id ν) (-r)) (-iteratedDeriv 2 (cgf id ν) (-s)) s := by
    simpa [Function.comp_def] using hdν0.comp s (hasDerivAt_id s).neg
  have hsum := (hdμ.const_mul z.1).add (hdν.const_mul z.2)
  refine hsum.congr_deriv ?_
  unfold realImbalance
  ring

theorem realImbalance_eq_mul_sub_ratio {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) (z : ℝ × ℝ) :
    realImbalance μ ν s z =
      iteratedDeriv 2 (cgf id μ) s * (z.1 - z.2 * characteristicRatio μ ν s) := by
  have hvx : 0 < iteratedDeriv 2 (cgf id μ) s :=
    iteratedDeriv_two_cgf_pos_of_nonDirac hnμ
      (mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs).1
  unfold realImbalance characteristicRatio
  field_simp [hvx.ne']

theorem hasDerivAt_realImbalance {μ ν : Measure ℝ} {s : ℝ}
    (hs : s ∈ stationaryTiltDomain μ ν) (z : ℝ × ℝ) :
    HasDerivAt (fun r => realImbalance μ ν r z)
      (z.1 * iteratedDeriv 3 (cgf id μ) s + z.2 * iteratedDeriv 3 (cgf id ν) (-s)) s := by
  obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  have hdμ : HasDerivAt (iteratedDeriv 2 (cgf id μ)) (iteratedDeriv 3 (cgf id μ) s) s := by
    have h1 := (analyticOnNhd_iteratedDeriv_cgf id μ 2 s hsμ).differentiableAt.hasDerivAt
    rwa [← iteratedDeriv_succ] at h1
  have hdν0 : HasDerivAt (iteratedDeriv 2 (cgf id ν)) (iteratedDeriv 3 (cgf id ν) (-s)) (-s) := by
    have h1 := (analyticOnNhd_iteratedDeriv_cgf id ν 2 (-s) hsν).differentiableAt.hasDerivAt
    rwa [← iteratedDeriv_succ] at h1
  have hdν : HasDerivAt (fun r => iteratedDeriv 2 (cgf id ν) (-r))
      (-iteratedDeriv 3 (cgf id ν) (-s)) s := by
    simpa [Function.comp_def] using hdν0.comp s (hasDerivAt_id s).neg
  have hdiff := (hdμ.const_mul z.1).sub (hdν.const_mul z.2)
  refine hdiff.congr_deriv ?_
  ring

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (D : ConditionalUpdate μ ν)

/-- Under `(M)` and `(BI)`, the set `{ℓ_s(z) | s ∈ 𝒥}` is bounded below by
`z_1 𝔼[𝔞_U] + z_2 𝔼[𝔟_U]` for every `z ∈ [0, ∞)^2` (`eq:point-source-shape-growth`). -/
theorem bddBelow_shapeLinear (hD : D.MonotoneOnGaps) (hBI : D.BoundaryIntegrable)
    {z : ℝ × ℝ} (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) :
    BddBelow ((fun s => shapeLinear μ ν s z) '' stationaryTiltDomain μ ν) ∧
      ∀ s ∈ stationaryTiltDomain μ ν,
        z.1 * (∫ u, D.rewardA u ∂𝒰) + z.2 * (∫ u, D.rewardB u ∂𝒰) ≤ shapeLinear μ ν s z := by
  have hle : ∀ s ∈ stationaryTiltDomain μ ν,
      z.1 * (∫ u, D.rewardA u ∂𝒰) + z.2 * (∫ u, D.rewardB u ∂𝒰) ≤ shapeLinear μ ν s z := by
    intro s hs
    obtain ⟨ha, hb⟩ := D.integral_rewards_le_deriv_cgf hD hBI hs
    unfold shapeLinear
    exact add_le_add (mul_le_mul_of_nonneg_left ha hz1) (mul_le_mul_of_nonneg_left hb hz2)
  exact ⟨⟨z.1 * (∫ u, D.rewardA u ∂𝒰) + z.2 * (∫ u, D.rewardB u ∂𝒰),
    by rintro _ ⟨s, hs, rfl⟩; exact hle s hs⟩, hle⟩

/-- Two-sided linear growth bound `eq:point-source-shape-growth` for `shapeFunction μ ν z` on
`[0, ∞)^2`. -/
theorem shapeFunction_bounds (hD : D.MonotoneOnGaps) (hBI : D.BoundaryIntegrable)
    {s₀ : ℝ} (hs₀ : s₀ ∈ stationaryTiltDomain μ ν)
    {z : ℝ × ℝ} (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) :
    z.1 * (∫ u, D.rewardA u ∂𝒰) + z.2 * (∫ u, D.rewardB u ∂𝒰) ≤ shapeFunction μ ν z ∧
      shapeFunction μ ν z ≤ shapeLinear μ ν s₀ z := by
  obtain ⟨hbdd, hle⟩ := D.bddBelow_shapeLinear hD hBI hz1 hz2
  have hne : ((fun s => shapeLinear μ ν s z) '' stationaryTiltDomain μ ν).Nonempty :=
    ⟨shapeLinear μ ν s₀ z, s₀, hs₀, rfl⟩
  refine ⟨le_csInf hne ?_, csInf_le hbdd ⟨s₀, hs₀, rfl⟩⟩
  rintro _ ⟨s, hs, rfl⟩
  exact hle s hs

/-- `shapeFunction μ ν z ≤ shapeLinear μ ν s z` for all `s ∈ 𝒥` and `z ∈ [0, ∞)^2`. -/
theorem shapeFunction_le_shapeLinear (hD : D.MonotoneOnGaps) (hBI : D.BoundaryIntegrable)
    {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) {z : ℝ × ℝ} (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) :
    shapeFunction μ ν z ≤ shapeLinear μ ν s z :=
  (D.shapeFunction_bounds hD hBI hs hz1 hz2).2

/-- Global linear growth `|𝔣(z)| ≤ C (z_1 + z_2)` on `[0, ∞)^2` (`eq:point-source-shape-growth`). -/
theorem exists_shapeFunction_linear_bound (hD : D.MonotoneOnGaps) (hBI : D.BoundaryIntegrable)
    (hJ : (stationaryTiltDomain μ ν).Nonempty) :
    ∃ C > 0, ∀ z : ℝ × ℝ, 0 ≤ z.1 → 0 ≤ z.2 →
      |shapeFunction μ ν z| ≤ C * (z.1 + z.2) := by
  obtain ⟨s₀, hs₀⟩ := hJ
  let M : ℝ := max (max |∫ u, D.rewardA u ∂𝒰| |∫ u, D.rewardB u ∂𝒰|)
    (max |deriv (cgf id μ) s₀| |deriv (cgf id ν) (-s₀)|) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ max (max |∫ u, D.rewardA u ∂𝒰| |∫ u, D.rewardB u ∂𝒰|)
      (max |deriv (cgf id μ) s₀| |deriv (cgf id ν) (-s₀)|) := by positivity
    linarith
  refine ⟨M, hM_pos, fun z hz1 hz2 => ?_⟩
  obtain ⟨hlo, hhi⟩ := D.shapeFunction_bounds hD hBI hs₀ hz1 hz2
  have h1 : |∫ u, D.rewardA u ∂𝒰| ≤ M := by
    have h0 : |∫ u, D.rewardA u ∂𝒰| ≤ max (max |∫ u, D.rewardA u ∂𝒰| |∫ u, D.rewardB u ∂𝒰|)
        (max |deriv (cgf id μ) s₀| |deriv (cgf id ν) (-s₀)|) :=
      (le_max_left _ _).trans (le_max_left _ _)
    dsimp [M]; linarith
  have h2 : |∫ u, D.rewardB u ∂𝒰| ≤ M := by
    have h0 : |∫ u, D.rewardB u ∂𝒰| ≤ max (max |∫ u, D.rewardA u ∂𝒰| |∫ u, D.rewardB u ∂𝒰|)
        (max |deriv (cgf id μ) s₀| |deriv (cgf id ν) (-s₀)|) :=
      (le_max_right _ _).trans (le_max_left _ _)
    dsimp [M]; linarith
  have h3 : |deriv (cgf id μ) s₀| ≤ M := by
    have h0 : |deriv (cgf id μ) s₀| ≤ max (max |∫ u, D.rewardA u ∂𝒰| |∫ u, D.rewardB u ∂𝒰|)
        (max |deriv (cgf id μ) s₀| |deriv (cgf id ν) (-s₀)|) :=
      (le_max_left _ _).trans (le_max_right _ _)
    dsimp [M]; linarith
  have h4 : |deriv (cgf id ν) (-s₀)| ≤ M := by
    have h0 : |deriv (cgf id ν) (-s₀)| ≤ max (max |∫ u, D.rewardA u ∂𝒰| |∫ u, D.rewardB u ∂𝒰|)
        (max |deriv (cgf id μ) s₀| |deriv (cgf id ν) (-s₀)|) :=
      (le_max_right _ _).trans (le_max_right _ _)
    dsimp [M]; linarith
  rw [abs_le]
  constructor
  · have ha : -M ≤ ∫ u, D.rewardA u ∂𝒰 := (abs_le.mp h1).1
    have hb : -M ≤ ∫ u, D.rewardB u ∂𝒰 := (abs_le.mp h2).1
    nlinarith [mul_le_mul_of_nonneg_left ha hz1, mul_le_mul_of_nonneg_left hb hz2]
  · have ha : deriv (cgf id μ) s₀ ≤ M := (abs_le.mp h3).2
    have hb : deriv (cgf id ν) (-s₀) ≤ M := (abs_le.mp h4).2
    unfold shapeLinear at hhi
    nlinarith [mul_le_mul_of_nonneg_left ha hz1, mul_le_mul_of_nonneg_left hb hz2]

/-- Positive homogeneity of `𝔣` on `[0, ∞)^2` (`bf:lem:shape` (i)). -/
theorem shapeFunction_smul (hD : D.MonotoneOnGaps) (hBI : D.BoundaryIntegrable)
    (hJ : (stationaryTiltDomain μ ν).Nonempty)
    {t : ℝ} (ht : 0 ≤ t) {z : ℝ × ℝ} (hz1 : 0 ≤ z.1) (hz2 : 0 ≤ z.2) :
    shapeFunction μ ν (t * z.1, t * z.2) = t * shapeFunction μ ν z := by
  obtain ⟨s₀, hs₀⟩ := hJ
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [zero_mul]
    have hset : ((fun s => shapeLinear μ ν s (0, 0)) '' stationaryTiltDomain μ ν) = {0} := by
      ext y
      simp only [mem_image, mem_singleton_iff, shapeLinear, zero_mul, add_zero]
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨s₀, hs₀, h.symm⟩⟩
    rw [shapeFunction, hset, csInf_singleton]
  · obtain ⟨hbdd, _⟩ := D.bddBelow_shapeLinear hD hBI hz1 hz2
    obtain ⟨hbdd', _⟩ := D.bddBelow_shapeLinear hD hBI (z := (t * z.1, t * z.2))
      (mul_nonneg ht_pos.le hz1) (mul_nonneg ht_pos.le hz2)
    have hne : ((fun s => shapeLinear μ ν s z) '' stationaryTiltDomain μ ν).Nonempty :=
      ⟨shapeLinear μ ν s₀ z, s₀, hs₀, rfl⟩
    have hne' : ((fun s => shapeLinear μ ν s (t * z.1, t * z.2)) '' stationaryTiltDomain μ ν).Nonempty :=
      ⟨shapeLinear μ ν s₀ (t * z.1, t * z.2), s₀, hs₀, rfl⟩
    have hlin (s : ℝ) : shapeLinear μ ν s (t * z.1, t * z.2) = t * shapeLinear μ ν s z := by
      unfold shapeLinear; ring
    apply le_antisymm
    · rw [← div_le_iff₀' ht_pos]
      refine le_csInf hne ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [div_le_iff₀' ht_pos, ← hlin s]
      exact csInf_le hbdd' ⟨s, hs, rfl⟩
    · refine le_csInf hne' ?_
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      rw [hlin s]
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨s, hs, rfl⟩) ht_pos.le

/-- Concavity of `𝔣` on `[0, ∞)^2` (`bf:lem:shape` (i)). -/
theorem concaveOn_shapeFunction (hD : D.MonotoneOnGaps) (hBI : D.BoundaryIntegrable)
    (hJ : (stationaryTiltDomain μ ν).Nonempty) :
    ConcaveOn ℝ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2} (shapeFunction μ ν) := by
  refine ⟨?_, ?_⟩
  · intro z hz w hw a b ha hb _
    exact ⟨add_nonneg (mul_nonneg ha hz.1) (mul_nonneg hb hw.1),
      add_nonneg (mul_nonneg ha hz.2) (mul_nonneg hb hw.2)⟩
  · intro z hz w hw a b ha hb _
    obtain ⟨s₀, hs₀⟩ := hJ
    have hne : ((fun s => shapeLinear μ ν s (a • z + b • w)) '' stationaryTiltDomain μ ν).Nonempty :=
      ⟨shapeLinear μ ν s₀ (a • z + b • w), s₀, hs₀, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨s, hs, rfl⟩
    have hlin : shapeLinear μ ν s (a • z + b • w) =
        a * shapeLinear μ ν s z + b * shapeLinear μ ν s w := by
      simp only [shapeLinear, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    simp only [smul_eq_mul]
    rw [hlin]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (D.shapeFunction_le_shapeLinear hD hBI hs hz.1 hz.2) ha)
      (mul_le_mul_of_nonneg_left (D.shapeFunction_le_shapeLinear hD hBI hs hw.1 hw.2) hb)

/-! ### 3. Characteristic tilt minimizer and `C²` regularity (`eq:fraks`, `bf:lem:shape` (i)) -/

/-- Properties of the unique characteristic tilt `s(z)` on `characteristicSector μ ν` (`eq:fraks`). -/
theorem characteristicTilt_spec
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps)
    {z : ℝ × ℝ} (hz : z ∈ characteristicSector μ ν) :
    characteristicTilt μ ν z ∈ stationaryTiltDomain μ ν ∧
      characteristicRatio μ ν (characteristicTilt μ ν z) = z.1 / z.2 ∧
      realImbalance μ ν (characteristicTilt μ ν z) z = 0 ∧
      ∀ s ∈ stationaryTiltDomain μ ν,
        characteristicRatio μ ν s = z.1 / z.2 → s = characteristicTilt μ ν z := by
  have hanti := D.strictAntiOn_characteristicRatio hnμ hnν hAPC
  obtain ⟨hz1, hz2, s₁, hs₁, hχs₁⟩ := hz
  have hmem : characteristicTilt μ ν z ∈ stationaryTiltDomain μ ν :=
    Function.invFunOn_mem (f := characteristicRatio μ ν) ⟨s₁, hs₁, hχs₁⟩
  have hratio : characteristicRatio μ ν (characteristicTilt μ ν z) = z.1 / z.2 :=
    Function.invFunOn_eq (f := characteristicRatio μ ν) ⟨s₁, hs₁, hχs₁⟩
  have hΔ : realImbalance μ ν (characteristicTilt μ ν z) z = 0 := by
    rw [realImbalance_eq_mul_sub_ratio hnμ hmem z, hratio]
    have hmul : z.2 * (z.1 / z.2) = z.1 := mul_div_cancel₀ _ hz2.ne'
    rw [hmul, sub_self, mul_zero]
  refine ⟨hmem, hratio, hΔ, fun s hs hχ => hanti.injOn hs hmem (hχ.trans hratio.symm)⟩

/-- Unique minimization identity `𝔣(z) = ℓ_{s(z)}(z)` on `characteristicSector μ ν` (`eq:fraks`). -/
theorem shapeFunction_eq_shapeLinear_characteristicTilt
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps)
    {z : ℝ × ℝ} (hz : z ∈ characteristicSector μ ν) :
    shapeFunction μ ν z = shapeLinear μ ν (characteristicTilt μ ν z) z ∧
      ∀ s ∈ stationaryTiltDomain μ ν,
        shapeLinear μ ν (characteristicTilt μ ν z) z ≤ shapeLinear μ ν s z := by
  have hanti := D.strictAntiOn_characteristicRatio hnμ hnν hAPC
  obtain ⟨hs_mem, hs_ratio, _, _⟩ := D.characteristicTilt_spec hnμ hnν hAPC hz
  let s₀ := characteristicTilt μ ν z
  have hz2 : 0 < z.2 := hz.2.1
  have hmin : ∀ s ∈ stationaryTiltDomain μ ν, shapeLinear μ ν s₀ z ≤ shapeLinear μ ν s z := by
    intro s hs
    have hconv := convex_stationaryTiltDomain μ ν
    rcases lt_trichotomy s s₀ with hlt | rfl | hgt
    · have hseg : Icc s s₀ ⊆ stationaryTiltDomain μ ν := hconv.ordConnected.out hs hs_mem
      have hanti_seg : AntitoneOn (fun r => shapeLinear μ ν r z) (Icc s s₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc s s₀)
          (fun r hr => (hasDerivAt_shapeLinear (hseg hr) z).continuousAt.continuousWithinAt)
          (fun r hr => (hasDerivAt_shapeLinear (hseg (interior_subset hr)) z).differentiableAt.differentiableWithinAt)
          (fun r hr => ?_)
        have hr_mem : r ∈ stationaryTiltDomain μ ν := hseg (interior_subset hr)
        rw [(hasDerivAt_shapeLinear hr_mem z).deriv, realImbalance_eq_mul_sub_ratio hnμ hr_mem z]
        have hr_lt : r < s₀ := (interior_Icc (a := s) (b := s₀) ▸ hr).2
        have hχ_gt : z.1 / z.2 < characteristicRatio μ ν r := by
          rw [← hs_ratio]; exact hanti hr_mem hs_mem hr_lt
        have hvx_pos : 0 < iteratedDeriv 2 (cgf id μ) r :=
          iteratedDeriv_two_cgf_pos_of_nonDirac hnμ
            (mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hr_mem).1
        have hsub_neg : z.1 - z.2 * characteristicRatio μ ν r < 0 := by
          have := (div_lt_iff₀ hz2).mp hχ_gt
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos hvx_pos.le hsub_neg.le
      exact hanti_seg ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    · exact le_rfl
    · have hseg : Icc s₀ s ⊆ stationaryTiltDomain μ ν := hconv.ordConnected.out hs_mem hs
      have hmono_seg : MonotoneOn (fun r => shapeLinear μ ν r z) (Icc s₀ s) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s)
          (fun r hr => (hasDerivAt_shapeLinear (hseg hr) z).continuousAt.continuousWithinAt)
          (fun r hr => (hasDerivAt_shapeLinear (hseg (interior_subset hr)) z).differentiableAt.differentiableWithinAt)
          (fun r hr => ?_)
        have hr_mem : r ∈ stationaryTiltDomain μ ν := hseg (interior_subset hr)
        rw [(hasDerivAt_shapeLinear hr_mem z).deriv, realImbalance_eq_mul_sub_ratio hnμ hr_mem z]
        have hr_gt : s₀ < r := (interior_Icc (a := s₀) (b := s) ▸ hr).1
        have hχ_lt : characteristicRatio μ ν r < z.1 / z.2 := by
          rw [← hs_ratio]; exact hanti hs_mem hr_mem hr_gt
        have hvx_pos : 0 < iteratedDeriv 2 (cgf id μ) r :=
          iteratedDeriv_two_cgf_pos_of_nonDirac hnμ
            (mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hr_mem).1
        have hsub_pos : 0 < z.1 - z.2 * characteristicRatio μ ν r := by
          have := (lt_div_iff₀ hz2).mp hχ_lt
          linarith
        exact mul_nonneg hvx_pos.le hsub_pos.le
      exact hmono_seg ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
  have hne : ((fun s => shapeLinear μ ν s z) '' stationaryTiltDomain μ ν).Nonempty :=
    ⟨shapeLinear μ ν s₀ z, s₀, hs_mem, rfl⟩
  have hbdd : BddBelow ((fun s => shapeLinear μ ν s z) '' stationaryTiltDomain μ ν) :=
    ⟨shapeLinear μ ν s₀ z, by rintro _ ⟨s, hs, rfl⟩; exact hmin s hs⟩
  refine ⟨le_antisymm (csInf_le hbdd ⟨s₀, hs_mem, rfl⟩) (le_csInf hne ?_), hmin⟩
  rintro _ ⟨s, hs, rfl⟩
  exact hmin s hs

omit [IsProbabilityMeasure ν] in
private theorem contDiffAt_characteristicRatio
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (characteristicRatio μ ν) s := by
  obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  have hμ2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (iteratedDeriv 2 (cgf id μ)) s :=
    (analyticOnNhd_iteratedDeriv_cgf id μ 2 s hsμ).contDiffAt
  have hν2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun r => iteratedDeriv 2 (cgf id ν) (-r)) s :=
    ((analyticOnNhd_iteratedDeriv_cgf id ν 2 (-s) hsν).contDiffAt).comp s contDiffAt_id.neg
  have hvx : iteratedDeriv 2 (cgf id μ) s ≠ 0 :=
    (iteratedDeriv_two_cgf_pos_of_nonDirac hnμ hsμ).ne'
  exact hν2.div hμ2 hvx

/-- The inverse characteristic ratio `χ⁻¹` is `C^∞` on `χ(𝒥)`, and `χ(𝒥)` is open. -/
theorem isOpen_image_characteristicRatio_and_contDiffAt_inv
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps) :
    IsOpen (characteristicRatio μ ν '' stationaryTiltDomain μ ν) ∧
      ∀ s ∈ stationaryTiltDomain μ ν,
        ContDiffAt ℝ (⊤ : WithTop ℕ∞)
          (Function.invFunOn (characteristicRatio μ ν) (stationaryTiltDomain μ ν))
          (characteristicRatio μ ν s) := by
  have hanti := D.strictAntiOn_characteristicRatio hnμ hnν hAPC
  have hlocal : ∀ s ∈ stationaryTiltDomain μ ν,
      characteristicRatio μ ν '' stationaryTiltDomain μ ν ∈ 𝓝 (characteristicRatio μ ν s) ∧
        ContDiffAt ℝ (⊤ : WithTop ℕ∞)
          (Function.invFunOn (characteristicRatio μ ν) (stationaryTiltDomain μ ν))
          (characteristicRatio μ ν s) := by
    intro s hs
    have hcd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (characteristicRatio μ ν) s :=
      contDiffAt_characteristicRatio hnμ hs
    obtain ⟨hd, _⟩ := hasDerivAt_characteristicRatio hnμ hnν hs
    have hd_neg : deriv (characteristicRatio μ ν) s < 0 :=
      D.deriv_characteristicRatio_neg hnμ hnν hAPC hs
    let c : ℝ := deriv (characteristicRatio μ ν) s
    have hc_ne : c ≠ 0 := hd_neg.ne
    have hd' : HasDerivAt (characteristicRatio μ ν) c s := by
      simpa [c, hd.deriv] using hd
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc_ne)
    have hfd : HasFDerivAt (characteristicRatio μ ν) (e : ℝ →L[ℝ] ℝ) s := by
      convert hd'.hasFDerivAt using 1
      ext
      simp [e, smul_eq_mul]
    have htop_ne : ((⊤ : WithTop ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
    let g : ℝ → ℝ := hcd.localInverse hfd htop_ne
    have hg_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) g (characteristicRatio μ ν s) :=
      hcd.to_localInverse hfd htop_ne
    have hstrict := hcd.hasStrictFDerivAt' hfd htop_ne
    have hright : ∀ᶠ y in 𝓝 (characteristicRatio μ ν s), characteristicRatio μ ν (g y) = y :=
      hstrict.eventually_right_inverse
    have hg_mem : ∀ᶠ y in 𝓝 (characteristicRatio μ ν s), g y ∈ stationaryTiltDomain μ ν := by
      have hcont_g : ContinuousAt g (characteristicRatio μ ν s) := hg_cd.continuousAt
      have hgs : g (characteristicRatio μ ν s) = s := hcd.localInverse_apply_image hfd htop_ne
      have hnhds : stationaryTiltDomain μ ν ∈ 𝓝 (g (characteristicRatio μ ν s)) := by
        rw [hgs]; exact isOpen_interior.mem_nhds hs
      exact hcont_g.preimage_mem_nhds hnhds
    have hnhds_img : characteristicRatio μ ν '' stationaryTiltDomain μ ν ∈
        𝓝 (characteristicRatio μ ν s) := by
      filter_upwards [hright, hg_mem] with y hy hgy
      exact ⟨g y, hgy, hy⟩
    have heq_loc :
        Function.invFunOn (characteristicRatio μ ν) (stationaryTiltDomain μ ν) =ᶠ[𝓝 (characteristicRatio μ ν s)] g := by
      filter_upwards [hright, hg_mem] with y hy hgy
      have hmem_inv : Function.invFunOn (characteristicRatio μ ν) (stationaryTiltDomain μ ν) y ∈
          stationaryTiltDomain μ ν :=
        Function.invFunOn_mem (f := characteristicRatio μ ν) ⟨g y, hgy, hy⟩
      have heq_inv : characteristicRatio μ ν
          (Function.invFunOn (characteristicRatio μ ν) (stationaryTiltDomain μ ν) y) = y :=
        Function.invFunOn_eq (f := characteristicRatio μ ν) ⟨g y, hgy, hy⟩
      exact hanti.injOn hmem_inv hgy (heq_inv.trans hy.symm)
    exact ⟨hnhds_img, hg_cd.congr_of_eventuallyEq heq_loc⟩
  refine ⟨isOpen_iff_mem_nhds.mpr ?_, fun s hs => (hlocal s hs).2⟩
  rintro y ⟨s, hs, rfl⟩
  exact (hlocal s hs).1

/-- `bf:lem:shape` (i): `shapeFunction μ ν` is twice continuously differentiable (`ContDiffOn ℝ 2`,
in fact smooth) on `characteristicSector μ ν`. -/
theorem contDiffOn_shapeFunction
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps) :
    ContDiffOn ℝ 2 (shapeFunction μ ν) (characteristicSector μ ν) := by
  obtain ⟨himg_open, hinv_cd⟩ :=
    D.isOpen_image_characteristicRatio_and_contDiffAt_inv hnμ hnν hAPC
  have hsec_open : IsOpen (characteristicSector μ ν) := by
    have h1 : IsOpen {z : ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {z : ℝ × ℝ | 0 < z.2} := isOpen_lt continuous_const continuous_snd
    have h3 : IsOpen {z : ℝ × ℝ | 0 < z.2 ∧ z.1 / z.2 ∈ characteristicRatio μ ν '' stationaryTiltDomain μ ν} := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      have hdiv_cont : ContinuousAt (fun w : ℝ × ℝ => w.1 / w.2) z :=
        continuousAt_fst.div continuousAt_snd hz.1.ne'
      filter_upwards [h2.mem_nhds hz.1, hdiv_cont.preimage_mem_nhds (himg_open.mem_nhds hz.2)]
        with w hw1 hw2
      exact ⟨hw1, hw2⟩
    simpa [characteristicSector, Set.ofPred_and] using h1.inter h3
  intro z hz
  refine (ContDiffAt.contDiffWithinAt ?_)
  have hcd_top : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (shapeFunction μ ν) z := by
    obtain ⟨hs_mem, hs_ratio, _, _⟩ := D.characteristicTilt_spec hnμ hnν hAPC hz
    let s₀ := characteristicTilt μ ν z
    have hdiv_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun w : ℝ × ℝ => w.1 / w.2) z :=
      contDiffAt_fst.div contDiffAt_snd hz.2.1.ne'
    have hinv_at : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
        (Function.invFunOn (characteristicRatio μ ν) (stationaryTiltDomain μ ν)) (z.1 / z.2) := by
      rw [← hs_ratio]; exact hinv_cd s₀ hs_mem
    have hs_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (characteristicTilt μ ν) z :=
      hinv_at.comp z hdiv_cd
    obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs_mem
    have hKμ'_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (deriv (cgf id μ)) (characteristicTilt μ ν z) := by
      have h1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (iteratedDeriv 1 (cgf id μ)) s₀ :=
        (analyticOnNhd_iteratedDeriv_cgf id μ 1 s₀ hsμ).contDiffAt
      simpa only [iteratedDeriv_one] using h1
    have hKν'_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun r => deriv (cgf id ν) (-r))
        (characteristicTilt μ ν z) := by
      have h1 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (iteratedDeriv 1 (cgf id ν)) (-s₀) :=
        (analyticOnNhd_iteratedDeriv_cgf id ν 1 (-s₀) hsν).contDiffAt
      have h2 : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (deriv (cgf id ν)) (-s₀) := by
        simpa only [iteratedDeriv_one] using h1
      exact h2.comp s₀ contDiffAt_id.neg
    have hlin_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
        (fun w : ℝ × ℝ => shapeLinear μ ν (characteristicTilt μ ν w) w) z :=
      (contDiffAt_fst.mul (hKμ'_cd.comp z hs_cd)).add
        (contDiffAt_snd.mul (hKν'_cd.comp z hs_cd))
    have heq_loc : shapeFunction μ ν =ᶠ[𝓝 z]
        fun w : ℝ × ℝ => shapeLinear μ ν (characteristicTilt μ ν w) w := by
      filter_upwards [hsec_open.mem_nhds hz] with w hw
      exact (D.shapeFunction_eq_shapeLinear_characteristicTilt hnμ hnν hAPC hw).1
    exact hlin_cd.congr_of_eventuallyEq heq_loc
  exact hcd_top.of_le (by simp)

/-! ### 4. Quadratic tangent-plane estimates (`bf:lem:shape` (ii)-(iii), `bf:eq:plane`,
`bf:eq:window-plane`) and local Lipschitz continuity -/

/-- `bf:lem:shape` (ii) (`bf:eq:plane`): for any compact `J₁ ⊂ 𝒥` and `0 < a < b`, there exists
`C > 0` such that for all `L > 0`, `s ∈ J₁`, and `d, w ∈ (0, ∞)^2` with `Δ_s(d) = 0` and
`a L ≤ d.1 + d.2 ≤ b L`, `a L ≤ w.1 + w.2 ≤ b L`,
`0 ≤ ℓ_s(w) - 𝔣(w) ≤ C * |w - d|_1^2 / L`. Notice `w` need not lie in `characteristicSector μ ν`. -/
theorem exists_shape_tangent_plane_bound
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps)
    (hBI : D.BoundaryIntegrable)
    {J₁ : Set ℝ} (hJ₁_comp : IsCompact J₁) (hJ₁_sub : J₁ ⊆ stationaryTiltDomain μ ν)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∀ {L s : ℝ}, 0 < L → s ∈ J₁ →
      ∀ {d w : ℝ × ℝ}, 0 < d.1 → 0 < d.2 → 0 < w.1 → 0 < w.2 →
        realImbalance μ ν s d = 0 →
        a * L ≤ d.1 + d.2 → d.1 + d.2 ≤ b * L →
        a * L ≤ w.1 + w.2 → w.1 + w.2 ≤ b * L →
        0 ≤ shapeLinear μ ν s w - shapeFunction μ ν w ∧
          shapeLinear μ ν s w - shapeFunction μ ν w ≤
            C * (l1Norm (w.1 - d.1, w.2 - d.2)) ^ 2 / L := by
  rcases J₁.eq_empty_or_nonempty with rfl | hJ₁_ne
  · exact ⟨1, zero_lt_one, fun _ hs => False.elim hs⟩
  obtain ⟨s_lo, s_hi, δ, hlo_hi, hδ, hJ₁_Icc, hmargin⟩ :=
    exists_Icc_margin_of_compact_stationaryTiltDomain hJ₁_comp hJ₁_ne hJ₁_sub
  let J' : Set ℝ := Icc (s_lo - δ) (s_hi + δ)
  have hJ'_sub : J' ⊆ stationaryTiltDomain μ ν := fun r hr =>
    hmargin ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hJ₁_in_J' : Icc s_lo s_hi ⊆ J' := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hJ'_ne : J'.Nonempty := ⟨s_lo, by linarith, by linarith⟩
  have hD : D.MonotoneOnGaps := hAPC.convexOnGaps.monotoneOnGaps
  have hJ_ne : (stationaryTiltDomain μ ν).Nonempty := ⟨s_lo, hJ'_sub (hJ₁_in_J' ⟨le_rfl, hlo_hi⟩)⟩
  obtain ⟨Cf, hCf_pos, hCf⟩ := D.exists_shapeFunction_linear_bound hD hBI hJ_ne
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  -- Uniform bounds on `K_μ', K_ν', χ, |χ'|, K_μ''', K_ν'''` over the compact interval `J'`.
  have hcont_Kμ1 : ContinuousOn (deriv (cgf id μ)) J' := fun r hr => by
    have h := (analyticOnNhd_iteratedDeriv_cgf id μ 1 r
      (mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ'_sub hr)).1).continuousAt
    have h' : ContinuousAt (deriv (cgf id μ)) r := by simpa only [iteratedDeriv_one] using h
    exact h'.continuousWithinAt
  have hcont_Kν1 : ContinuousOn (fun r => deriv (cgf id ν) (-r)) J' := fun r hr => by
    have h := (analyticOnNhd_iteratedDeriv_cgf id ν 1 (-r)
      (mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ'_sub hr)).2).continuousAt
    have h' : ContinuousAt (deriv (cgf id ν)) (-r) := by simpa only [iteratedDeriv_one] using h
    exact (h'.comp continuous_neg.continuousAt).continuousWithinAt
  obtain ⟨M1μ, hM1μ⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Kμ1
  obtain ⟨M1ν, hM1ν⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Kν1
  let M1 : ℝ := max (max M1μ M1ν) 0
  have hM1_nn : 0 ≤ M1 := le_max_right _ _
  have hlin_bd : ∀ r ∈ J', ∀ w : ℝ × ℝ, 0 ≤ w.1 → 0 ≤ w.2 →
      |shapeLinear μ ν r w| ≤ M1 * (w.1 + w.2) := by
    intro r hr w hw1 hw2
    have h1a : |deriv (cgf id μ) r| ≤ M1μ := by simpa [Real.norm_eq_abs] using hM1μ r hr
    have h2a : |deriv (cgf id ν) (-r)| ≤ M1ν := by simpa [Real.norm_eq_abs] using hM1ν r hr
    have h1 : |deriv (cgf id μ) r| ≤ M1 := h1a.trans ((le_max_left _ _).trans (le_max_left _ _))
    have h2 : |deriv (cgf id ν) (-r)| ≤ M1 := h2a.trans ((le_max_right _ _).trans (le_max_left _ _))
    unfold shapeLinear
    calc
      |w.1 * deriv (cgf id μ) r + w.2 * deriv (cgf id ν) (-r)|
          ≤ |w.1 * deriv (cgf id μ) r| + |w.2 * deriv (cgf id ν) (-r)| := abs_add_le _ _
      _ = w.1 * |deriv (cgf id μ) r| + w.2 * |deriv (cgf id ν) (-r)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw2]
      _ ≤ w.1 * M1 + w.2 * M1 := add_le_add (mul_le_mul_of_nonneg_left h1 hw1)
            (mul_le_mul_of_nonneg_left h2 hw2)
      _ = M1 * (w.1 + w.2) := by ring
  -- Positive lower bound on `-χ' r` and upper bound on `|K_μ'''|, |K_ν'''|` on `J'`.
  let negChiDeriv : ℝ → ℝ := fun r =>
    characteristicRatio μ ν r *
      (iteratedDeriv 3 (cgf id μ) r / iteratedDeriv 2 (cgf id μ) r +
        iteratedDeriv 3 (cgf id ν) (-r) / iteratedDeriv 2 (cgf id ν) (-r))
  have hnegChi_eq : ∀ r ∈ J', deriv (characteristicRatio μ ν) r = -negChiDeriv r := fun r hr => by
    have hd := (hasDerivAt_characteristicRatio hnμ hnν (hJ'_sub hr)).1.deriv
    simpa [negChiDeriv, neg_mul] using hd
  have hcont_negChi : ContinuousOn negChiDeriv J' := fun r hr => by
    obtain ⟨hrμ, hrν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ'_sub hr)
    have hcχ : ContinuousAt (characteristicRatio μ ν) r :=
      (hasDerivAt_characteristicRatio hnμ hnν (hJ'_sub hr)).1.continuousAt
    have hcμ3 : ContinuousAt (iteratedDeriv 3 (cgf id μ)) r :=
      (analyticOnNhd_iteratedDeriv_cgf id μ 3 r hrμ).continuousAt
    have hcμ2 : ContinuousAt (iteratedDeriv 2 (cgf id μ)) r :=
      (analyticOnNhd_iteratedDeriv_cgf id μ 2 r hrμ).continuousAt
    have hcν3 : ContinuousAt (fun t => iteratedDeriv 3 (cgf id ν) (-t)) r :=
      (analyticOnNhd_iteratedDeriv_cgf id ν 3 (-r) hrν).continuousAt.comp continuous_neg.continuousAt
    have hcν2 : ContinuousAt (fun t => iteratedDeriv 2 (cgf id ν) (-t)) r :=
      (analyticOnNhd_iteratedDeriv_cgf id ν 2 (-r) hrν).continuousAt.comp continuous_neg.continuousAt
    have hvx : iteratedDeriv 2 (cgf id μ) r ≠ 0 :=
      (iteratedDeriv_two_cgf_pos_of_nonDirac hnμ hrμ).ne'
    have hvy : iteratedDeriv 2 (cgf id ν) (-r) ≠ 0 :=
      (iteratedDeriv_two_cgf_pos_of_nonDirac hnν hrν).ne'
    exact (hcχ.mul ((hcμ3.div hcμ2 hvx).add (hcν3.div hcν2 hvy))).continuousWithinAt
  obtain ⟨r_min, hr_min_mem, hr_min⟩ := isCompact_Icc.exists_isMinOn hJ'_ne hcont_negChi
  let mχ : ℝ := negChiDeriv r_min
  have hmχ_pos : 0 < mχ := by
    have hneg := D.deriv_characteristicRatio_neg hnμ hnν hAPC (hJ'_sub hr_min_mem)
    rw [hnegChi_eq r_min hr_min_mem] at hneg
    linarith
  have hmχ_le : ∀ r ∈ J', mχ ≤ negChiDeriv r := fun r hr => isMinOn_iff.mp hr_min r hr
  have hcont_Kμ3 : ContinuousOn (iteratedDeriv 3 (cgf id μ)) J' := fun r hr =>
    (analyticOnNhd_iteratedDeriv_cgf id μ 3 r
      (mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ'_sub hr)).1).continuousAt.continuousWithinAt
  have hcont_Kν3 : ContinuousOn (fun r => iteratedDeriv 3 (cgf id ν) (-r)) J' := fun r hr =>
    ((analyticOnNhd_iteratedDeriv_cgf id ν 3 (-r)
      (mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ'_sub hr)).2).continuousAt.comp
      continuous_neg.continuousAt).continuousWithinAt
  obtain ⟨M3μ, hM3μ⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Kμ3
  obtain ⟨M3ν, hM3ν⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Kν3
  let M3 : ℝ := max (max M3μ M3ν) 0
  have hM3_nn : 0 ≤ M3 := le_max_right _ _
  -- Bounds on `χ(J₁)` and strict interior margin inside `χ(J')`.
  have hanti := D.strictAntiOn_characteristicRatio hnμ hnν hAPC
  have hχ_lo_pos : 0 < characteristicRatio μ ν s_hi :=
    characteristicRatio_pos hnμ hnν (hJ'_sub (hJ₁_in_J' ⟨hlo_hi, le_rfl⟩))
  have hχ_hi_pos : 0 < characteristicRatio μ ν s_lo :=
    characteristicRatio_pos hnμ hnν (hJ'_sub (hJ₁_in_J' ⟨le_rfl, hlo_hi⟩))
  have hχ_left_gt : characteristicRatio μ ν s_lo < characteristicRatio μ ν (s_lo - δ) :=
    hanti (hJ'_sub ⟨le_rfl, by linarith⟩) (hJ'_sub (hJ₁_in_J' ⟨le_rfl, hlo_hi⟩)) (by linarith)
  have hχ_right_lt : characteristicRatio μ ν (s_hi + δ) < characteristicRatio μ ν s_hi :=
    hanti (hJ'_sub (hJ₁_in_J' ⟨hlo_hi, le_rfl⟩)) (hJ'_sub ⟨by linarith, le_rfl⟩) (by linarith)
  let ρ_gap : ℝ := min (characteristicRatio μ ν (s_lo - δ) - characteristicRatio μ ν s_lo)
    (characteristicRatio μ ν s_hi - characteristicRatio μ ν (s_hi + δ))
  have hρ_gap_pos : 0 < ρ_gap := lt_min (sub_pos.mpr hχ_left_gt) (sub_pos.mpr hχ_right_lt)
  let c_d : ℝ := a / (1 + characteristicRatio μ ν s_lo)
  have hc_d_pos : 0 < c_d := by dsimp [c_d]; positivity
  -- Choose `ε > 0` small enough that `|w - d|_1 ≤ ε L` implies `w.2 ≥ c_d L / 2` and `w.1 / w.2 ∈ χ(J')`.
  let C_rat : ℝ := 2 * b / (c_d ^ 2)
  have hC_rat_pos : 0 < C_rat := by dsimp [C_rat]; positivity
  let ε : ℝ := min (c_d / 2) (ρ_gap / (2 * C_rat))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  let C_far : ℝ := (M1 + Cf) * b / (ε ^ 2)
  let C_near : ℝ := M3 * b * (C_rat / mχ) ^ 2
  let C_out : ℝ := max C_far C_near + 1
  have hC_out_pos : 0 < C_out := by
    have : 0 ≤ max C_far C_near := le_trans (by dsimp [C_far]; positivity) (le_max_left _ _)
    linarith
  refine ⟨C_out, hC_out_pos, ?_⟩
  intro L s hL hs d w hd1 hd2 hw1 hw2 hΔd hd_lo hd_hi hw_lo hw_hi
  have hs_Icc : s ∈ Icc s_lo s_hi := hJ₁_Icc hs
  have hs_J' : s ∈ J' := hJ₁_in_J' hs_Icc
  have hs_J : s ∈ stationaryTiltDomain μ ν := hJ'_sub hs_J'
  have hnonneg : 0 ≤ shapeLinear μ ν s w - shapeFunction μ ν w :=
    sub_nonneg.mpr (D.shapeFunction_le_shapeLinear hD hBI hs_J hw1.le hw2.le)
  refine ⟨hnonneg, ?_⟩
  by_cases hfar : ε * L < l1Norm (w.1 - d.1, w.2 - d.2)
  · have hlin_w : shapeLinear μ ν s w ≤ M1 * (w.1 + w.2) :=
      (le_abs_self _).trans (hlin_bd s hs_J' w hw1.le hw2.le)
    have hf_w : -shapeFunction μ ν w ≤ Cf * (w.1 + w.2) :=
      (neg_le_abs _).trans (hCf w hw1.le hw2.le)
    have hdiff_le : shapeLinear μ ν s w - shapeFunction μ ν w ≤ (M1 + Cf) * b * L := by
      have h1 : shapeLinear μ ν s w - shapeFunction μ ν w ≤ (M1 + Cf) * (w.1 + w.2) := by linarith
      have h2 : (M1 + Cf) * (w.1 + w.2) ≤ (M1 + Cf) * (b * L) :=
        mul_le_mul_of_nonneg_left hw_hi (by positivity)
      linarith
    have hεL_sq : ε ^ 2 * L ^ 2 ≤ (l1Norm (w.1 - d.1, w.2 - d.2)) ^ 2 := by
      have h1 : (ε * L) ^ 2 ≤ (l1Norm (w.1 - d.1, w.2 - d.2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hfar.le 2
      linarith
    have hL_ratio : L ≤ (l1Norm (w.1 - d.1, w.2 - d.2)) ^ 2 / (ε ^ 2 * L) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc
      shapeLinear μ ν s w - shapeFunction μ ν w ≤ (M1 + Cf) * b * L := hdiff_le
      _ ≤ (M1 + Cf) * b * ((l1Norm (w.1 - d.1, w.2 - d.2)) ^ 2 / (ε ^ 2 * L)) :=
        mul_le_mul_of_nonneg_left hL_ratio (by positivity)
      _ = C_far * (l1Norm (w.1 - d.1, w.2 - d.2)) ^ 2 / L := by
        dsimp [C_far]; field_simp [hε_pos.ne', hL.ne']
      _ ≤ C_out * (l1Norm (w.1 - d.1, w.2 - d.2)) ^ 2 / L := by
        have hC : C_far ≤ C_out := by linarith [le_max_left C_far C_near]
        gcongr
  · have hnear : l1Norm (w.1 - d.1, w.2 - d.2) ≤ ε * L := not_lt.mp hfar
    -- Identify `d.1 / d.2 = χ(s)` and bound `d.2 ≥ c_d L`, `w.2 ≥ c_d L / 2`.
    have hd_ratio : d.1 / d.2 = characteristicRatio μ ν s := by
      rw [realImbalance_eq_mul_sub_ratio hnμ hs_J d] at hΔd
      have hvx : 0 < iteratedDeriv 2 (cgf id μ) s :=
        iteratedDeriv_two_cgf_pos_of_nonDirac hnμ
          (mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs_J).1
      have hsub : d.1 - d.2 * characteristicRatio μ ν s = 0 :=
        (mul_eq_zero.mp hΔd).resolve_left hvx.ne'
      rw [div_eq_iff hd2.ne']
      linarith
    have hχs_le : characteristicRatio μ ν s ≤ characteristicRatio μ ν s_lo :=
      hanti.antitoneOn (hJ'_sub (hJ₁_in_J' ⟨le_rfl, hlo_hi⟩)) hs_J hs_Icc.1
    have hχs_ge : characteristicRatio μ ν s_hi ≤ characteristicRatio μ ν s :=
      hanti.antitoneOn hs_J (hJ'_sub (hJ₁_in_J' ⟨hlo_hi, le_rfl⟩)) hs_Icc.2
    have hd2_ge : c_d * L ≤ d.2 := by
      have hd1_eq : d.1 = characteristicRatio μ ν s * d.2 := (div_eq_iff hd2.ne').mp hd_ratio
      have hsum : d.1 + d.2 ≤ d.2 * (1 + characteristicRatio μ ν s_lo) := by
        rw [hd1_eq]
        nlinarith [hd2, hχs_le]
      have h1 : a * L ≤ d.2 * (1 + characteristicRatio μ ν s_lo) := hd_lo.trans hsum
      have hpos : 0 < 1 + characteristicRatio μ ν s_lo := by positivity
      dsimp [c_d]
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      linarith
    have hw2_ge : (c_d / 2) * L ≤ w.2 := by
      have h2 : |w.2 - d.2| ≤ l1Norm (w.1 - d.1, w.2 - d.2) := by
        unfold l1Norm; linarith [abs_nonneg (w.1 - d.1)]
      have h3 : d.2 - w.2 ≤ ε * L := by linarith [(abs_le.mp (h2.trans hnear)).1]
      have hε_cd : ε ≤ c_d / 2 := min_le_left _ _
      nlinarith [hL]
    -- Bound `|w.1 / w.2 - d.1 / d.2| ≤ C_rat * |w - d|_1 / L`.
    have hrat_diff : |w.1 / w.2 - d.1 / d.2| ≤ C_rat * l1Norm (w.1 - d.1, w.2 - d.2) / L := by
      have hident : w.1 / w.2 - d.1 / d.2 = (d.2 * (w.1 - d.1) - d.1 * (w.2 - d.2)) / (w.2 * d.2) := by
        field_simp [hw2.ne', hd2.ne']; ring
      rw [hident, abs_div, abs_of_pos (mul_pos hw2 hd2)]
      have hnum : |d.2 * (w.1 - d.1) - d.1 * (w.2 - d.2)| ≤
          (b * L) * l1Norm (w.1 - d.1, w.2 - d.2) := by
        have hd1_le : d.1 ≤ b * L := by linarith
        have hd2_le : d.2 ≤ b * L := by linarith
        calc
          |d.2 * (w.1 - d.1) - d.1 * (w.2 - d.2)|
              ≤ |d.2 * (w.1 - d.1)| + |d.1 * (w.2 - d.2)| := abs_sub _ _
          _ = d.2 * |w.1 - d.1| + d.1 * |w.2 - d.2| := by
                rw [abs_mul, abs_mul, abs_of_pos hd2, abs_of_pos hd1]
          _ ≤ (b * L) * |w.1 - d.1| + (b * L) * |w.2 - d.2| :=
                add_le_add (mul_le_mul_of_nonneg_right hd2_le (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right hd1_le (abs_nonneg _))
          _ = (b * L) * l1Norm (w.1 - d.1, w.2 - d.2) := by unfold l1Norm; ring
      have hden : (c_d ^ 2 / 2) * L ^ 2 ≤ w.2 * d.2 := by
        have h1 : (c_d / 2 * L) * (c_d * L) ≤ w.2 * d.2 :=
          mul_le_mul hw2_ge hd2_ge (by positivity) hw2.le
        linarith
      calc
        |d.2 * (w.1 - d.1) - d.1 * (w.2 - d.2)| / (w.2 * d.2)
            ≤ ((b * L) * l1Norm (w.1 - d.1, w.2 - d.2)) / ((c_d ^ 2 / 2) * L ^ 2) :=
              div_le_div₀ (by unfold l1Norm; positivity) hnum (by positivity) hden
        _ = C_rat * l1Norm (w.1 - d.1, w.2 - d.2) / L := by
              dsimp [C_rat]; field_simp [hc_d_pos.ne', hL.ne']
    -- Show `w.1 / w.2 ∈ χ(J')`, so `w ∈ characteristicSector` and `s(w) ∈ J'`.
    have hw_in_χJ' : w.1 / w.2 ∈ characteristicRatio μ ν '' J' := by
      have hdiff_small : |w.1 / w.2 - characteristicRatio μ ν s| ≤ ρ_gap / 2 := by
        rw [← hd_ratio]
        calc
          |w.1 / w.2 - d.1 / d.2| ≤ C_rat * (ε * L) / L := by
            have := mul_le_mul_of_nonneg_left hnear hC_rat_pos.le
            exact hrat_diff.trans (div_le_div_of_nonneg_right this hL.le)
          _ = C_rat * ε := by field_simp [hL.ne']
          _ ≤ C_rat * (ρ_gap / (2 * C_rat)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hC_rat_pos.le
          _ = ρ_gap / 2 := by field_simp [hC_rat_pos.ne']
      have hlo_w : characteristicRatio μ ν (s_hi + δ) ≤ w.1 / w.2 := by
        have h1 : ρ_gap ≤ characteristicRatio μ ν s_hi - characteristicRatio μ ν (s_hi + δ) :=
          min_le_right _ _
        linarith [(abs_le.mp hdiff_small).1, hχs_ge]
      have hhi_w : w.1 / w.2 ≤ characteristicRatio μ ν (s_lo - δ) := by
        have h1 : ρ_gap ≤ characteristicRatio μ ν (s_lo - δ) - characteristicRatio μ ν s_lo :=
          min_le_left _ _
        linarith [(abs_le.mp hdiff_small).2, hχs_le]
      have hcont_χ : ContinuousOn (characteristicRatio μ ν) J' := fun r hr =>
        (hasDerivAt_characteristicRatio hnμ hnν (hJ'_sub hr)).1.continuousAt.continuousWithinAt
      exact intermediate_value_Icc' (by linarith : s_lo - δ ≤ s_hi + δ) hcont_χ ⟨hlo_w, hhi_w⟩
    obtain ⟨sw, hsw_J', hsw_eq⟩ := hw_in_χJ'
    have hw_sec : w ∈ characteristicSector μ ν := ⟨hw1, hw2, sw, hJ'_sub hsw_J', hsw_eq⟩
    have hsw_is_tilt : sw = characteristicTilt μ ν w :=
      (D.characteristicTilt_spec hnμ hnν hAPC hw_sec).2.2.2 sw (hJ'_sub hsw_J') hsw_eq
    have hΔw_zero : realImbalance μ ν sw w = 0 := by
      rw [hsw_is_tilt]; exact (D.characteristicTilt_spec hnμ hnν hAPC hw_sec).2.2.1
    have hfw_eq : shapeFunction μ ν w = shapeLinear μ ν sw w := by
      rw [hsw_is_tilt]; exact (D.shapeFunction_eq_shapeLinear_characteristicTilt hnμ hnν hAPC hw_sec).1
    -- Bound `|s - sw| ≤ |χ(sw) - χ(s)| / mχ` by MVT on `χ`.
    have hs_sw_bd : |s - sw| ≤ (C_rat / mχ) * l1Norm (w.1 - d.1, w.2 - d.2) / L := by
      have hchi_bd : mχ * |s - sw| ≤ |characteristicRatio μ ν sw - characteristicRatio μ ν s| := by
        rcases lt_trichotomy s sw with hlt | rfl | hgt
        · have hseg : Icc s sw ⊆ J' := (convex_Icc (s_lo - δ) (s_hi + δ)).ordConnected.out hs_J' hsw_J'
          obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope (characteristicRatio μ ν)
            (fun r => deriv (characteristicRatio μ ν) r) hlt
            (fun r hr => (hasDerivAt_characteristicRatio hnμ hnν (hJ'_sub (hseg hr))).1.continuousAt.continuousWithinAt)
            (fun r hr => by
              have hd := (hasDerivAt_characteristicRatio hnμ hnν (hJ'_sub (hseg (Ioo_subset_Icc_self hr)))).1
              simpa [hd.deriv] using hd)
          have hξ_J' : ξ ∈ J' := hseg (Ioo_subset_Icc_self hξ_mem)
          have hslope : characteristicRatio μ ν sw - characteristicRatio μ ν s =
              -negChiDeriv ξ * (sw - s) := by
            rw [← hnegChi_eq ξ hξ_J', hξ_slope]
            field_simp [(sub_pos.mpr hlt).ne']
          have h1 : |s - sw| = sw - s := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
          have h2 : |characteristicRatio μ ν sw - characteristicRatio μ ν s| =
              negChiDeriv ξ * (sw - s) := by
            rw [hslope, abs_mul, abs_neg, abs_of_pos (hmχ_pos.trans_le (hmχ_le ξ hξ_J')),
              abs_of_pos (sub_pos.mpr hlt)]
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_right (hmχ_le ξ hξ_J') (sub_pos.mpr hlt).le
        · simp
        · have hseg : Icc sw s ⊆ J' := (convex_Icc (s_lo - δ) (s_hi + δ)).ordConnected.out hsw_J' hs_J'
          obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope (characteristicRatio μ ν)
            (fun r => deriv (characteristicRatio μ ν) r) hgt
            (fun r hr => (hasDerivAt_characteristicRatio hnμ hnν (hJ'_sub (hseg hr))).1.continuousAt.continuousWithinAt)
            (fun r hr => by
              have hd := (hasDerivAt_characteristicRatio hnμ hnν (hJ'_sub (hseg (Ioo_subset_Icc_self hr)))).1
              simpa [hd.deriv] using hd)
          have hξ_J' : ξ ∈ J' := hseg (Ioo_subset_Icc_self hξ_mem)
          have hslope : characteristicRatio μ ν s - characteristicRatio μ ν sw =
              -negChiDeriv ξ * (s - sw) := by
            rw [← hnegChi_eq ξ hξ_J', hξ_slope]
            field_simp [(sub_pos.mpr hgt).ne']
          have h1 : |s - sw| = s - sw := abs_of_pos (sub_pos.mpr hgt)
          have h2 : |characteristicRatio μ ν sw - characteristicRatio μ ν s| =
              negChiDeriv ξ * (s - sw) := by
            rw [abs_sub_comm, hslope, abs_mul, abs_neg,
              abs_of_pos (hmχ_pos.trans_le (hmχ_le ξ hξ_J')), abs_of_pos (sub_pos.mpr hgt)]
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_right (hmχ_le ξ hξ_J') (sub_pos.mpr hgt).le
      have h1 : |s - sw| ≤ |w.1 / w.2 - d.1 / d.2| / mχ := by
        rw [le_div_iff₀ hmχ_pos, mul_comm, ← hsw_eq, hd_ratio]
        exact hchi_bd
      calc
        |s - sw| ≤ |w.1 / w.2 - d.1 / d.2| / mχ := h1
        _ ≤ (C_rat * l1Norm (w.1 - d.1, w.2 - d.2) / L) / mχ :=
          div_le_div_of_nonneg_right hrat_diff hmχ_pos.le
        _ = (C_rat / mχ) * l1Norm (w.1 - d.1, w.2 - d.2) / L := by ring
    -- Bound `|ℓ_s(w) - ℓ_{sw}(w)| ≤ M3 * b * L * |s - sw|^2` via two applications of MVT.
    have hΔ_lip : ∀ r ∈ J', |realImbalance μ ν r w| ≤ M3 * (b * L) * |r - sw| := by
      intro r hr
      have hderiv_bd : ∀ t ∈ J',
          |w.1 * iteratedDeriv 3 (cgf id μ) t + w.2 * iteratedDeriv 3 (cgf id ν) (-t)| ≤
            M3 * (b * L) := by
        intro t ht
        have h1a : |iteratedDeriv 3 (cgf id μ) t| ≤ M3μ := by simpa [Real.norm_eq_abs] using hM3μ t ht
        have h2a : |iteratedDeriv 3 (cgf id ν) (-t)| ≤ M3ν := by simpa [Real.norm_eq_abs] using hM3ν t ht
        have h1 : |iteratedDeriv 3 (cgf id μ) t| ≤ M3 := h1a.trans ((le_max_left _ _).trans (le_max_left _ _))
        have h2 : |iteratedDeriv 3 (cgf id ν) (-t)| ≤ M3 := h2a.trans ((le_max_right _ _).trans (le_max_left _ _))
        calc
          |w.1 * iteratedDeriv 3 (cgf id μ) t + w.2 * iteratedDeriv 3 (cgf id ν) (-t)|
              ≤ |w.1 * iteratedDeriv 3 (cgf id μ) t| + |w.2 * iteratedDeriv 3 (cgf id ν) (-t)| :=
                abs_add_le _ _
          _ = w.1 * |iteratedDeriv 3 (cgf id μ) t| + w.2 * |iteratedDeriv 3 (cgf id ν) (-t)| := by
                rw [abs_mul, abs_mul, abs_of_pos hw1, abs_of_pos hw2]
          _ ≤ w.1 * M3 + w.2 * M3 := add_le_add (mul_le_mul_of_nonneg_left h1 hw1.le)
                (mul_le_mul_of_nonneg_left h2 hw2.le)
          _ = M3 * (w.1 + w.2) := by ring
          _ ≤ M3 * (b * L) := mul_le_mul_of_nonneg_left hw_hi hM3_nn
      rcases lt_trichotomy r sw with hlt | rfl | hgt
      · have hseg : Icc r sw ⊆ J' := (convex_Icc (s_lo - δ) (s_hi + δ)).ordConnected.out hr hsw_J'
        obtain ⟨ζ, hζ_mem, hζ_slope⟩ := exists_hasDerivAt_eq_slope (fun t => realImbalance μ ν t w)
          (fun t => w.1 * iteratedDeriv 3 (cgf id μ) t + w.2 * iteratedDeriv 3 (cgf id ν) (-t)) hlt
          (fun t ht => (hasDerivAt_realImbalance (hJ'_sub (hseg ht)) w).continuousAt.continuousWithinAt)
          (fun t ht => hasDerivAt_realImbalance (hJ'_sub (hseg (Ioo_subset_Icc_self ht))) w)
        have hEq : realImbalance μ ν r w =
            -(w.1 * iteratedDeriv 3 (cgf id μ) ζ + w.2 * iteratedDeriv 3 (cgf id ν) (-ζ)) * (sw - r) := by
          rw [hζ_slope, hΔw_zero, zero_sub]
          field_simp [(sub_pos.mpr hlt).ne']
        rw [hEq, abs_mul, abs_neg, abs_of_pos (sub_pos.mpr hlt),
          show |r - sw| = sw - r by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]]
        exact mul_le_mul_of_nonneg_right (hderiv_bd ζ (hseg (Ioo_subset_Icc_self hζ_mem)))
          (sub_pos.mpr hlt).le
      · simp [hΔw_zero]
      · have hseg : Icc sw r ⊆ J' := (convex_Icc (s_lo - δ) (s_hi + δ)).ordConnected.out hsw_J' hr
        obtain ⟨ζ, hζ_mem, hζ_slope⟩ := exists_hasDerivAt_eq_slope (fun t => realImbalance μ ν t w)
          (fun t => w.1 * iteratedDeriv 3 (cgf id μ) t + w.2 * iteratedDeriv 3 (cgf id ν) (-t)) hgt
          (fun t ht => (hasDerivAt_realImbalance (hJ'_sub (hseg ht)) w).continuousAt.continuousWithinAt)
          (fun t ht => hasDerivAt_realImbalance (hJ'_sub (hseg (Ioo_subset_Icc_self ht))) w)
        have hEq : realImbalance μ ν r w =
            (w.1 * iteratedDeriv 3 (cgf id μ) ζ + w.2 * iteratedDeriv 3 (cgf id ν) (-ζ)) * (r - sw) := by
          rw [hζ_slope, hΔw_zero, sub_zero]
          field_simp [(sub_pos.mpr hgt).ne']
        rw [hEq, abs_mul, abs_of_pos (sub_pos.mpr hgt)]
        exact mul_le_mul_of_nonneg_right (hderiv_bd ζ (hseg (Ioo_subset_Icc_self hζ_mem)))
          (sub_pos.mpr hgt).le
    have hdiff_sq : shapeLinear μ ν s w - shapeLinear μ ν sw w ≤ M3 * (b * L) * |s - sw| ^ 2 := by
      rcases lt_trichotomy s sw with hlt | rfl | hgt
      · have hseg : Icc s sw ⊆ J' := (convex_Icc (s_lo - δ) (s_hi + δ)).ordConnected.out hs_J' hsw_J'
        obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope (fun r => shapeLinear μ ν r w)
          (fun r => realImbalance μ ν r w) hlt
          (fun r hr => (hasDerivAt_shapeLinear (hJ'_sub (hseg hr)) w).continuousAt.continuousWithinAt)
          (fun r hr => hasDerivAt_shapeLinear (hJ'_sub (hseg (Ioo_subset_Icc_self hr))) w)
        have hEq : shapeLinear μ ν s w - shapeLinear μ ν sw w =
            -realImbalance μ ν ξ w * (sw - s) := by
          rw [hξ_slope]; field_simp [(sub_pos.mpr hlt).ne']; ring
        have hξ_J' : ξ ∈ J' := hseg (Ioo_subset_Icc_self hξ_mem)
        have hξ_dist : |ξ - sw| ≤ |s - sw| := by
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hξ_mem.2),
            abs_sub_comm s sw, abs_of_pos (sub_pos.mpr hlt)]
          linarith [hξ_mem.1]
        have h1 : shapeLinear μ ν s w - shapeLinear μ ν sw w ≤
            |realImbalance μ ν ξ w| * |s - sw| := by
          rw [hEq, show |s - sw| = sw - s by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]]
          exact mul_le_mul_of_nonneg_right (neg_le_abs _) (sub_pos.mpr hlt).le
        have h2 : |realImbalance μ ν ξ w| ≤ M3 * (b * L) * |s - sw| :=
          (hΔ_lip ξ hξ_J').trans (mul_le_mul_of_nonneg_left hξ_dist (by positivity))
        calc
          shapeLinear μ ν s w - shapeLinear μ ν sw w ≤ |realImbalance μ ν ξ w| * |s - sw| := h1
          _ ≤ (M3 * (b * L) * |s - sw|) * |s - sw| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
          _ = M3 * (b * L) * |s - sw| ^ 2 := by ring
      · simp
      · have hseg : Icc sw s ⊆ J' := (convex_Icc (s_lo - δ) (s_hi + δ)).ordConnected.out hsw_J' hs_J'
        obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope (fun r => shapeLinear μ ν r w)
          (fun r => realImbalance μ ν r w) hgt
          (fun r hr => (hasDerivAt_shapeLinear (hJ'_sub (hseg hr)) w).continuousAt.continuousWithinAt)
          (fun r hr => hasDerivAt_shapeLinear (hJ'_sub (hseg (Ioo_subset_Icc_self hr))) w)
        have hEq : shapeLinear μ ν s w - shapeLinear μ ν sw w =
            realImbalance μ ν ξ w * (s - sw) := by
          rw [hξ_slope]; field_simp [(sub_pos.mpr hgt).ne']
        have hξ_J' : ξ ∈ J' := hseg (Ioo_subset_Icc_self hξ_mem)
        have hξ_dist : |ξ - sw| ≤ |s - sw| := by
          rw [abs_of_pos (sub_pos.mpr hξ_mem.1), abs_of_pos (sub_pos.mpr hgt)]
          linarith [hξ_mem.2]
        have h1 : shapeLinear μ ν s w - shapeLinear μ ν sw w ≤
            |realImbalance μ ν ξ w| * |s - sw| := by
          rw [hEq, show |s - sw| = s - sw by exact abs_of_pos (sub_pos.mpr hgt)]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (sub_pos.mpr hgt).le
        have h2 : |realImbalance μ ν ξ w| ≤ M3 * (b * L) * |s - sw| :=
          (hΔ_lip ξ hξ_J').trans (mul_le_mul_of_nonneg_left hξ_dist (by positivity))
        calc
          shapeLinear μ ν s w - shapeLinear μ ν sw w ≤ |realImbalance μ ν ξ w| * |s - sw| := h1
          _ ≤ (M3 * (b * L) * |s - sw|) * |s - sw| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
          _ = M3 * (b * L) * |s - sw| ^ 2 := by ring
    rw [hfw_eq]
    calc
      shapeLinear μ ν s w - shapeLinear μ ν sw w ≤ M3 * (b * L) * |s - sw| ^ 2 := hdiff_sq
      _ ≤ M3 * (b * L) * ((C_rat / mχ) * l1Norm (w.1 - d.1, w.2 - d.2) / L) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs_sw_bd 2) (by positivity)
      _ = C_near * (l1Norm (w.1 - d.1, w.2 - d.2)) ^ 2 / L := by
        dsimp [C_near]; field_simp [hL.ne']
      _ ≤ C_out * (l1Norm (w.1 - d.1, w.2 - d.2)) ^ 2 / L := by
        have hC : C_near ≤ C_out := by linarith [le_max_right C_far C_near]
        gcongr

/-- `bf:lem:shape` (iii) (`bf:eq:window-plane`): for any compact `J₁ ⊂ 𝒥`, there exists `C > 0`
such that for all `s ∈ J₁` and `z ∈ (0, ∞)^2`,
`0 ≤ ℓ_s(z) - 𝔣(z) ≤ C * |Δ_s(z)|^2 / (z.1 + z.2)`. -/
theorem exists_shape_imbalance_bound
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps)
    (hBI : D.BoundaryIntegrable)
    {J₁ : Set ℝ} (hJ₁_comp : IsCompact J₁) (hJ₁_sub : J₁ ⊆ stationaryTiltDomain μ ν) :
    ∃ C > 0, ∀ {s : ℝ}, s ∈ J₁ → ∀ {z : ℝ × ℝ}, 0 < z.1 → 0 < z.2 →
      0 ≤ shapeLinear μ ν s z - shapeFunction μ ν z ∧
        shapeLinear μ ν s z - shapeFunction μ ν z ≤
          C * (realImbalance μ ν s z) ^ 2 / (z.1 + z.2) := by
  rcases J₁.eq_empty_or_nonempty with rfl | hJ₁_ne
  · exact ⟨1, zero_lt_one, fun hs => False.elim hs⟩
  obtain ⟨C₁, hC₁_pos, hplane⟩ :=
    D.exists_shape_tangent_plane_bound hnμ hnν hAPC hBI hJ₁_comp hJ₁_sub
      (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
  have hcont_sum : ContinuousOn (fun s => iteratedDeriv 2 (cgf id μ) s + iteratedDeriv 2 (cgf id ν) (-s)) J₁ := by
    intro s hs
    obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ₁_sub hs)
    have h1 := (analyticOnNhd_iteratedDeriv_cgf id μ 2 s hsμ).continuousAt
    have h2 := (analyticOnNhd_iteratedDeriv_cgf id ν 2 (-s) hsν).continuousAt.comp continuous_neg.continuousAt
    exact (h1.add h2).continuousWithinAt
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := hJ₁_comp.exists_isMinOn hJ₁_ne hcont_sum
  let vmin : ℝ := iteratedDeriv 2 (cgf id μ) s_min + iteratedDeriv 2 (cgf id ν) (-s_min)
  have hvmin_pos : 0 < vmin := by
    obtain ⟨h1, h2⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ₁_sub hs_min_mem)
    exact add_pos (iteratedDeriv_two_cgf_pos_of_nonDirac hnμ h1)
      (iteratedDeriv_two_cgf_pos_of_nonDirac hnν h2)
  refine ⟨C₁ * (2 / vmin) ^ 2, by positivity, fun {s} hs {z} hz1 hz2 => ?_⟩
  let L : ℝ := z.1 + z.2
  have hL_pos : 0 < L := add_pos hz1 hz2
  let υ : ℝ := normalizedCharacteristicAngle μ ν s
  have hχ_pos : 0 < characteristicRatio μ ν s := characteristicRatio_pos hnμ hnν (hJ₁_sub hs)
  have hυ_pos : 0 < υ := by dsimp [υ, normalizedCharacteristicAngle]; positivity
  have h1υ_pos : 0 < 1 - υ := by
    have : 1 - υ = 1 / (1 + characteristicRatio μ ν s) := by
      dsimp [υ, normalizedCharacteristicAngle]; field_simp [(by positivity : (1 + characteristicRatio μ ν s) ≠ 0)]; ring
    rw [this]; positivity
  let d : ℝ × ℝ := (L * υ, L * (1 - υ))
  have hd1 : 0 < d.1 := mul_pos hL_pos hυ_pos
  have hd2 : 0 < d.2 := mul_pos hL_pos h1υ_pos
  have hd_sum : d.1 + d.2 = L := by dsimp [d]; ring
  have hΔd : realImbalance μ ν s d = 0 := by
    rw [realImbalance_eq_mul_sub_ratio hnμ (hJ₁_sub hs) d]
    have hsub : d.1 - d.2 * characteristicRatio μ ν s = 0 := by
      dsimp [d, υ, normalizedCharacteristicAngle]
      field_simp [(by positivity : (1 + characteristicRatio μ ν s) ≠ 0)]
      ring
    rw [hsub, mul_zero]
  obtain ⟨hnn, hbd⟩ := hplane hL_pos hs hd1 hd2 hz1 hz2 hΔd
    (by linarith) (by linarith) (by dsimp [L]; linarith) (by dsimp [L]; linarith)
  refine ⟨hnn, hbd.trans ?_⟩
  obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ₁_sub hs)
  have hvx : 0 < iteratedDeriv 2 (cgf id μ) s := iteratedDeriv_two_cgf_pos_of_nonDirac hnμ hsμ
  have hvy : 0 < iteratedDeriv 2 (cgf id ν) (-s) := iteratedDeriv_two_cgf_pos_of_nonDirac hnν hsν
  have hvsum : vmin ≤ iteratedDeriv 2 (cgf id μ) s + iteratedDeriv 2 (cgf id ν) (-s) :=
    isMinOn_iff.mp hs_min s hs
  have hvsum_pos : 0 < iteratedDeriv 2 (cgf id μ) s + iteratedDeriv 2 (cgf id ν) (-s) :=
    hvmin_pos.trans_le hvsum
  have hdiff1 : z.1 - d.1 = realImbalance μ ν s z /
      (iteratedDeriv 2 (cgf id μ) s + iteratedDeriv 2 (cgf id ν) (-s)) := by
    dsimp [d, υ, normalizedCharacteristicAngle, characteristicRatio, realImbalance, L]
    field_simp [hvx.ne', hvsum_pos.ne']
    ring
  have hdiff2 : z.2 - d.2 = -(z.1 - d.1) := by dsimp [d, L]; ring
  have hl1 : l1Norm (z.1 - d.1, z.2 - d.2) =
      2 * |realImbalance μ ν s z| /
        (iteratedDeriv 2 (cgf id μ) s + iteratedDeriv 2 (cgf id ν) (-s)) := by
    unfold l1Norm
    rw [hdiff2, abs_neg, hdiff1, abs_div, abs_of_pos hvsum_pos]
    ring
  have hl1_le : l1Norm (z.1 - d.1, z.2 - d.2) ≤ (2 / vmin) * |realImbalance μ ν s z| := by
    rw [hl1, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) hvmin_pos hvsum
  have hsq : (l1Norm (z.1 - d.1, z.2 - d.2)) ^ 2 ≤ (2 / vmin) ^ 2 * (realImbalance μ ν s z) ^ 2 := by
    have := pow_le_pow_left₀ (by unfold l1Norm; positivity) hl1_le 2
    rwa [mul_pow, sq_abs] at this
  calc
    C₁ * (l1Norm (z.1 - d.1, z.2 - d.2)) ^ 2 / L
        ≤ C₁ * ((2 / vmin) ^ 2 * (realImbalance μ ν s z) ^ 2) / L := by gcongr
    _ = C₁ * (2 / vmin) ^ 2 * (realImbalance μ ν s z) ^ 2 / (z.1 + z.2) := by dsimp [L]; ring

/-- Local Lipschitz bound for `shapeFunction μ ν` on any compact characteristic sector
`{z ∈ (0, ∞)^2 : z.1 / z.2 ∈ χ(J₁)}` (used in `bf:cor:lln` for floor rounding). -/
theorem exists_shapeFunction_lipschitzOn_compact_sector
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps)
    (hBI : D.BoundaryIntegrable)
    {J₁ : Set ℝ} (hJ₁_comp : IsCompact J₁) (hJ₁_sub : J₁ ⊆ stationaryTiltDomain μ ν) :
    ∃ C > 0, ∀ {z w : ℝ × ℝ}, 0 < z.1 → 0 < z.2 → 0 < w.1 → 0 < w.2 →
      z.1 / z.2 ∈ characteristicRatio μ ν '' J₁ →
      w.1 / w.2 ∈ characteristicRatio μ ν '' J₁ →
      |shapeFunction μ ν z - shapeFunction μ ν w| ≤ C * l1Norm (z.1 - w.1, z.2 - w.2) := by
  have hcont_Kμ1 : ContinuousOn (deriv (cgf id μ)) J₁ := fun r hr => by
    have h := (analyticOnNhd_iteratedDeriv_cgf id μ 1 r
      (mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ₁_sub hr)).1).continuousAt
    have h' : ContinuousAt (deriv (cgf id μ)) r := by simpa only [iteratedDeriv_one] using h
    exact h'.continuousWithinAt
  have hcont_Kν1 : ContinuousOn (fun r => deriv (cgf id ν) (-r)) J₁ := fun r hr => by
    have h := (analyticOnNhd_iteratedDeriv_cgf id ν 1 (-r)
      (mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ₁_sub hr)).2).continuousAt
    have h' : ContinuousAt (deriv (cgf id ν)) (-r) := by simpa only [iteratedDeriv_one] using h
    exact (h'.comp continuous_neg.continuousAt).continuousWithinAt
  obtain ⟨M1μ, hM1μ⟩ := hJ₁_comp.exists_bound_of_continuousOn hcont_Kμ1
  obtain ⟨M1ν, hM1ν⟩ := hJ₁_comp.exists_bound_of_continuousOn hcont_Kν1
  let M : ℝ := max (max M1μ M1ν) 0 + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ max (max M1μ M1ν) 0 := le_max_right _ _
    linarith
  have hD : D.MonotoneOnGaps := hAPC.convexOnGaps.monotoneOnGaps
  have hone_side : ∀ {u v : ℝ × ℝ}, 0 < u.1 → 0 < u.2 → 0 < v.1 → 0 < v.2 →
      v.1 / v.2 ∈ characteristicRatio μ ν '' J₁ →
      shapeFunction μ ν u - shapeFunction μ ν v ≤ M * l1Norm (u.1 - v.1, u.2 - v.2) := by
    intro u v hu1 hu2 hv1 hv2 ⟨sv, hsv_J₁, hsv_eq⟩
    have hv_sec : v ∈ characteristicSector μ ν := ⟨hv1, hv2, sv, hJ₁_sub hsv_J₁, hsv_eq⟩
    have hsv_tilt : sv = characteristicTilt μ ν v :=
      (D.characteristicTilt_spec hnμ hnν hAPC hv_sec).2.2.2 sv (hJ₁_sub hsv_J₁) hsv_eq
    have hfv : shapeFunction μ ν v = shapeLinear μ ν sv v := by
      rw [hsv_tilt]; exact (D.shapeFunction_eq_shapeLinear_characteristicTilt hnμ hnν hAPC hv_sec).1
    have hfu : shapeFunction μ ν u ≤ shapeLinear μ ν sv u :=
      D.shapeFunction_le_shapeLinear hD hBI (hJ₁_sub hsv_J₁) hu1.le hu2.le
    have h1 : |deriv (cgf id μ) sv| ≤ M := by
      have h1a : |deriv (cgf id μ) sv| ≤ M1μ := by simpa [Real.norm_eq_abs] using hM1μ sv hsv_J₁
      have h1b : M1μ ≤ max (max M1μ M1ν) 0 := (le_max_left M1μ M1ν).trans (le_max_left _ 0)
      dsimp [M]; linarith
    have h2 : |deriv (cgf id ν) (-sv)| ≤ M := by
      have h2a : |deriv (cgf id ν) (-sv)| ≤ M1ν := by simpa [Real.norm_eq_abs] using hM1ν sv hsv_J₁
      have h2b : M1ν ≤ max (max M1μ M1ν) 0 := (le_max_right M1μ M1ν).trans (le_max_left _ 0)
      dsimp [M]; linarith
    have hdiff : shapeLinear μ ν sv u - shapeLinear μ ν sv v =
        (u.1 - v.1) * deriv (cgf id μ) sv + (u.2 - v.2) * deriv (cgf id ν) (-sv) := by
      unfold shapeLinear; ring
    have hbd : shapeLinear μ ν sv u - shapeLinear μ ν sv v ≤ M * l1Norm (u.1 - v.1, u.2 - v.2) := by
      calc
        shapeLinear μ ν sv u - shapeLinear μ ν sv v
            ≤ |shapeLinear μ ν sv u - shapeLinear μ ν sv v| := le_abs_self _
        _ ≤ |(u.1 - v.1) * deriv (cgf id μ) sv| + |(u.2 - v.2) * deriv (cgf id ν) (-sv)| := by
              rw [hdiff]; exact abs_add_le _ _
        _ = |u.1 - v.1| * |deriv (cgf id μ) sv| + |u.2 - v.2| * |deriv (cgf id ν) (-sv)| := by
              rw [abs_mul, abs_mul]
        _ ≤ |u.1 - v.1| * M + |u.2 - v.2| * M :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ = M * l1Norm (u.1 - v.1, u.2 - v.2) := by unfold l1Norm; ring
    linarith
  refine ⟨M, hM_pos, fun {z w} hz1 hz2 hw1 hw2 hz hw => ?_⟩
  rw [abs_le]
  have hsym : l1Norm (w.1 - z.1, w.2 - z.2) = l1Norm (z.1 - w.1, z.2 - w.2) := by
    unfold l1Norm; rw [abs_sub_comm w.1 z.1, abs_sub_comm w.2 z.2]
  have hrev := hone_side hw1 hw2 hz1 hz2 hz
  rw [hsym] at hrev
  exact ⟨by linarith, hone_side hz1 hz2 hw1 hw2 hw⟩

end ConditionalUpdate

end LatticeGrowth

