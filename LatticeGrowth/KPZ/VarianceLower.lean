module

public import LatticeGrowth.KPZ.MixedBoundary
public import LatticeGrowth.KPZ.VarianceUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stationary characteristic variance lower bound and full matching variance theorem

This module completes Theorem 10.1 (`thm:variance`) (`eq:variance-matching`) on the zero-tilt
characteristic window (`def:window`, `eq:window`):

1. **`ConditionalUpdate.characteristic_upward_deviation_prob`**: combines the mixed-field
   high-deviation event (`LatticeGrowth.KPZ.MixedBoundary`, `eq:variance-mixed-high`) with the
   finite-prefix vertical boundary change of measure and Cauchy–Schwarz event transfer
   (`LatticeGrowth.Stationary.PrefixBoundaryTilt`) to obtain a strictly positive uniform lower bound
   on the upward-deviation probability
   `ℙ(H_{m,n} - 𝔼[H_{m,n}] ≥ b N^{1/3}) ≥ p₀` (`E_4` in the pinned manuscript) under the
   original stationary law `inputMeasure μ ν`.
2. **`ConditionalUpdate.characteristic_variance_lower`**: integrates the squared centered height
   `(H_{m,n} - 𝔼[H_{m,n}])^2` over the upward-deviation event `E_4` to establish the matching
   KPZ-order variance lower bound `c N^{2/3} ≤ Var(H_{m,n})` uniformly for `N ≥ N₀` (`N₀ ≥ 1`) in
   the zero-tilt characteristic window.
3. **`ConditionalUpdate.characteristic_variance_matching`**: combines `characteristic_variance_lower`
   and `characteristic_variance_upper` under precisely the manuscript hypotheses of
   `thm:variance` (`eq:0_in_interior`, nondegenerate boundary laws, and `APC`), proving
   `c N^{2/3} ≤ Var(H_{m,n}) ≤ C N^{2/3}`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (D : ConditionalUpdate μ ν)

/-- Strictly positive uniform probability of an `N^{1/3}`-order upward deviation of the stationary
endpoint height `H_{m,n}` throughout the zero-tilt characteristic window (`thm:variance`, event
`E_4`): under nondegeneracy, `APC`, and `0 ∈ int(𝒟(μ) ∩ 𝒟(ν))` (`eq:0_in_interior`), there exist
`b > 0`, `p₀ > 0`, and `N₀ ≥ 1` such that for all `N ≥ N₀` and all `(m, n)` in the characteristic
window,
`p₀ ≤ ℙ(b N^{1/3} ≤ H_{m,n} - 𝔼[H_{m,n}])`. -/
theorem characteristic_upward_deviation_prob
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps)
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν))
    {c₀ C₀ A : ℝ} (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀) (hA : 0 ≤ A) :
    ∃ b > 0, ∃ p₀ > 0, ∃ N₀ ≥ (1 : ℝ), ∀ {N : ℝ}, N₀ ≤ N →
      ∀ {m n : ℕ},
        c₀ * N ≤ max (m : ℝ) (n : ℝ) →
        max (m : ℝ) (n : ℝ) ≤ C₀ * N →
        |(m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]| ≤ A * N ^ (2 / 3 : ℝ) →
        p₀ ≤ (inputMeasure μ ν).real
          {ω | b * N ^ (1 / 3 : ℝ) ≤
            D.inputHeight ω m n - ∫ ω', D.inputHeight ω' m n ∂inputMeasure μ ν} := by
  -- 1. Unpack `APC` parameters and a symmetric tilt neighborhood `[-4 sstar, 4 sstar] ⊆ 𝒥`.
  rcases hAPC with ⟨r₀, C_APC, hAPC_w⟩
  obtain ⟨sstar, hsstar, hJ⟩ := exists_Icc_subset_stationaryTiltDomain hdom
  -- 2. Obtain `a > 0`, prefix-scale `R ≥ 1`, and tilt threshold `ϑ₁ ≥ 1` from Package E.
  obtain ⟨a, ha_pos, R, hR_ge, ϑ₁, hϑ₁_ge, hhigh⟩ :=
    D.exists_mixedHeight_high_event hnμ hnν hAPC_w hdom hc₀ hcC hA hsstar hJ
  -- 3. For fixed `R`, obtain the uniform prefix-density second-moment constant `C_R > 0`
  --    from Package D (`[0, 2 sstar] ⊆ interior (integrableExpSet id ν)`).
  obtain ⟨_, hνI⟩ :=
    Icc_subset_interior_integrableExpSet_of_stationaryTiltDomain (by ring) hJ
  have hν_sub : Icc 0 (2 * sstar) ⊆ interior (integrableExpSet id ν) := fun t ht =>
    hνI ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨C_R, _hCR_pos, hG2⟩ :=
    exists_prefixTiltDensity_sq_bound (μ := μ) (ν := ν) hsstar (zero_le_one.trans hR_ge) hν_sub
  -- 4. Fix `ϑ := ϑ₁`, then obtain `N₀ ≥ 1` valid throughout the characteristic window.
  let ϑ : ℝ := ϑ₁
  have hϑ_ge_one : (1 : ℝ) ≤ ϑ := hϑ₁_ge
  have hϑ_pos : 0 < ϑ := zero_lt_one.trans_le hϑ_ge_one
  obtain ⟨N₀, hN₀_ge, hhigh_N₀⟩ := hhigh (le_rfl : ϑ₁ ≤ ϑ)
  let b : ℝ := (a / 2) * ϑ ^ 2
  have hb_pos : 0 < b := by dsimp [b]; positivity
  let p₀ : ℝ := (1 / 4 : ℝ) * Real.exp (-C_R * ϑ ^ 3)
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; positivity
  refine ⟨b, hb_pos, p₀, hp₀_pos, N₀, hN₀_ge, ?_⟩
  intro N hN m n hmin hmax hwin
  have hN_ge_one : (1 : ℝ) ≤ N := hN₀_ge.trans hN
  let ε : ℝ := ϑ * N ^ (-1 / 3 : ℝ)
  let L : ℕ := Nat.ceil (R * ϑ * N ^ (2 / 3 : ℝ))
  obtain ⟨hL_le_n, hε_le_sstar, hmix_prob⟩ := hhigh_N₀ hN hmin hmax hwin
  obtain ⟨hε_int, h2ε_int, hG2_bd⟩ := hG2 hϑ_ge_one hN_ge_one hε_le_sstar
  let μ_zero : ℝ := ∫ ω', D.inputHeight ω' m n ∂inputMeasure μ ν
  let B : Set ℝ := Ici (μ_zero + b * N ^ (1 / 3 : ℝ))
  have hB_meas : MeasurableSet B := measurableSet_Ici
  have hmix_set :
      {ω : InputSite → ℝ | D.mixedHeight ε L ω m n ∈ B} =
        {ω : InputSite → ℝ |
          (a / 2) * ϑ ^ 2 * N ^ (1 / 3 : ℝ) ≤ D.mixedHeight ε L ω m n - μ_zero} := by
    ext ω
    change μ_zero + b * N ^ (1 / 3 : ℝ) ≤ D.mixedHeight ε L ω m n ↔
      (a / 2) * ϑ ^ 2 * N ^ (1 / 3 : ℝ) ≤ D.mixedHeight ε L ω m n - μ_zero
    dsimp [b]
    constructor <;> intro h <;> linarith
  have horig_set :
      {ω : InputSite → ℝ | D.inputHeight ω m n ∈ B} =
        {ω : InputSite → ℝ | b * N ^ (1 / 3 : ℝ) ≤ D.inputHeight ω m n - μ_zero} := by
    ext ω
    change μ_zero + b * N ^ (1 / 3 : ℝ) ≤ D.inputHeight ω m n ↔
      b * N ^ (1 / 3 : ℝ) ≤ D.inputHeight ω m n - μ_zero
    constructor <;> intro h <;> linarith
  have hcs := D.measureReal_height_ge_of_mixedHeight (m := m) hL_le_n ε hε_int h2ε_int hB_meas
  rw [hmix_set, horig_set] at hcs
  have hG2_pos : 0 < ∫ ω, (prefixTiltDensity ν ε L ω) ^ 2 ∂inputMeasure μ ν := by
    rw [integral_sq_prefixTiltDensity (μ := μ) ε h2ε_int L]
    exact Real.exp_pos _
  have hmix_prob' :
      (1 / 2 : ℝ) ≤
        uniformInputMeasure.real
          {ω | (a / 2) * ϑ ^ 2 * N ^ (1 / 3 : ℝ) ≤ D.mixedHeight ε L ω m n - μ_zero} :=
    hmix_prob
  have hsq_ge :
      (1 / 4 : ℝ) ≤
        (uniformInputMeasure.real
          {ω | (a / 2) * ϑ ^ 2 * N ^ (1 / 3 : ℝ) ≤ D.mixedHeight ε L ω m n - μ_zero}) ^ 2 := by
    nlinarith [hmix_prob']
  calc
    p₀ = (1 / 4 : ℝ) / Real.exp (C_R * ϑ ^ 3) := by
        dsimp [p₀]
        rw [show -C_R * ϑ ^ 3 = -(C_R * ϑ ^ 3) by ring, Real.exp_neg, ← div_eq_mul_inv]
    _ ≤ (1 / 4 : ℝ) / (∫ ω, (prefixTiltDensity ν ε L ω) ^ 2 ∂inputMeasure μ ν) :=
        div_le_div_of_nonneg_left (by norm_num) hG2_pos hG2_bd
    _ ≤ (uniformInputMeasure.real
          {ω | (a / 2) * ϑ ^ 2 * N ^ (1 / 3 : ℝ) ≤ D.mixedHeight ε L ω m n - μ_zero}) ^ 2 /
          (∫ ω, (prefixTiltDensity ν ε L ω) ^ 2 ∂inputMeasure μ ν) :=
        div_le_div_of_nonneg_right hsq_ge hG2_pos.le
    _ ≤ (inputMeasure μ ν).real
          {ω | b * N ^ (1 / 3 : ℝ) ≤ D.inputHeight ω m n - μ_zero} := hcs

/-- Lower half of Theorem `thm:variance` (`eq:variance-matching`) on the zero-tilt characteristic
window (`def:window`, `eq:window`): under nondegeneracy, `APC`, and
`0 ∈ int(𝒟(μ) ∩ 𝒟(ν))` (`eq:0_in_interior`), there exist `c > 0` and `N₀ ≥ 1` such that
`c N^{2/3} ≤ Var(H_{m,n})` for all `N ≥ N₀` and all `(m, n)` in the zero-tilt characteristic
window. -/
theorem characteristic_variance_lower
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps)
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν))
    {c₀ C₀ A : ℝ} (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀) (hA : 0 ≤ A) :
    ∃ c > 0, ∃ N₀ ≥ (1 : ℝ), ∀ {N : ℝ}, N₀ ≤ N →
      ∀ {m n : ℕ},
        c₀ * N ≤ max (m : ℝ) (n : ℝ) →
        max (m : ℝ) (n : ℝ) ≤ C₀ * N →
        |(m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]| ≤ A * N ^ (2 / 3 : ℝ) →
        c * N ^ (2 / 3 : ℝ) ≤ D.heightVariance m n := by
  have hdom' := hdom
  rw [interior_inter] at hdom'
  have hμ₂ : MemLp id 2 μ := memLp_of_mem_interior_integrableExpSet hdom'.1 2
  have hν₂ : MemLp id 2 ν := memLp_of_mem_interior_integrableExpSet hdom'.2 2
  obtain ⟨b, hb_pos, p₀, hp₀_pos, N₀, hN₀_ge, hdev⟩ :=
    D.characteristic_upward_deviation_prob hnμ hnν hAPC hdom hc₀ hcC hA
  let c : ℝ := b ^ 2 * p₀
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc_pos, N₀, hN₀_ge, ?_⟩
  intro N hN m n hmin hmax hwin
  have hN_pos : 0 < N := (zero_lt_one.trans_le hN₀_ge).trans_le hN
  have hp_ge := hdev hN hmin hmax hwin
  let μ_zero : ℝ := ∫ ω', D.inputHeight ω' m n ∂inputMeasure μ ν
  let t : ℝ := b * N ^ (1 / 3 : ℝ)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  let E₄ : Set (InputSite → ℝ) := {ω | t ≤ D.inputHeight ω m n - μ_zero}
  have hH_lp : MemLp (fun ω => D.inputHeight ω m n) 2 (inputMeasure μ ν) :=
    (D.height_covariance hμ₂ hν₂ m n).1
  have hsq_int : Integrable (fun ω => (D.inputHeight ω m n - μ_zero) ^ 2) (inputMeasure μ ν) :=
    (hH_lp.sub (memLp_const μ_zero)).integrable_sq
  have hvar_eq :
      D.heightVariance m n =
        ∫ ω, (D.inputHeight ω m n - μ_zero) ^ 2 ∂inputMeasure μ ν :=
    variance_eq_integral (D.measurable_inputHeight m n).aemeasurable
  have hsub : E₄ ⊆ {ω | t ^ 2 ≤ (D.inputHeight ω m n - μ_zero) ^ 2} := by
    intro ω hω
    have hge : t ≤ D.inputHeight ω m n - μ_zero := hω
    change t ^ 2 ≤ (D.inputHeight ω m n - μ_zero) ^ 2
    nlinarith
  have hm : (inputMeasure μ ν).real E₄ ≤
      (inputMeasure μ ν).real {ω | t ^ 2 ≤ (D.inputHeight ω m n - μ_zero) ^ 2} :=
    measureReal_mono hsub (measure_ne_top _ _)
  have hmarkov :
      t ^ 2 * (inputMeasure μ ν).real {ω | t ^ 2 ≤ (D.inputHeight ω m n - μ_zero) ^ 2} ≤
        D.heightVariance m n := by
    rw [hvar_eq]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hsq_int (t ^ 2)
  have hN13_sq : (N ^ (1 / 3 : ℝ)) ^ 2 = N ^ (2 / 3 : ℝ) := by
    rw [sq, ← Real.rpow_add hN_pos]
    norm_num
  have ht_sq : t ^ 2 = b ^ 2 * N ^ (2 / 3 : ℝ) := by
    calc
      t ^ 2 = b ^ 2 * (N ^ (1 / 3 : ℝ)) ^ 2 := by dsimp [t]; ring
      _ = b ^ 2 * N ^ (2 / 3 : ℝ) := by rw [hN13_sq]
  calc
    c * N ^ (2 / 3 : ℝ)
      = (b ^ 2 * N ^ (2 / 3 : ℝ)) * p₀ := by dsimp [c]; ring
    _ = t ^ 2 * p₀ := by rw [ht_sq]
    _ ≤ t ^ 2 * (inputMeasure μ ν).real E₄ :=
        mul_le_mul_of_nonneg_left hp_ge (sq_nonneg t)
    _ ≤ t ^ 2 * (inputMeasure μ ν).real {ω | t ^ 2 ≤ (D.inputHeight ω m n - μ_zero) ^ 2} :=
        mul_le_mul_of_nonneg_left hm (sq_nonneg t)
    _ ≤ D.heightVariance m n := hmarkov

/-- Full matching stationary characteristic variance theorem (`thm:variance`,
`eq:variance-matching`): under nondegenerate boundary laws `μ, ν` satisfying `APC` and
`0 ∈ int(𝒟(μ) ∩ 𝒟(ν))` (`eq:0_in_interior`), for any window parameters `0 < c₀ ≤ C₀` and `0 ≤ A`
(`def:window`, `eq:window`), there exist constants `c > 0`, `C > 0`, and `N₀ ≥ 1` such that,
uniformly for all real `N ≥ N₀` and all lattice endpoints `(m, n)` satisfying
`c₀ N ≤ max(m, n) ≤ C₀ N` and `|m Var(μ) - n Var(ν)| ≤ A N^{2/3}`, we have
`c N^{2/3} ≤ Var(H_{m,n}) ≤ C N^{2/3}`. -/
theorem characteristic_variance_matching
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps)
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν))
    {c₀ C₀ A : ℝ} (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀) (hA : 0 ≤ A) :
    ∃ c > 0, ∃ C > 0, ∃ N₀ ≥ (1 : ℝ), ∀ {N : ℝ}, N₀ ≤ N →
      ∀ {m n : ℕ},
        c₀ * N ≤ max (m : ℝ) (n : ℝ) →
        max (m : ℝ) (n : ℝ) ≤ C₀ * N →
        |(m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]| ≤ A * N ^ (2 / 3 : ℝ) →
        c * N ^ (2 / 3 : ℝ) ≤ D.heightVariance m n ∧
          D.heightVariance m n ≤ C * N ^ (2 / 3 : ℝ) := by
  obtain ⟨c, hc_pos, N₀, hN₀_ge, hlow⟩ :=
    D.characteristic_variance_lower hnμ hnν hAPC hdom hc₀ hcC hA
  obtain ⟨C, hC_pos, hup⟩ :=
    D.characteristic_variance_upper hnμ hnν hAPC hdom hc₀ hcC hA
  refine ⟨c, hc_pos, C, hC_pos, N₀, hN₀_ge, ?_⟩
  intro N hN m n hmin hmax hwin
  exact ⟨hlow hN hmin hmax hwin, hup (hN₀_ge.trans hN) hmin hmax hwin⟩

/-- Specialization of `characteristic_variance_matching` under exact polymer convexity `PC`
(`lem:convexity-hierarchy`, `thm:variance`). -/
theorem characteristic_variance_matching_of_polymerConvex
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hPC : D.PolymerConvexOnGaps)
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν))
    {c₀ C₀ A : ℝ} (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀) (hA : 0 ≤ A) :
    ∃ c > 0, ∃ C > 0, ∃ N₀ ≥ (1 : ℝ), ∀ {N : ℝ}, N₀ ≤ N →
      ∀ {m n : ℕ},
        c₀ * N ≤ max (m : ℝ) (n : ℝ) →
        max (m : ℝ) (n : ℝ) ≤ C₀ * N →
        |(m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]| ≤ A * N ^ (2 / 3 : ℝ) →
        c * N ^ (2 / 3 : ℝ) ≤ D.heightVariance m n ∧
          D.heightVariance m n ≤ C * N ^ (2 / 3 : ℝ) :=
  D.characteristic_variance_matching hnμ hnν hPC.approxPolymerConvexOnGaps hdom hc₀ hcC hA

end ConditionalUpdate

end LatticeGrowth
