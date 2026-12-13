module

public import LatticeGrowth.PointSource.ShapeBound
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Point-source law of large numbers (`bf:cor:lln`)

This module proves Corollary `bf:cor:lln` (`bf:eq:lln`):
Under the hypotheses of Theorem `bf:thm:main` (nondegenerate `μ, ν`, `(PC)`, `(BI)`), for every
fixed `λ ∈ 𝒥` and `x, y > 0` with `x / y = χ(λ)`:
1. `𝔣(x, y) = ℓ_λ(x, y)`.
2. Quantitative normalized mean-square error rate: there exist `C > 0` and `N₀ : ℕ` such that for
   every `N ≥ N₀`,
   `𝔼[(H□_{⌊Nx⌋, ⌊Ny⌋} / N - 𝔣(x, y))^2] ≤ C * N^{-4/3}`.
3. `H□_{⌊Nx⌋, ⌊Ny⌋} / N → 𝔣(x, y) = ℓ_λ(x, y)` as `N → ∞` both in `L²` and almost surely on
   `uniformInputMeasure`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (D : ConditionalUpdate μ ν)

/-! ### 1. General Borel–Cantelli helper from `O(N^{-4/3})` mean-square decay -/

private theorem ae_tendsto_of_l2_rpow_decay {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c C : ℝ} {N₀ : ℕ}
    (hC : 0 ≤ C)
    (hmeas : ∀ N, Measurable (X N))
    (hint : ∀ N ≥ N₀, Integrable (fun ω => (X N ω - c) ^ 2) P)
    (hbd : ∀ N ≥ N₀, (∫ ω, (X N ω - c) ^ 2 ∂P) ≤ C * (N : ℝ) ^ (-4 / 3 : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun N => X N ω) atTop (𝓝 c) := by
  have hsum_rpow : Summable (fun N : ℕ => (N : ℝ) ^ (-4 / 3 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hk_ae : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ N in atTop, |X N ω - c| < (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    let ε : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    let E : ℕ → Set Ω := fun N => {ω | ε ≤ |X N ω - c|}
    have hE_meas (N : ℕ) : MeasurableSet (E N) :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp ((hmeas N).sub measurable_const))
    have hmarkov : ∀ N ≥ N₀, P (E N) ≤ ENNReal.ofReal ((C / ε ^ 2) * (N : ℝ) ^ (-4 / 3 : ℝ)) := by
      intro N hN
      have hpt (ω : Ω) : (E N).indicator (fun _ : Ω => ε ^ 2) ω ≤ (X N ω - c) ^ 2 := by
        by_cases hω : ω ∈ E N
        · rw [Set.indicator_of_mem hω, ← sq_abs (X N ω - c)]
          exact pow_le_pow_left₀ hε_pos.le hω 2
        · rw [Set.indicator_of_notMem hω]
          exact sq_nonneg _
      have hind_int : Integrable ((E N).indicator (fun _ : Ω => ε ^ 2)) P :=
        (integrable_const (ε ^ 2)).indicator (hE_meas N)
      have hle := integral_mono hind_int (hint N hN) hpt
      rw [integral_indicator_const (ε ^ 2) (hE_meas N), smul_eq_mul, mul_comm] at hle
      have hreal : P.real (E N) ≤ (C / ε ^ 2) * (N : ℝ) ^ (-4 / 3 : ℝ) := by
        have h1 : P.real (E N) ≤ (C * (N : ℝ) ^ (-4 / 3 : ℝ)) / ε ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos hε_pos)).mpr (by linarith only [hle, hbd N hN])
        linarith only [h1, show (C * (N : ℝ) ^ (-4 / 3 : ℝ)) / ε ^ 2 =
          (C / ε ^ 2) * (N : ℝ) ^ (-4 / 3 : ℝ) by ring]
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (E N))]
      exact ENNReal.ofReal_le_ofReal hreal
    have htsum_ne_top : (∑' N : ℕ, P (E N)) ≠ ⊤ := by
      let g : ℕ → ℝ := fun N =>
        if N < N₀ then 1 else (C / ε ^ 2) * (N : ℝ) ^ (-4 / 3 : ℝ)
      have hg_nn (N : ℕ) : 0 ≤ g N := by
        dsimp [g]; split_ifs
        · exact zero_le_one
        · positivity
      have hg_sum : Summable g := by
        have hbase : Summable (fun N : ℕ => (C / ε ^ 2) * (N : ℝ) ^ (-4 / 3 : ℝ)) :=
          hsum_rpow.mul_left (C / ε ^ 2)
        refine (summable_congr_atTop ?_).mp hbase
        filter_upwards [eventually_ge_atTop N₀] with N hN
        simp [g, not_lt.mpr hN]
      have hle_enn (N : ℕ) : P (E N) ≤ ENNReal.ofReal (g N) := by
        dsimp [g]; split_ifs with hlt
        · rw [ENNReal.ofReal_one]; exact prob_le_one
        · exact hmarkov N (not_lt.mp hlt)
      have htsum_le : (∑' N, P (E N)) ≤ ∑' N, ENNReal.ofReal (g N) :=
        ENNReal.tsum_le_tsum hle_enn
      have hfin : (∑' N, ENNReal.ofReal (g N)) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hfin htsum_le
    have hbc : P (limsup E atTop) = 0 := measure_limsup_atTop_eq_zero htsum_ne_top
    have hae_compl : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := by
      rw [ae_iff]; simpa using hbc
    filter_upwards [hae_compl] with ω hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
    have hnot_freq : ¬ ∃ᶠ N in atTop, ω ∈ E N := by
      intro hfreq
      apply hω
      rw [Set.iInf_eq_iInter, Set.mem_iInter]
      intro n
      obtain ⟨i, hi, hmem⟩ := Filter.frequently_atTop.mp hfreq n
      rw [Set.iSup_eq_iUnion, Set.mem_iUnion]
      refine ⟨i, ?_⟩
      rw [Set.iSup_eq_iUnion, Set.mem_iUnion]
      exact ⟨hi, hmem⟩
    rw [Filter.not_frequently] at hnot_freq
    filter_upwards [hnot_freq] with N hN
    exact lt_of_not_ge hN
  filter_upwards [ae_all_iff.mpr hk_ae] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hω k)
  exact ⟨M, fun N hN => by rw [Real.dist_eq]; exact (hM N hN).trans hk⟩

/-! ### 2. Floor rounding and Law of Large Numbers (`bf:cor:lln`) -/

/-- Quantitative `L²` rate for the point-source law of large numbers (`bf:cor:lln`):
under nondegenerate `μ, ν`, `(PC)`, `(BI)`, for fixed `λ ∈ 𝒥` and `x, y > 0` with `x / y = χ(λ)`,
there exist `C > 0` and `N₀ : ℕ` such that for all `N ≥ N₀`,
`𝔼[(H□_{⌊Nx⌋, ⌊Ny⌋} / N - 𝔣(x, y))^2] ≤ C * N^{-4/3}`. -/
theorem pointSource_lln_l2_rate
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hPC : D.PolymerConvexOnGaps)
    (hBI : D.BoundaryIntegrable)
    {lam x y : ℝ} (hlam : lam ∈ stationaryTiltDomain μ ν)
    (hx : 0 < x) (hy : 0 < y) (hxy : x / y = characteristicRatio μ ν lam) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      MemLp (fun ω => D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) /
        (N : ℝ)) 2 uniformInputMeasure ∧
      (∫ ω, (D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) /
          (N : ℝ) - shapeFunction μ ν (x, y)) ^ 2 ∂uniformInputMeasure) ≤
        C * (N : ℝ) ^ (-4 / 3 : ℝ) := by
  have hAPC := hPC.approxPolymerConvexOnGaps
  have hD := hPC.monotoneOnGaps
  -- Choose a compact interval `J₀ = [lam - δ, lam + δ] ⊂ 𝒥` with `lam ∈ int J₀`.
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior lam hlam
  let J₀ : Set ℝ := Icc (lam - δ / 2) (lam + δ / 2)
  have hJ₀_comp : IsCompact J₀ := isCompact_Icc
  have hJ₀_sub : J₀ ⊆ stationaryTiltDomain μ ν := fun r hr => hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith only [hr.1, hδ_pos], by linarith only [hr.2, hδ_pos]⟩)
  have hlam_J₀ : lam ∈ J₀ := ⟨by linarith only [hδ_pos], by linarith only [hδ_pos]⟩
  have hanti_χ := D.strictAntiOn_characteristicRatio hnμ hnν hAPC
  have hχ_lo_lt : characteristicRatio μ ν (lam + δ / 2) < x / y := by
    rw [hxy]
    exact hanti_χ hlam (hJ₀_sub ⟨by linarith only [hδ_pos], le_rfl⟩) (by linarith only [hδ_pos])
  have hχ_hi_gt : x / y < characteristicRatio μ ν (lam - δ / 2) := by
    rw [hxy]
    exact hanti_χ (hJ₀_sub ⟨le_rfl, by linarith only [hδ_pos]⟩) hlam (by linarith only [hδ_pos])
  have hIcc_in_χJ₀ : Icc (characteristicRatio μ ν (lam + δ / 2))
      (characteristicRatio μ ν (lam - δ / 2)) ⊆ characteristicRatio μ ν '' J₀ := by
    have hcont : ContinuousOn (characteristicRatio μ ν) J₀ := fun r hr =>
      (hasDerivAt_characteristicRatio hnμ hnν (hJ₀_sub hr)).1.continuousAt.continuousWithinAt
    exact intermediate_value_Icc' (by linarith only [hδ_pos]) hcont
  -- Apply `bf:thm:main` and local Lipschitz continuity of `𝔣` on `J₀`.
  obtain ⟨C_main, hC_main_pos, L₀, hmain⟩ :=
    D.pointSource_shape_bound hnμ hnν hPC hBI ⟨lam, hlam⟩ hJ₀_comp hJ₀_sub
  obtain ⟨C_lip, hC_lip_pos, hlip⟩ :=
    D.exists_shapeFunction_lipschitzOn_compact_sector hnμ hnν hAPC hBI hJ₀_comp hJ₀_sub
  -- Ratio `((⌊N x⌋ - 1) : ℝ) / ((⌊N y⌋ - 1) : ℝ) → x / y` as `N → ∞`.
  have htend_x : Tendsto (fun N : ℕ => ((Nat.floor ((N : ℝ) * x) - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => x - 2 / (N : ℝ)) (h := fun _ : ℕ => x) ?_ tendsto_const_nhds ?_ ?_
    · have h0 : Tendsto (fun N : ℕ => (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub h0
    · filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 / x) + 1))] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hN))
      have hNx_ge2 : (2 : ℝ) ≤ (N : ℝ) * x := by
        have h1 : (Nat.ceil (2 / x) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (le_trans (Nat.le_succ _) ((le_max_right _ _).trans hN))
        have h2 : 2 / x ≤ (N : ℝ) := (Nat.le_ceil _).trans h1
        exact (div_le_iff₀ hx).mp h2
      have hfl_ge2 : 2 ≤ Nat.floor ((N : ℝ) * x) := Nat.le_floor hNx_ge2
      have hfl_gt : (N : ℝ) * x - 1 < (Nat.floor ((N : ℝ) * x) : ℝ) := Nat.sub_one_lt_floor _
      rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor ((N : ℝ) * x)), Nat.cast_one]
      rw [le_div_iff₀ hN_pos]
      have hsimp : (x - 2 / (N : ℝ)) * (N : ℝ) = (N : ℝ) * x - 2 := by field_simp [hN_pos.ne']
      linarith only [hfl_gt, hsimp]
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
      have hle1 : ((Nat.floor ((N : ℝ) * x) - 1 : ℕ) : ℝ) ≤ (Nat.floor ((N : ℝ) * x) : ℝ) := by
        exact_mod_cast Nat.sub_le _ 1
      have hle2 : (Nat.floor ((N : ℝ) * x) : ℝ) ≤ (N : ℝ) * x := Nat.floor_le (by positivity)
      exact (div_le_iff₀ hN_pos).mpr (by linarith only [hle1, hle2, show x * (N : ℝ) = (N : ℝ) * x by ring])
  have htend_y : Tendsto (fun N : ℕ => ((Nat.floor ((N : ℝ) * y) - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 y) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => y - 2 / (N : ℝ)) (h := fun _ : ℕ => y) ?_ tendsto_const_nhds ?_ ?_
    · have h0 : Tendsto (fun N : ℕ => (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub h0
    · filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 / y) + 1))] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hN))
      have hNy_ge2 : (2 : ℝ) ≤ (N : ℝ) * y := by
        have h1 : (Nat.ceil (2 / y) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (le_trans (Nat.le_succ _) ((le_max_right _ _).trans hN))
        have h2 : 2 / y ≤ (N : ℝ) := (Nat.le_ceil _).trans h1
        exact (div_le_iff₀ hy).mp h2
      have hfl_ge2 : 2 ≤ Nat.floor ((N : ℝ) * y) := Nat.le_floor hNy_ge2
      have hfl_gt : (N : ℝ) * y - 1 < (Nat.floor ((N : ℝ) * y) : ℝ) := Nat.sub_one_lt_floor _
      rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor ((N : ℝ) * y)), Nat.cast_one]
      rw [le_div_iff₀ hN_pos]
      have hsimp : (y - 2 / (N : ℝ)) * (N : ℝ) = (N : ℝ) * y - 2 := by field_simp [hN_pos.ne']
      linarith only [hfl_gt, hsimp]
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
      have hle1 : ((Nat.floor ((N : ℝ) * y) - 1 : ℕ) : ℝ) ≤ (Nat.floor ((N : ℝ) * y) : ℝ) := by
        exact_mod_cast Nat.sub_le _ 1
      have hle2 : (Nat.floor ((N : ℝ) * y) : ℝ) ≤ (N : ℝ) * y := Nat.floor_le (by positivity)
      exact (div_le_iff₀ hN_pos).mpr (by linarith only [hle1, hle2, show y * (N : ℝ) = (N : ℝ) * y by ring])
  have htend_ratio : Tendsto (fun N : ℕ =>
      ((Nat.floor ((N : ℝ) * x) - 1 : ℕ) : ℝ) / ((Nat.floor ((N : ℝ) * y) - 1 : ℕ) : ℝ))
      atTop (𝓝 (x / y)) := by
    have hdiv := htend_x.div htend_y hy.ne'
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    exact div_div_div_cancel_right₀ hN_ne _ _
  have hev_ratio : ∀ᶠ (N : ℕ) in atTop,
      ((Nat.floor ((N : ℝ) * x) - 1 : ℕ) : ℝ) / ((Nat.floor ((N : ℝ) * y) - 1 : ℕ) : ℝ) ∈
        Ioo (characteristicRatio μ ν (lam + δ / 2)) (characteristicRatio μ ν (lam - δ / 2)) :=
    htend_ratio.eventually (isOpen_Ioo.mem_nhds ⟨hχ_lo_lt, hχ_hi_gt⟩)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_ratio
  let N₀ : ℕ := max (max N₁ 1)
    (max (max (Nat.ceil (2 / x) + 1) (Nat.ceil (2 / y) + 1)) (Nat.ceil (((L₀ : ℝ) + 4) / (x + y)) + 1))
  let C_out : ℝ := 2 * C_main * (x + y) ^ (2 / 3 : ℝ) + 32 * C_lip ^ 2
  have hC_out_pos : 0 < C_out := by dsimp [C_out]; positivity
  refine ⟨C_out, hC_out_pos, N₀, fun N hN => ?_⟩
  have hN_ge1 : 1 ≤ N := (le_max_right N₁ 1).trans ((le_max_left _ _).trans hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN_ge1)
  have hN_ge1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hNx_ge2 : (2 : ℝ) ≤ (N : ℝ) * x := by
    have h1 : (Nat.ceil (2 / x) : ℝ) ≤ (N : ℝ) := by
      have : Nat.ceil (2 / x) ≤ N :=
        (Nat.le_succ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
      exact_mod_cast this
    exact (div_le_iff₀ hx).mp ((Nat.le_ceil _).trans h1)
  have hNy_ge2 : (2 : ℝ) ≤ (N : ℝ) * y := by
    have h1 : (Nat.ceil (2 / y) : ℝ) ≤ (N : ℝ) := by
      have : Nat.ceil (2 / y) ≤ N :=
        (Nat.le_succ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
      exact_mod_cast this
    exact (div_le_iff₀ hy).mp ((Nat.le_ceil _).trans h1)
  have hm_ge2 : 2 ≤ Nat.floor ((N : ℝ) * x) := Nat.le_floor hNx_ge2
  have hn_ge2 : 2 ≤ Nat.floor ((N : ℝ) * y) := Nat.le_floor hNy_ge2
  let z : ℕ × ℕ := (Nat.floor ((N : ℝ) * x) - 1, Nat.floor ((N : ℝ) * y) - 1)
  have hz1_pos : 0 < z.1 := by dsimp [z]; omega
  have hz2_pos : 0 < z.2 := by dsimp [z]; omega
  have habs_eq (ω : InputSite → ℝ) :
      D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) =
        D.pointSourceHeight ω z.1 z.2 := by
    simp only [pointSourceAbsHeight, show 1 ≤ Nat.floor ((N : ℝ) * x) ∧ 1 ≤ Nat.floor ((N : ℝ) * y) by omega,
      and_self, ↓reduceIte, z]
  have hz_sum_ge : L₀ ≤ z.1 + z.2 := by
    have h1 : (Nat.ceil (((L₀ : ℝ) + 4) / (x + y)) : ℝ) ≤ (N : ℝ) := by
      have : Nat.ceil (((L₀ : ℝ) + 4) / (x + y)) ≤ N :=
        (Nat.le_succ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
      exact_mod_cast this
    have h2 : (L₀ : ℝ) + 4 ≤ (N : ℝ) * (x + y) :=
      (div_le_iff₀ (add_pos hx hy)).mp ((Nat.le_ceil _).trans h1)
    have hfx : (N : ℝ) * x - 1 < (Nat.floor ((N : ℝ) * x) : ℝ) := Nat.sub_one_lt_floor _
    have hfy : (N : ℝ) * y - 1 < (Nat.floor ((N : ℝ) * y) : ℝ) := Nat.sub_one_lt_floor _
    have hz1_r : (z.1 : ℝ) = (Nat.floor ((N : ℝ) * x) : ℝ) - 1 := by
      dsimp [z]; rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor ((N : ℝ) * x)), Nat.cast_one]
    have hz2_r : (z.2 : ℝ) = (Nat.floor ((N : ℝ) * y) : ℝ) - 1 := by
      dsimp [z]; rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor ((N : ℝ) * y)), Nat.cast_one]
    have hcast : (L₀ : ℝ) ≤ ((z.1 + z.2 : ℕ) : ℝ) := by push_cast; linarith only [h2, hfx, hfy, hz1_r, hz2_r]
    exact_mod_cast hcast
  have hz_ratio_mem : (z.1 : ℝ) / (z.2 : ℝ) ∈ characteristicRatio μ ν '' J₀ := by
    have hmem := hN₁ N ((le_max_left N₁ 1).trans ((le_max_left _ _).trans hN))
    exact hIcc_in_χJ₀ ⟨hmem.1.le, hmem.2.le⟩
  obtain ⟨hps_mem, hmse_z, _⟩ := hmain z hz1_pos hz2_pos hz_sum_ge hz_ratio_mem
  have hmem_div : MemLp (fun ω => D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x))
      (Nat.floor ((N : ℝ) * y)) / (N : ℝ)) 2 uniformInputMeasure := by
    have hrew : (fun ω => D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x))
        (Nat.floor ((N : ℝ) * y)) / (N : ℝ)) =
      fun ω => (N : ℝ)⁻¹ * D.pointSourceHeight ω z.1 z.2 := by
      funext ω; rw [habs_eq ω, div_eq_inv_mul]
    rw [hrew]
    exact hps_mem.const_mul (N : ℝ)⁻¹
  -- Local Lipschitz + positive homogeneity rounding bound `|𝔣(z) - N 𝔣(x, y)| ≤ 4 C_lip`.
  have hNxy_ratio : ((N : ℝ) * x) / ((N : ℝ) * y) ∈ characteristicRatio μ ν '' J₀ := by
    rw [mul_div_mul_left x y hN_pos.ne']
    exact ⟨lam, hlam_J₀, hxy.symm⟩
  have hround : |shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) - (N : ℝ) * shapeFunction μ ν (x, y)| ≤ 4 * C_lip := by
    have hhom : shapeFunction μ ν ((N : ℝ) * x, (N : ℝ) * y) = (N : ℝ) * shapeFunction μ ν (x, y) :=
      D.shapeFunction_smul hD hBI ⟨lam, hlam⟩ (z := (x, y)) hN_pos.le hx.le hy.le
    rw [← hhom]
    have hl := hlip (z := ((z.1 : ℝ), (z.2 : ℝ))) (w := ((N : ℝ) * x, (N : ℝ) * y))
      (Nat.cast_pos.mpr hz1_pos) (Nat.cast_pos.mpr hz2_pos) (mul_pos hN_pos hx) (mul_pos hN_pos hy)
      hz_ratio_mem hNxy_ratio
    have hl1_le : l1Norm ((z.1 : ℝ) - (N : ℝ) * x, (z.2 : ℝ) - (N : ℝ) * y) ≤ 4 := by
      unfold l1Norm
      have hfx1 : (N : ℝ) * x - 1 < (Nat.floor ((N : ℝ) * x) : ℝ) := Nat.sub_one_lt_floor _
      have hfx2 : (Nat.floor ((N : ℝ) * x) : ℝ) ≤ (N : ℝ) * x := Nat.floor_le (by positivity)
      have hfy1 : (N : ℝ) * y - 1 < (Nat.floor ((N : ℝ) * y) : ℝ) := Nat.sub_one_lt_floor _
      have hfy2 : (Nat.floor ((N : ℝ) * y) : ℝ) ≤ (N : ℝ) * y := Nat.floor_le (by positivity)
      have hz1_r : (z.1 : ℝ) = (Nat.floor ((N : ℝ) * x) : ℝ) - 1 := by
        dsimp [z]; rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor ((N : ℝ) * x)), Nat.cast_one]
      have hz2_r : (z.2 : ℝ) = (Nat.floor ((N : ℝ) * y) : ℝ) - 1 := by
        dsimp [z]; rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor ((N : ℝ) * y)), Nat.cast_one]
      have ha1 : |(z.1 : ℝ) - (N : ℝ) * x| ≤ 2 :=
        abs_le.mpr ⟨by linarith only [hfx1, hz1_r], by linarith only [hfx2, hz1_r]⟩
      have ha2 : |(z.2 : ℝ) - (N : ℝ) * y| ≤ 2 :=
        abs_le.mpr ⟨by linarith only [hfy1, hz2_r], by linarith only [hfy2, hz2_r]⟩
      linarith only [ha1, ha2]
    exact hl.trans (by linarith only [mul_le_mul_of_nonneg_left hl1_le hC_lip_pos.le])
  -- Combine `hmse_z` and `hround`, then divide by `N^2`.
  have hz_sum_le : ((z.1 + z.2 : ℕ) : ℝ) ≤ (N : ℝ) * (x + y) := by
    have hx1 : (z.1 : ℝ) ≤ (N : ℝ) * x := by
      have h1 : (z.1 : ℝ) ≤ (Nat.floor ((N : ℝ) * x) : ℝ) := by dsimp [z]; exact_mod_cast Nat.sub_le _ 1
      exact h1.trans (Nat.floor_le (by positivity))
    have hy1 : (z.2 : ℝ) ≤ (N : ℝ) * y := by
      have h1 : (z.2 : ℝ) ≤ (Nat.floor ((N : ℝ) * y) : ℝ) := by dsimp [z]; exact_mod_cast Nat.sub_le _ 1
      exact h1.trans (Nat.floor_le (by positivity))
    push_cast; linarith only [hx1, hy1]
  have hN_rpow : ((z.1 + z.2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ (x + y) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by
    calc
      ((z.1 + z.2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ ((N : ℝ) * (x + y)) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hz_sum_le (by norm_num)
      _ = (N : ℝ) ^ (2 / 3 : ℝ) * (x + y) ^ (2 / 3 : ℝ) := Real.mul_rpow hN_pos.le (add_pos hx hy).le
      _ = (x + y) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := mul_comm _ _
  have h1_le_N23 : (1 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hN_ge1_r (by norm_num)
  have hpt (ω : InputSite → ℝ) :
      (D.pointSourceHeight ω z.1 z.2 - (N : ℝ) * shapeFunction μ ν (x, y)) ^ 2 ≤
        2 * (D.pointSourceHeight ω z.1 z.2 - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) ^ 2 +
          32 * C_lip ^ 2 := by
    let a : ℝ := D.pointSourceHeight ω z.1 z.2 - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))
    let b : ℝ := shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) - (N : ℝ) * shapeFunction μ ν (x, y)
    have hsplit : D.pointSourceHeight ω z.1 z.2 - (N : ℝ) * shapeFunction μ ν (x, y) = a + b := by
      dsimp [a, b]; ring
    have hb2 : b ^ 2 ≤ 16 * C_lip ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg b) hround 2
      rw [sq_abs] at this
      linarith only [this, show (4 * C_lip) ^ 2 = 16 * C_lip ^ 2 by ring]
    rw [hsplit]
    nlinarith only [sq_nonneg (a - b), hb2]
  have hint_num : (∫ ω, (D.pointSourceHeight ω z.1 z.2 - (N : ℝ) * shapeFunction μ ν (x, y)) ^ 2
        ∂uniformInputMeasure) ≤ C_out * (N : ℝ) ^ (2 / 3 : ℝ) := by
    have hmem_lhs : MemLp (fun ω => D.pointSourceHeight ω z.1 z.2 - (N : ℝ) * shapeFunction μ ν (x, y))
        2 uniformInputMeasure := hps_mem.sub (memLp_const _)
    have hmem_a : MemLp (fun ω => D.pointSourceHeight ω z.1 z.2 - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)))
        2 uniformInputMeasure := hps_mem.sub (memLp_const _)
    calc
      (∫ ω, (D.pointSourceHeight ω z.1 z.2 - (N : ℝ) * shapeFunction μ ν (x, y)) ^ 2 ∂uniformInputMeasure)
          ≤ ∫ ω, (2 * (D.pointSourceHeight ω z.1 z.2 - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) ^ 2 +
              32 * C_lip ^ 2) ∂uniformInputMeasure :=
            integral_mono hmem_lhs.integrable_sq
              ((hmem_a.integrable_sq.const_mul 2).add (integrable_const _)) hpt
      _ = 2 * (∫ ω, (D.pointSourceHeight ω z.1 z.2 - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) ^ 2
              ∂uniformInputMeasure) + 32 * C_lip ^ 2 := by
            rw [integral_add (hmem_a.integrable_sq.const_mul 2) (integrable_const _),
              integral_const_mul, integral_const, probReal_univ, one_smul]
      _ ≤ 2 * (C_main * ((z.1 + z.2 : ℕ) : ℝ) ^ (2 / 3 : ℝ)) + 32 * C_lip ^ 2 := by linarith only [hmse_z]
      _ ≤ 2 * (C_main * ((x + y) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ))) +
            32 * C_lip ^ 2 * (N : ℝ) ^ (2 / 3 : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left hN_rpow (show 0 ≤ 2 * C_main by positivity)
            have h2 := mul_le_mul_of_nonneg_left h1_le_N23 (show 0 ≤ 32 * C_lip ^ 2 by positivity)
            linarith only [h1, h2]
      _ = C_out * (N : ℝ) ^ (2 / 3 : ℝ) := by dsimp [C_out]; ring
  have hdiv_eq (ω : InputSite → ℝ) :
      (D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) / (N : ℝ) -
        shapeFunction μ ν (x, y)) ^ 2 =
      (1 / (N : ℝ) ^ 2) * (D.pointSourceHeight ω z.1 z.2 - (N : ℝ) * shapeFunction μ ν (x, y)) ^ 2 := by
    rw [habs_eq ω]; field_simp [hN_pos.ne']
  have hN_exp : (1 / (N : ℝ) ^ 2) * (C_out * (N : ℝ) ^ (2 / 3 : ℝ)) = C_out * (N : ℝ) ^ (-4 / 3 : ℝ) := by
    have hr : (N : ℝ) ^ (2 / 3 : ℝ) / (N : ℝ) ^ 2 = (N : ℝ) ^ (-4 / 3 : ℝ) := by
      rw [show (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hN_pos]; norm_num
    rw [← hr]; ring
  refine ⟨hmem_div, ?_⟩
  rw [funext hdiv_eq, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hint_num (by positivity)).trans_eq hN_exp

/-- Corollary `bf:cor:lln` (`bf:eq:lln`): Law of large numbers for the point-source height field.
Under nondegenerate laws `μ, ν`, `(PC)`, and `(BI)`, for every fixed `λ ∈ 𝒥` and `x, y > 0` with
`x / y = χ(λ)`:
1. `𝔣(x, y) = ℓ_λ(x, y)`.
2. Eventually `(⌊Nx⌋, ⌊Ny⌋) ∈ ℤ_{>0}^2` (strictly off the `-∞` exterior axes).
3. `H□_{⌊Nx⌋, ⌊Ny⌋} / N ∈ L²(uniformInputMeasure)` for every `N : ℕ`.
4. `H□_{⌊Nx⌋, ⌊Ny⌋} / N → 𝔣(x, y)` in `L²` (both in `eLpNorm · 2` and in mean square) as `N → ∞`.
5. `H□_{⌊Nx⌋, ⌊Ny⌋} / N → 𝔣(x, y)` almost surely under `uniformInputMeasure` as `N → ∞`. -/
theorem pointSource_law_of_large_numbers
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hPC : D.PolymerConvexOnGaps)
    (hBI : D.BoundaryIntegrable)
    {lam x y : ℝ} (hlam : lam ∈ stationaryTiltDomain μ ν)
    (hx : 0 < x) (hy : 0 < y) (hxy : x / y = characteristicRatio μ ν lam) :
    shapeFunction μ ν (x, y) = shapeLinear μ ν lam (x, y) ∧
    (∀ᶠ N : ℕ in atTop, 1 ≤ Nat.floor ((N : ℝ) * x) ∧ 1 ≤ Nat.floor ((N : ℝ) * y)) ∧
    (∀ N : ℕ, MemLp (fun ω =>
        D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) / (N : ℝ))
      2 uniformInputMeasure) ∧
    Tendsto (fun N : ℕ => eLpNorm (fun ω =>
        D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) / (N : ℝ) -
          shapeFunction μ ν (x, y)) 2 uniformInputMeasure) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => ∫ ω,
        (D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) / (N : ℝ) -
          shapeFunction μ ν (x, y)) ^ 2 ∂uniformInputMeasure) atTop (𝓝 0) ∧
    ∀ᵐ ω ∂uniformInputMeasure,
      Tendsto (fun N : ℕ =>
        D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) / (N : ℝ))
        atTop (𝓝 (shapeFunction μ ν (x, y))) := by
  have hAPC := hPC.approxPolymerConvexOnGaps
  have hD := hPC.monotoneOnGaps
  -- 1. `𝔣(x, y) = ℓ_λ(x, y)`.
  have hsec : (x, y) ∈ characteristicSector μ ν := ⟨hx, hy, lam, hlam, hxy.symm⟩
  have hlam_eq : lam = characteristicTilt μ ν (x, y) :=
    (D.characteristicTilt_spec hnμ hnν hAPC hsec).2.2.2 lam hlam hxy.symm
  have hf_eq : shapeFunction μ ν (x, y) = shapeLinear μ ν lam (x, y) := by
    rw [hlam_eq]
    exact (D.shapeFunction_eq_shapeLinear_characteristicTilt hnμ hnν hAPC hsec).1
  -- 2. Eventually strictly off the exterior `-∞` axes.
  have hev_pos : ∀ᶠ N : ℕ in atTop,
      1 ≤ Nat.floor ((N : ℝ) * x) ∧ 1 ≤ Nat.floor ((N : ℝ) * y) := by
    filter_upwards [eventually_ge_atTop (max (Nat.ceil (1 / x)) (Nat.ceil (1 / y)))] with N hN
    have hNx : (1 : ℝ) ≤ (N : ℝ) * x := by
      have h1 : (Nat.ceil (1 / x) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left _ _).trans hN
      exact (div_le_iff₀ hx).mp ((Nat.le_ceil (1 / x)).trans h1)
    have hNy : (1 : ℝ) ≤ (N : ℝ) * y := by
      have h1 : (Nat.ceil (1 / y) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right _ _).trans hN
      exact (div_le_iff₀ hy).mp ((Nat.le_ceil (1 / y)).trans h1)
    exact ⟨Nat.le_floor (by exact_mod_cast hNx), Nat.le_floor (by exact_mod_cast hNy)⟩
  -- 3. `MemLp · 2` for every `N : ℕ` (including the finitely many exterior-axis indices).
  have hps_mem_all := (D.pointSource_memLp_two_and_coarse_bound hD hBI ⟨lam, hlam⟩).1
  have hmem_all : ∀ N : ℕ, MemLp (fun ω =>
      D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) / (N : ℝ))
      2 uniformInputMeasure := by
    intro N
    have habs_mem : MemLp (fun ω => D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x))
        (Nat.floor ((N : ℝ) * y))) 2 uniformInputMeasure := by
      by_cases h : 1 ≤ Nat.floor ((N : ℝ) * x) ∧ 1 ≤ Nat.floor ((N : ℝ) * y)
      · simp only [pointSourceAbsHeight, h, and_self, ↓reduceIte]
        exact hps_mem_all _ _
      · simp only [pointSourceAbsHeight, h, ↓reduceIte]
        exact memLp_const 0
    have hrew : (fun ω => D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x))
        (Nat.floor ((N : ℝ) * y)) / (N : ℝ)) =
      fun ω => (N : ℝ)⁻¹ * D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x))
        (Nat.floor ((N : ℝ) * y)) := by
      funext ω; rw [div_eq_inv_mul]
    rw [hrew]
    exact habs_mem.const_mul (N : ℝ)⁻¹
  -- 4. `L²` convergence (both in mean square and in `eLpNorm · 2`) from the `O(N^{-4/3})` rate.
  obtain ⟨C, hC_pos, N₀, hrate⟩ :=
    D.pointSource_lln_l2_rate hnμ hnν hPC hBI hlam hx hy hxy
  have hL2 : Tendsto (fun N : ℕ => ∫ ω,
        (D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) / (N : ℝ) -
          shapeFunction μ ν (x, y)) ^ 2 ∂uniformInputMeasure) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun N : ℕ => C * (N : ℝ) ^ (-4 / 3 : ℝ)) ?_ ?_ ?_
    · have hr0 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-4 / 3 : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, show (-4 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 3)).comp tendsto_natCast_atTop_atTop
      simpa only [mul_zero] using hr0.const_mul C
    · exact Filter.Eventually.of_forall fun N => integral_nonneg fun _ => sq_nonneg _
    · filter_upwards [eventually_ge_atTop N₀] with N hN
      exact (hrate N hN).2
  have heLpNorm_eq (N : ℕ) :
      eLpNorm (fun ω => D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x))
        (Nat.floor ((N : ℝ) * y)) / (N : ℝ) - shapeFunction μ ν (x, y)) 2 uniformInputMeasure =
      ENNReal.ofReal (Real.sqrt (∫ ω, (D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x))
        (Nat.floor ((N : ℝ) * y)) / (N : ℝ) - shapeFunction μ ν (x, y)) ^ 2
        ∂uniformInputMeasure)) := by
    let g : (InputSite → ℝ) → ℝ := fun ω =>
      D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) / (N : ℝ) -
        shapeFunction μ ν (x, y)
    have hg_mem : MemLp g 2 uniformInputMeasure := (hmem_all N).sub (memLp_const _)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg_mem.aestronglyMeasurable]
    have hen : (fun ω => ‖g ω‖ₑ ^ (2 : ENNReal).toReal) = fun ω => ENNReal.ofReal ((g ω) ^ 2) := by
      funext ω
      rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.enorm_eq_ofReal_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hen, ← ofReal_integral_eq_lintegral_ofReal hg_mem.integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _), ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (μ := uniformInputMeasure)
      fun ω => sq_nonneg (g ω)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hL2_norm : Tendsto (fun N : ℕ => eLpNorm (fun ω =>
        D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) / (N : ℝ) -
          shapeFunction μ ν (x, y)) 2 uniformInputMeasure) atTop (𝓝 0) := by
    simp_rw [heLpNorm_eq]
    have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (∫ ω,
        (D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) / (N : ℝ) -
          shapeFunction μ ν (x, y)) ^ 2 ∂uniformInputMeasure)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hL2
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hsqrt
  -- 5. Almost-sure convergence via Chebyshev + first Borel–Cantelli.
  have hae : ∀ᵐ ω ∂uniformInputMeasure,
      Tendsto (fun N : ℕ =>
        D.pointSourceAbsHeight ω (Nat.floor ((N : ℝ) * x)) (Nat.floor ((N : ℝ) * y)) / (N : ℝ))
        atTop (𝓝 (shapeFunction μ ν (x, y))) :=
    ae_tendsto_of_l2_rpow_decay hC_pos.le
      (fun N => (D.measurable_pointSourceAbsHeight hD _ _).div_const _)
      (fun N hN => ((hrate N hN).1.sub (memLp_const _)).integrable_sq)
      (fun N hN => (hrate N hN).2)
  exact ⟨hf_eq, hev_pos, hmem_all, hL2_norm, hL2, hae⟩

end LatticeGrowth.ConditionalUpdate
