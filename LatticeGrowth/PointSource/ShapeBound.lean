module

public import LatticeGrowth.PointSource.Recursion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Point-source fluctuation theorem (`bf:thm:main`)

This module proves Theorem `bf:thm:main` (`bf:eq:main`, `bf:eq:upper`, `eq:FBdelta_bd`):
1. `deterministic_sector_induction`: the purely deterministic strong induction on `|z|_1` deriving
   `F(z) ≤ B |z|_1^{1/3} / δ(z)^2` for `α(z) ∈ int K` from the coarse linear bound, the `L²`
   deficit recursion (`bf:eq:recursion`), and the fourth angular moment (`bf:eq:angle-moment`).
2. `pointSource_positive_part_bound` (`bf:eq:upper`): dominates the positive part
   `(H□_{o+z} - 𝔣(z))_+^2` by `Var(H^{(s(z),-s(z))}_z) ≤ C |z|_1^{2/3}` via `bf:prop:domination`
   and `bf:lem:stationary-input`.
3. `pointSource_shape_bound` (`bf:thm:main`): combines the positive and negative parts to establish
   square integrability, the full mean-square shape estimate
   `𝔼[(H□_{o+z} - 𝔣(z))^2] ≤ C |z|_1^{2/3}`, and `Var(H□_{o+z}) ≤ C |z|_1^{2/3}` uniformly over
   every compact tilt set `J₀ ⊂ 𝒥` (in particular every nontrivial compact interval `J₀ ⊂ 𝒥`),
   without assuming `0 ∈ 𝒥`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (D : ConditionalUpdate μ ν)

/-! ### 1. Elementary variance and square-root helpers -/

private theorem real_sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y), ?_⟩
  rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  nlinarith only [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

private theorem variance_le_integral_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (c : ℝ) :
    Var[X; P] ≤ ∫ ω, (X ω - c) ^ 2 ∂P := by
  let m : ℝ := ∫ ω, X ω ∂P
  have hX1 : Integrable X P := hX.integrable (by norm_num)
  have hXm_mem : MemLp (fun ω => X ω - m) 2 P := hX.sub (memLp_const m)
  have hXc_mem : MemLp (fun ω => X ω - c) 2 P := hX.sub (memLp_const c)
  have hXm_zero : (∫ ω, (X ω - m) ∂P) = 0 := by
    rw [integral_sub hX1 (integrable_const m), integral_const, probReal_univ, one_smul]
    dsimp [m]; ring
  have hexpand : (fun ω => (X ω - c) ^ 2) =
      fun ω => ((X ω - m) ^ 2 + 2 * (m - c) * (X ω - m)) + (m - c) ^ 2 := by
    funext ω; ring
  have hXm_int : Integrable (fun ω => X ω - m) P := hX1.sub (integrable_const m)
  have h12 : Integrable (fun ω => (X ω - m) ^ 2 + 2 * (m - c) * (X ω - m)) P :=
    hXm_mem.integrable_sq.add (hXm_int.const_mul (2 * (m - c)))
  have hcalc : (∫ ω, (X ω - c) ^ 2 ∂P) = (∫ ω, (X ω - m) ^ 2 ∂P) + (m - c) ^ 2 := by
    rw [hexpand, integral_add h12 (integrable_const _),
      integral_add hXm_mem.integrable_sq (hXm_int.const_mul (2 * (m - c))),
      integral_const_mul, hXm_zero, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  rw [variance_eq_integral hX.aemeasurable]
  change (∫ ω, (X ω - m) ^ 2 ∂P) ≤ ∫ ω, (X ω - c) ^ 2 ∂P
  linarith only [hcalc, sq_nonneg (m - c)]

/-! ### 2. Deterministic strong induction in the sector (`eq:FBdelta_bd`) -/

/-- Purely deterministic strong induction on `|z|_1 = z.1 + z.2` (`eq:FBdelta_bd`):
given a nonnegative deficit `F`, a transition kernel `P` supported on `exitTargets z` with total
mass `≤ 1`, a coarse linear bound `F(z) ≤ C_coarse |z|_1`, contraction `|w|_1 ≤ q₀ |z|_1`, the
deficit recursion, and the fourth angular moment bound on `K = [k_lo, k_hi] ⊆ (0, 1)`, there exists
`B > 0` such that `F(z) ≤ B |z|_1^{1/3} / δ(z)^2` for every `z ∈ ℤ_{>0}^2` with `α(z) ∈ (k_lo, k_hi)`,
where `δ(z) = min (α(z) - k_lo) (k_hi - α(z))`. -/
theorem deterministic_sector_induction
    {F : ℕ × ℕ → ℝ} {P : ℕ × ℕ → ℕ × ℕ → ℝ}
    {k_lo k_hi C_coarse C_rec q₀ : ℝ} {L_star : ℕ}
    (hk_lt : k_lo < k_hi) (hk_01 : Icc k_lo k_hi ⊆ Ioo (0 : ℝ) 1)
    (hC_coarse : 0 < C_coarse) (hC_rec : 0 < C_rec) (hq₀_pos : 0 < q₀) (hq₀_lt1 : q₀ < 1)
    (hF_nn : ∀ z, 0 ≤ F z)
    (hP_nn : ∀ z w, 0 ≤ P z w)
    (hP_sum : ∀ z, (∑ w ∈ exitTargets z, P z w) ≤ 1)
    (hcoarse : ∀ z : ℕ × ℕ, 0 < z.1 → 0 < z.2 → F z ≤ C_coarse * ((z.1 + z.2 : ℕ) : ℝ))
    (hrec : ∀ z : ℕ × ℕ, 0 < z.1 → 0 < z.2 →
      normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) ∈ Icc k_lo k_hi →
      L_star < z.1 + z.2 →
      (∀ w ∈ exitTargets z, 0 < w.1 ∧ 0 < w.2 ∧
        ((w.1 + w.2 : ℕ) : ℝ) ≤ q₀ * ((z.1 + z.2 : ℕ) : ℝ)) ∧
      F z ≤ Real.sqrt (∑ w ∈ exitTargets z, P z w * (F w) ^ 2) +
        C_rec * ((z.1 + z.2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ∧
      (∑ w ∈ exitTargets z, P z w *
        |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) -
          normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4) ≤
        C_rec * ((z.1 + z.2 : ℕ) : ℝ) ^ (-4 / 3 : ℝ)) :
    ∃ B > 0, ∀ z : ℕ × ℕ, 0 < z.1 → 0 < z.2 →
      normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) ∈ Ioo k_lo k_hi →
      F z ≤ B * ((z.1 + z.2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) /
        (min (normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) - k_lo)
             (k_hi - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)))) ^ 2 := by
  let δ : ℕ × ℕ → ℝ := fun z =>
    min (normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) - k_lo)
        (k_hi - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)))
  have hδ_pos_le1 : ∀ {z : ℕ × ℕ}, normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) ∈ Ioo k_lo k_hi →
      0 < δ z ∧ δ z ≤ 1 := by
    intro z hα
    have hk_lo_pos : 0 < k_lo := (hk_01 ⟨le_rfl, hk_lt.le⟩).1
    have hk_hi_lt1 : k_hi < 1 := (hk_01 ⟨hk_lt.le, le_rfl⟩).2
    refine ⟨lt_min (sub_pos.mpr hα.1) (sub_pos.mpr hα.2), ?_⟩
    have h1 : δ z ≤ normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) - k_lo := min_le_left _ _
    have h2 : δ z ≤ k_hi - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) := min_le_right _ _
    linarith only [h1, h2, hk_lo_pos, hk_hi_lt1]
  -- Choose `ε ∈ (0, 1)` with `q₀^{1/3} = (1 - ε)^3`, i.e., `1 - ε = q₀^{1/9}`.
  let θ : ℝ := q₀ ^ (1 / 9 : ℝ)
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hq₀_pos (1 / 9 : ℝ)
  have hθ_lt1 : θ < 1 := Real.rpow_lt_one hq₀_pos.le hq₀_lt1 (by norm_num)
  let ε : ℝ := 1 - θ
  have hε_pos : 0 < ε := by dsimp [ε]; linarith only [hθ_lt1]
  have hε_lt1 : ε < 1 := by dsimp [ε]; linarith only [hθ_pos]
  have h1subε : 1 - ε = θ := by dsimp [ε]; ring
  have hq₀_pow : q₀ ^ (1 / 3 : ℝ) / (1 - ε) ^ 2 = 1 - ε := by
    rw [h1subε]
    have hθ3 : θ ^ 3 = q₀ ^ (1 / 3 : ℝ) := by
      dsimp only [θ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq₀_pos.le]
      norm_num
    rw [← hθ3]
    field_simp [hθ_pos.ne']
  -- Choose `B > 0` large enough for both the base regime `L ≤ L_star` and the inductive step.
  let C_step : ℝ := C_coarse * Real.sqrt C_rec / ε ^ 2 + C_rec
  have hC_step_pos : 0 < C_step := by dsimp [C_step]; positivity
  let B : ℝ := max (C_coarse * ((L_star : ℝ) + 1)) (C_step / ε) + 1
  have hB_pos : 0 < B := by
    have h1 : 0 < C_step / ε := div_pos hC_step_pos hε_pos
    have h2 : C_step / ε ≤ max (C_coarse * ((L_star : ℝ) + 1)) (C_step / ε) := le_max_right _ _
    dsimp [B]; linarith only [h1, h2]
  have hB_base : C_coarse * ((L_star : ℝ) + 1) ≤ B :=
    (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hB_ind : C_step ≤ ε * B := by
    have h1 : C_step / ε ≤ B := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    exact (div_le_iff₀ hε_pos).mp h1 |>.trans_eq (mul_comm B ε)
  refine ⟨B, hB_pos, ?_⟩
  -- Strong induction on `N = z.1 + z.2`.
  have hind : ∀ N : ℕ, ∀ z : ℕ × ℕ, z.1 + z.2 = N → 0 < z.1 → 0 < z.2 →
      normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) ∈ Ioo k_lo k_hi →
      F z ≤ B * ((z.1 + z.2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / (δ z) ^ 2 := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro z hsum hz1 hz2 hαz
      obtain ⟨hδz_pos, hδz_le1⟩ := hδ_pos_le1 hαz
      have hδz2_pos : 0 < (δ z) ^ 2 := sq_pos_of_pos hδz_pos
      have hδz2_le1 : (δ z) ^ 2 ≤ 1 := by nlinarith only [hδz_pos, hδz_le1]
      let L : ℝ := ((z.1 + z.2 : ℕ) : ℝ)
      have hL_ge1 : (1 : ℝ) ≤ L := by dsimp [L]; exact_mod_cast (by omega : 1 ≤ z.1 + z.2)
      have hL_pos : 0 < L := by linarith only [hL_ge1]
      have hL13_pos : 0 < L ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hL_pos (1 / 3 : ℝ)
      by_cases hbase : z.1 + z.2 ≤ L_star
      · -- Base case: `|z|_1 ≤ L_star`.
        have hL_le : L ≤ (L_star : ℝ) := by dsimp [L]; exact_mod_cast hbase
        have hL23_le : L ^ (2 / 3 : ℝ) ≤ L := by
          calc
            L ^ (2 / 3 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
            _ = L := Real.rpow_one L
        have hL_split : L = L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add hL_pos]; norm_num
        have h1 : F z ≤ C_coarse * L := hcoarse z hz1 hz2
        have h2 : C_coarse * L ≤ B * L ^ (1 / 3 : ℝ) := by
          have hCL : C_coarse * L ^ (2 / 3 : ℝ) ≤ B := by
            have : C_coarse * L ^ (2 / 3 : ℝ) ≤ C_coarse * ((L_star : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith only [hL23_le, hL_le]) hC_coarse.le
            exact this.trans hB_base
          calc
            C_coarse * L = C_coarse * (L ^ (2 / 3 : ℝ) * L ^ (1 / 3 : ℝ)) := by rw [← hL_split]
            _ = (C_coarse * L ^ (2 / 3 : ℝ)) * L ^ (1 / 3 : ℝ) := by ring
            _ ≤ B * L ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right hCL hL13_pos.le
        have h3 : B * L ^ (1 / 3 : ℝ) ≤ B * L ^ (1 / 3 : ℝ) / (δ z) ^ 2 :=
          le_div_iff₀ hδz2_pos |>.mpr (mul_le_of_le_one_right (by positivity) hδz2_le1)
        exact h1.trans (h2.trans h3)
      · -- Inductive step: `L_star < |z|_1`.
        have hL_gt : L_star < z.1 + z.2 := Nat.lt_of_not_le hbase
        obtain ⟨hchain, hrec_z, hang_z⟩ := hrec z hz1 hz2 ⟨hαz.1.le, hαz.2.le⟩ hL_gt
        classical
        let S_in : Finset (ℕ × ℕ) := (exitTargets z).filter (fun w =>
          |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ≤ ε * δ z)
        let S_out : Finset (ℕ × ℕ) := (exitTargets z).filter (fun w =>
          ¬ |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ≤ ε * δ z)
        have hsplit_sum :
            (∑ w ∈ exitTargets z, P z w * (F w) ^ 2) =
              (∑ w ∈ S_in, P z w * (F w) ^ 2) + (∑ w ∈ S_out, P z w * (F w) ^ 2) :=
          (Finset.sum_filter_add_sum_filter_not (exitTargets z) _ _).symm
        -- Inner sum: `|α(w) - α(z)| ≤ ε δ(z)` contracts via induction hypothesis.
        have hin_bd :
            (∑ w ∈ S_in, P z w * (F w) ^ 2) ≤ (B * (1 - ε) * L ^ (1 / 3 : ℝ) / (δ z) ^ 2) ^ 2 := by
          have hterm : ∀ w ∈ S_in, P z w * (F w) ^ 2 ≤
              P z w * (B * (1 - ε) * L ^ (1 / 3 : ℝ) / (δ z) ^ 2) ^ 2 := by
            intro w hw
            simp only [S_in, Finset.mem_filter] at hw
            obtain ⟨hw_mem, hw_ang⟩ := hw
            obtain ⟨hw1, hw2, hw_le_qL⟩ := hchain w hw_mem
            have hαw_in : normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) ∈ Ioo k_lo k_hi := by
              have hlo : k_lo + (1 - ε) * δ z ≤ normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) := by
                have h1 : δ z ≤ normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) - k_lo := min_le_left _ _
                linarith only [(abs_le.mp hw_ang).1, h1]
              have hhi : normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) ≤ k_hi - (1 - ε) * δ z := by
                have h2 : δ z ≤ k_hi - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) := min_le_right _ _
                linarith only [(abs_le.mp hw_ang).2, h2]
              have h1ε_pos : 0 < (1 - ε) * δ z := mul_pos (by linarith only [hε_lt1]) hδz_pos
              exact ⟨by linarith only [hlo, h1ε_pos], by linarith only [hhi, h1ε_pos]⟩
            have hδw_ge : (1 - ε) * δ z ≤ δ w := by
              have h1 : δ z ≤ normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) - k_lo := min_le_left _ _
              have h2 : δ z ≤ k_hi - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) := min_le_right _ _
              exact le_min (by linarith only [(abs_le.mp hw_ang).1, h1])
                (by linarith only [(abs_le.mp hw_ang).2, h2])
            have hw_lt_N : w.1 + w.2 < N := by
              have hlt_r : ((w.1 + w.2 : ℕ) : ℝ) < L := by
                nlinarith only [hw_le_qL, hq₀_lt1, hL_pos]
              have hlt_nat : w.1 + w.2 < z.1 + z.2 := by dsimp [L] at hlt_r; exact_mod_cast hlt_r
              omega
            have hFw_ih : F w ≤ B * ((w.1 + w.2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / (δ w) ^ 2 :=
              ih (w.1 + w.2) hw_lt_N w rfl hw1 hw2 hαw_in
            have hw13_le : ((w.1 + w.2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ q₀ ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := by
              calc
                ((w.1 + w.2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ (q₀ * L) ^ (1 / 3 : ℝ) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hw_le_qL (by norm_num)
                _ = q₀ ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ) := Real.mul_rpow hq₀_pos.le hL_pos.le
            have hδw2_ge : (1 - ε) ^ 2 * (δ z) ^ 2 ≤ (δ w) ^ 2 := by
              have h1ε_nn : 0 ≤ (1 - ε) * δ z := mul_nonneg (by linarith only [hε_lt1]) hδz_pos.le
              have := pow_le_pow_left₀ h1ε_nn hδw_ge 2
              rwa [mul_pow] at this
            have hFw_bd : F w ≤ B * (1 - ε) * L ^ (1 / 3 : ℝ) / (δ z) ^ 2 := by
              have hnum_le : B * ((w.1 + w.2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤
                  B * (q₀ ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ)) :=
                mul_le_mul_of_nonneg_left hw13_le hB_pos.le
              have hden_pos : 0 < (1 - ε) ^ 2 * (δ z) ^ 2 := by
                have : 0 < 1 - ε := by linarith only [hε_lt1]
                positivity
              calc
                F w ≤ B * ((w.1 + w.2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / (δ w) ^ 2 := hFw_ih
                _ ≤ (B * (q₀ ^ (1 / 3 : ℝ) * L ^ (1 / 3 : ℝ))) / ((1 - ε) ^ 2 * (δ z) ^ 2) :=
                      div_le_div₀ (by positivity) hnum_le hden_pos hδw2_ge
                _ = B * (q₀ ^ (1 / 3 : ℝ) / (1 - ε) ^ 2) * L ^ (1 / 3 : ℝ) / (δ z) ^ 2 := by ring
                _ = B * (1 - ε) * L ^ (1 / 3 : ℝ) / (δ z) ^ 2 := by rw [hq₀_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hF_nn w) hFw_bd 2) (hP_nn z w)
          calc
            (∑ w ∈ S_in, P z w * (F w) ^ 2)
                ≤ ∑ w ∈ S_in, P z w * (B * (1 - ε) * L ^ (1 / 3 : ℝ) / (δ z) ^ 2) ^ 2 :=
                  Finset.sum_le_sum hterm
            _ = (∑ w ∈ S_in, P z w) * (B * (1 - ε) * L ^ (1 / 3 : ℝ) / (δ z) ^ 2) ^ 2 :=
                  (Finset.sum_mul _ _ _).symm
            _ ≤ 1 * (B * (1 - ε) * L ^ (1 / 3 : ℝ) / (δ z) ^ 2) ^ 2 := by
                  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun w _ _ => hP_nn z w)).trans (hP_sum z)
            _ = (B * (1 - ε) * L ^ (1 / 3 : ℝ) / (δ z) ^ 2) ^ 2 := one_mul _
        -- Outer sum: `|α(w) - α(z)| > ε δ(z)` controlled by coarse bound + 4th angular moment.
        have hout_bd :
            (∑ w ∈ S_out, P z w * (F w) ^ 2) ≤
              (C_coarse * Real.sqrt C_rec / ε ^ 2 * L ^ (1 / 3 : ℝ) / (δ z) ^ 2) ^ 2 := by
          have hterm : ∀ w ∈ S_out, P z w * (F w) ^ 2 ≤
              (C_coarse ^ 2 * L ^ 2 / (ε ^ 4 * (δ z) ^ 4)) *
                (P z w * |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) -
                  normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4) := by
            intro w hw
            simp only [S_out, Finset.mem_filter] at hw
            obtain ⟨hw_mem, hw_gt⟩ := hw
            obtain ⟨hw1, hw2, hw_le_qL⟩ := hchain w hw_mem
            have hw_le_L : ((w.1 + w.2 : ℕ) : ℝ) ≤ L := by nlinarith only [hw_le_qL, hq₀_lt1, hL_pos]
            have hFw_le : F w ≤ C_coarse * L :=
              (hcoarse w hw1 hw2).trans (mul_le_mul_of_nonneg_left hw_le_L hC_coarse.le)
            have hFw2 : (F w) ^ 2 ≤ C_coarse ^ 2 * L ^ 2 := by
              have := pow_le_pow_left₀ (hF_nn w) hFw_le 2
              rwa [mul_pow] at this
            have hang_gt : ε * δ z < |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) -
                normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| := not_le.mp hw_gt
            have hpow4 : ε ^ 4 * (δ z) ^ 4 ≤ |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) -
                normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4 := by
              have := pow_le_pow_left₀ (mul_nonneg hε_pos.le hδz_pos.le) hang_gt.le 4
              rwa [mul_pow] at this
            have hratio : (1 : ℝ) ≤ |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) -
                normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4 / (ε ^ 4 * (δ z) ^ 4) :=
              (one_le_div (by positivity)).mpr hpow4
            have h1 : (F w) ^ 2 ≤ (C_coarse ^ 2 * L ^ 2 / (ε ^ 4 * (δ z) ^ 4)) *
                |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4 := by
              have hmul := mul_le_mul_of_nonneg_left hratio (show 0 ≤ C_coarse ^ 2 * L ^ 2 by positivity)
              calc
                (F w) ^ 2 ≤ C_coarse ^ 2 * L ^ 2 := hFw2
                _ = C_coarse ^ 2 * L ^ 2 * 1 := (mul_one _).symm
                _ ≤ C_coarse ^ 2 * L ^ 2 * (|normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) -
                      normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4 / (ε ^ 4 * (δ z) ^ 4)) := hmul
                _ = (C_coarse ^ 2 * L ^ 2 / (ε ^ 4 * (δ z) ^ 4)) *
                      |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4 := by
                    ring
            have h2 := mul_le_mul_of_nonneg_left h1 (hP_nn z w)
            linarith only [h2]
          have hL_exp : L ^ 2 * L ^ (-4 / 3 : ℝ) = (L ^ (1 / 3 : ℝ)) ^ 2 := by
            rw [show L ^ 2 = L ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hL_pos,
              ← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
            norm_num
          calc
            (∑ w ∈ S_out, P z w * (F w) ^ 2)
                ≤ ∑ w ∈ S_out, (C_coarse ^ 2 * L ^ 2 / (ε ^ 4 * (δ z) ^ 4)) *
                    (P z w * |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) -
                      normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4) :=
                  Finset.sum_le_sum hterm
            _ = (C_coarse ^ 2 * L ^ 2 / (ε ^ 4 * (δ z) ^ 4)) *
                  ∑ w ∈ S_out, P z w * |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) -
                    normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4 :=
                  (Finset.mul_sum _ _ _).symm
            _ ≤ (C_coarse ^ 2 * L ^ 2 / (ε ^ 4 * (δ z) ^ 4)) *
                  ∑ w ∈ exitTargets z, P z w * |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) -
                    normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4 := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    fun w _ _ => mul_nonneg (hP_nn z w) (by positivity)
            _ ≤ (C_coarse ^ 2 * L ^ 2 / (ε ^ 4 * (δ z) ^ 4)) * (C_rec * L ^ (-4 / 3 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hang_z (by positivity)
            _ = C_coarse ^ 2 * C_rec * (L ^ 2 * L ^ (-4 / 3 : ℝ)) / (ε ^ 4 * (δ z) ^ 4) := by ring
            _ = C_coarse ^ 2 * C_rec * (L ^ (1 / 3 : ℝ)) ^ 2 / (ε ^ 4 * (δ z) ^ 4) := by rw [hL_exp]
            _ = (C_coarse * Real.sqrt C_rec / ε ^ 2 * L ^ (1 / 3 : ℝ) / (δ z) ^ 2) ^ 2 := by
                  have hsqC : (Real.sqrt C_rec) ^ 2 = C_rec := Real.sq_sqrt hC_rec.le
                  field_simp [hε_pos.ne', hδz_pos.ne']
                  rw [hsqC]
        -- Combine inner, outer, and additive recursion error.
        have hsqrt_bd :
            Real.sqrt (∑ w ∈ exitTargets z, P z w * (F w) ^ 2) ≤
              (B * (1 - ε) + C_coarse * Real.sqrt C_rec / ε ^ 2) * L ^ (1 / 3 : ℝ) / (δ z) ^ 2 := by
          have hin_nn : 0 ≤ ∑ w ∈ S_in, P z w * (F w) ^ 2 :=
            Finset.sum_nonneg fun w _ => mul_nonneg (hP_nn z w) (sq_nonneg _)
          have hout_nn : 0 ≤ ∑ w ∈ S_out, P z w * (F w) ^ 2 :=
            Finset.sum_nonneg fun w _ => mul_nonneg (hP_nn z w) (sq_nonneg _)
          have h1 : Real.sqrt (∑ w ∈ S_in, P z w * (F w) ^ 2) ≤
              B * (1 - ε) * L ^ (1 / 3 : ℝ) / (δ z) ^ 2 :=
            (Real.sqrt_le_sqrt hin_bd).trans_eq (Real.sqrt_sq (by
              have : 0 ≤ 1 - ε := by linarith only [hε_lt1]
              positivity))
          have h2 : Real.sqrt (∑ w ∈ S_out, P z w * (F w) ^ 2) ≤
              C_coarse * Real.sqrt C_rec / ε ^ 2 * L ^ (1 / 3 : ℝ) / (δ z) ^ 2 :=
            (Real.sqrt_le_sqrt hout_bd).trans_eq (Real.sqrt_sq (by positivity))
          rw [hsplit_sum]
          have hadd := real_sqrt_add_le hin_nn hout_nn
          have hsum_eq : B * (1 - ε) * L ^ (1 / 3 : ℝ) / (δ z) ^ 2 +
              C_coarse * Real.sqrt C_rec / ε ^ 2 * L ^ (1 / 3 : ℝ) / (δ z) ^ 2 =
              (B * (1 - ε) + C_coarse * Real.sqrt C_rec / ε ^ 2) * L ^ (1 / 3 : ℝ) / (δ z) ^ 2 := by
            ring
          linarith only [hadd, h1, h2, hsum_eq]
        have hadd_err : C_rec * L ^ (1 / 3 : ℝ) ≤ C_rec * L ^ (1 / 3 : ℝ) / (δ z) ^ 2 :=
          le_div_iff₀ hδz2_pos |>.mpr (mul_le_of_le_one_right (by positivity) hδz2_le1)
        have hcoeff : B * (1 - ε) + C_step ≤ B := by linarith only [hB_ind]
        have hcomb : (B * (1 - ε) + C_coarse * Real.sqrt C_rec / ε ^ 2) * L ^ (1 / 3 : ℝ) / (δ z) ^ 2 +
            C_rec * L ^ (1 / 3 : ℝ) / (δ z) ^ 2 =
            (B * (1 - ε) + C_step) * L ^ (1 / 3 : ℝ) / (δ z) ^ 2 := by
          dsimp only [C_step]; ring
        have hfinal : (B * (1 - ε) + C_step) * L ^ (1 / 3 : ℝ) / (δ z) ^ 2 ≤
            B * L ^ (1 / 3 : ℝ) / (δ z) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hL13_pos.le) hδz2_pos.le
        linarith only [hrec_z, hsqrt_bd, hadd_err, hcomb, hfinal]
  exact fun z hz1 hz2 hαz => hind (z.1 + z.2) z rfl hz1 hz2 hαz

/-! ### 3. Coarse deficit bound (`bf:eq:coarse-deficit`) and positive-part bound (`bf:eq:upper`) -/

/-- Coarse linear `L²` bound on `pointSourceDeficit` (`bf:eq:coarse-deficit`):
`F(z) ≤ C |z|_1` for all `z ∈ ℕ × ℕ`. -/
theorem pointSourceDeficit_coarse_bound (hD : D.MonotoneOnGaps) (hBI : D.BoundaryIntegrable)
    (hJ_ne : (stationaryTiltDomain μ ν).Nonempty) :
    ∃ C > 0, ∀ z : ℕ × ℕ, D.pointSourceDeficit z ≤ C * ((z.1 + z.2 : ℕ) : ℝ) := by
  obtain ⟨hps_mem, C_ps, hC_ps_pos, hC_ps⟩ := D.pointSource_memLp_two_and_coarse_bound hD hBI hJ_ne
  obtain ⟨C_f, hC_f_pos, hC_f⟩ := D.exists_shapeFunction_linear_bound hD hBI hJ_ne
  let C : ℝ := Real.sqrt (2 * C_f ^ 2 + 2 * C_ps)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C, hC_pos, fun z => ?_⟩
  let L : ℝ := ((z.1 + z.2 : ℕ) : ℝ)
  have hL_nn : 0 ≤ L := Nat.cast_nonneg _
  have hf_le : |shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))| ≤ C_f * L := by
    have h1 := hC_f ((z.1 : ℝ), (z.2 : ℝ)) (Nat.cast_nonneg z.1) (Nat.cast_nonneg z.2)
    have hL_eq : (z.1 : ℝ) + (z.2 : ℝ) = L := by dsimp [L]; push_cast; ring
    simpa only [hL_eq] using h1
  have hpt (ω : InputSite → ℝ) :
      (max (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) - D.pointSourceHeight ω z.1 z.2) 0) ^ 2 ≤
        2 * (C_f * L) ^ 2 + 2 * (D.pointSourceHeight ω z.1 z.2) ^ 2 := by
    have hmax_le : max (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) - D.pointSourceHeight ω z.1 z.2) 0 ≤
        C_f * L + |D.pointSourceHeight ω z.1 z.2| := by
      refine max_le ?_ (add_nonneg (mul_nonneg hC_f_pos.le hL_nn) (abs_nonneg _))
      linarith only [le_abs_self (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))), hf_le,
        neg_le_abs (D.pointSourceHeight ω z.1 z.2)]
    have hsq := pow_le_pow_left₀ (le_max_right _ _) hmax_le 2
    have habs_sq : |D.pointSourceHeight ω z.1 z.2| ^ 2 = (D.pointSourceHeight ω z.1 z.2) ^ 2 :=
      sq_abs _
    nlinarith only [hsq, habs_sq, sq_nonneg (C_f * L - |D.pointSourceHeight ω z.1 z.2|)]
  have hdef_mem : MemLp (fun ω => max (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) -
      D.pointSourceHeight ω z.1 z.2) 0) 2 uniformInputMeasure :=
    ((memLp_const (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)))).sub (hps_mem z.1 z.2)).pos_part
  have hint_bd : (∫ ω, (max (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) -
        D.pointSourceHeight ω z.1 z.2) 0) ^ 2 ∂uniformInputMeasure) ≤
      (2 * C_f ^ 2 + 2 * C_ps) * L ^ 2 := by
    calc
      (∫ ω, (max (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) -
            D.pointSourceHeight ω z.1 z.2) 0) ^ 2 ∂uniformInputMeasure)
          ≤ ∫ ω, (2 * (C_f * L) ^ 2 + 2 * (D.pointSourceHeight ω z.1 z.2) ^ 2) ∂uniformInputMeasure :=
            integral_mono hdef_mem.integrable_sq
              ((integrable_const _).add ((hps_mem z.1 z.2).integrable_sq.const_mul 2)) hpt
      _ = 2 * (C_f * L) ^ 2 + 2 * (∫ ω, (D.pointSourceHeight ω z.1 z.2) ^ 2 ∂uniformInputMeasure) := by
            rw [integral_add (integrable_const _) ((hps_mem z.1 z.2).integrable_sq.const_mul 2),
              integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ 2 * (C_f * L) ^ 2 + 2 * (C_ps * L ^ 2) := by linarith only [hC_ps z.1 z.2]
      _ = (2 * C_f ^ 2 + 2 * C_ps) * L ^ 2 := by ring
  unfold pointSourceDeficit
  refine (Real.sqrt_le_sqrt hint_bd).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hL_nn]

/-- Positive-part upper bound (`bf:eq:upper`): for any compact `J₀ ⊂ 𝒥`, there exists `C > 0`
such that for every `z ∈ ℤ_{>0}^2` with `z.1 / z.2 ∈ χ(J₀)`,
`𝔼[(H□_{o+z} - 𝔣(z))_+^2] ≤ C |z|_1^{2/3}`. -/
theorem pointSource_positive_part_bound
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hPC : D.PolymerConvexOnGaps)
    (hBI : D.BoundaryIntegrable)
    {J₀ : Set ℝ} (hJ₀_comp : IsCompact J₀) (hJ₀_sub : J₀ ⊆ stationaryTiltDomain μ ν) :
    ∃ C > 0, ∀ z : ℕ × ℕ, 0 < z.1 → 0 < z.2 →
      (z.1 : ℝ) / (z.2 : ℝ) ∈ characteristicRatio μ ν '' J₀ →
      (∫ ω, (max (D.pointSourceHeight ω z.1 z.2 -
        shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) 0) ^ 2 ∂uniformInputMeasure) ≤
        C * ((z.1 + z.2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
  have hAPC := hPC.approxPolymerConvexOnGaps
  have hD := hPC.monotoneOnGaps
  obtain ⟨C_stat, hC_stat_pos, hstat_in⟩ :=
    D.exists_uniform_stationary_input hnμ hnν hPC hJ₀_comp hJ₀_sub (A := 0) le_rfl
  refine ⟨C_stat, hC_stat_pos, fun z hz1 hz2 ⟨s, hs_J₀, hs_ratio⟩ => ?_⟩
  have hs_dom : s ∈ stationaryTiltDomain μ ν := hJ₀_sub hs_J₀
  have hps_mem := (D.pointSource_memLp_two_and_coarse_bound hD hBI ⟨s, hs_dom⟩).1 z.1 z.2
  have hz1_r : (0 : ℝ) < (z.1 : ℝ) := by exact_mod_cast hz1
  have hz2_r : (0 : ℝ) < (z.2 : ℝ) := by exact_mod_cast hz2
  have hz_sec : ((z.1 : ℝ), (z.2 : ℝ)) ∈ characteristicSector μ ν := ⟨hz1_r, hz2_r, s, hs_dom, hs_ratio⟩
  have hs_eq : s = characteristicTilt μ ν ((z.1 : ℝ), (z.2 : ℝ)) :=
    (D.characteristicTilt_spec hnμ hnν hAPC hz_sec).2.2.2 s hs_dom hs_ratio
  have hf_eq : shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) =
      shapeLinear μ ν s ((z.1 : ℝ), (z.2 : ℝ)) := by
    rw [hs_eq]; exact (D.shapeFunction_eq_shapeLinear_characteristicTilt hnμ hnν hAPC hz_sec).1
  have hΔ_zero : cgfImbalance μ ν s z.1 z.2 = 0 := by
    have h1 := (D.characteristicTilt_spec hnμ hnν hAPC hz_sec).2.2.1
    rw [← hs_eq] at h1
    simpa only [cgfImbalance, realImbalance] using h1
  have hΔ_le : |cgfImbalance μ ν s z.1 z.2| ≤ 0 * ((z.1 : ℝ) + (z.2 : ℝ)) ^ (2 / 3 : ℝ) := by
    rw [hΔ_zero, abs_zero, zero_mul]
  have hvar_bd : D.coupledHeightVariance s (-s) z.1 z.2 ≤ C_stat * ((z.1 : ℝ) + (z.2 : ℝ)) ^ (2 / 3 : ℝ) :=
    (hstat_in hs_J₀ z.1 z.2 hΔ_le).2.1
  -- Domination `H□_{o+z} ≤ H^{(s,-s)}_{o+z} - H^{(s,-s)}_o` a.s.
  let U : (InputSite → ℝ) → ℝ := fun ω =>
    D.coupledHeight s (-s) ω (1 + z.1) (1 + z.2) - D.coupledHeight s (-s) ω 1 1
  have hU_id : IdentDistrib U (fun ω => D.coupledHeight s (-s) ω z.1 z.2)
      uniformInputMeasure uniformInputMeasure :=
    (D.coupledHeight_recentered_identDistrib hs_dom).comp (measurable_pi_apply z)
  have hU_mem : MemLp U 2 uniformInputMeasure :=
    hU_id.memLp_iff.mpr (D.memLp_coupledHeight_oppositeTilt hs_dom z.1 z.2)
  have hpos_mem : MemLp (fun ω => max (D.pointSourceHeight ω z.1 z.2 -
      shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) 0) 2 uniformInputMeasure :=
    (hps_mem.sub (memLp_const _)).pos_part
  have hpt_ae : ∀ᵐ ω ∂uniformInputMeasure,
      (max (D.pointSourceHeight ω z.1 z.2 - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) 0) ^ 2 ≤
        (U ω - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) ^ 2 := by
    filter_upwards [D.pointSource_domination hD hBI hs_dom] with ω hdom
    have hle : D.pointSourceHeight ω z.1 z.2 - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) ≤
        U ω - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) := by linarith only [hdom z.1 z.2]
    have hmax : max (D.pointSourceHeight ω z.1 z.2 - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) 0 ≤
        |U ω - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))| :=
      max_le (hle.trans (le_abs_self _)) (abs_nonneg _)
    have hsq := pow_le_pow_left₀ (le_max_right _ _) hmax 2
    rwa [sq_abs] at hsq
  have hmean : (∫ ω, D.coupledHeight s (-s) ω z.1 z.2 ∂uniformInputMeasure) =
      shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) := by
    rw [hf_eq]
    simpa only [tiltedMeanPhi, shapeLinear] using (D.integral_coupledHeight_oppositeTilt hs_dom z.1 z.2).2
  have hU_sq_eq : (∫ ω, (U ω - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) ^ 2 ∂uniformInputMeasure) =
      D.coupledHeightVariance s (-s) z.1 z.2 := by
    have hm : Measurable (fun x : ℝ => (x - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) ^ 2) :=
      (measurable_id.sub measurable_const).pow_const 2
    have hcomp_eq : (∫ ω, (U ω - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) ^ 2 ∂uniformInputMeasure) =
        ∫ ω, (D.coupledHeight s (-s) ω z.1 z.2 - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) ^ 2
          ∂uniformInputMeasure :=
      (hU_id.comp hm).integral_eq
    rw [hcomp_eq, ← hmean,
      ← variance_eq_integral (D.measurable_coupledHeight s (-s) z.1 z.2).aemeasurable]
  have hL_cast : ((z.1 + z.2 : ℕ) : ℝ) = (z.1 : ℝ) + (z.2 : ℝ) := by push_cast; ring
  calc
    (∫ ω, (max (D.pointSourceHeight ω z.1 z.2 -
          shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) 0) ^ 2 ∂uniformInputMeasure)
        ≤ ∫ ω, (U ω - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) ^ 2 ∂uniformInputMeasure :=
          integral_mono_ae hpos_mem.integrable_sq (hU_mem.sub (memLp_const _)).integrable_sq hpt_ae
    _ = D.coupledHeightVariance s (-s) z.1 z.2 := hU_sq_eq
    _ ≤ C_stat * ((z.1 : ℝ) + (z.2 : ℝ)) ^ (2 / 3 : ℝ) := hvar_bd
    _ = C_stat * ((z.1 + z.2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by rw [hL_cast]

/-! ### 4. Complete point-source fluctuation theorem (`bf:thm:main`) -/

/-- Theorem `bf:thm:main` (`bf:eq:main`): under nondegenerate laws `μ, ν`, `(PC)`, `(BI)`, and
nonempty `𝒥 = stationaryTiltDomain μ ν` (not necessarily containing `0`), for every compact
`J₀ ⊂ 𝒥` (in particular every nontrivial compact interval `J₀ = [s₁, s₂] ⊂ 𝒥`), there exist
`C > 0` and `L₀ : ℕ` such that for every `z ∈ ℤ_{>0}^2` with `|z|_1 ≥ L₀` and `z.1 / z.2 ∈ χ(J₀)`:
1. `H□_{o+z}` is square integrable (`MemLp · 2 uniformInputMeasure`),
2. `𝔼[(H□_{o+z} - 𝔣(z))^2] ≤ C |z|_1^{2/3}` (full mean-square error including bias),
3. `Var(H□_{o+z}) ≤ C |z|_1^{2/3}`. -/
theorem pointSource_shape_bound
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hPC : D.PolymerConvexOnGaps)
    (hBI : D.BoundaryIntegrable)
    (hJ_ne : (stationaryTiltDomain μ ν).Nonempty)
    {J₀ : Set ℝ} (hJ₀_comp : IsCompact J₀) (hJ₀_sub : J₀ ⊆ stationaryTiltDomain μ ν) :
    ∃ C > 0, ∃ L₀ : ℕ, ∀ z : ℕ × ℕ, 0 < z.1 → 0 < z.2 → L₀ ≤ z.1 + z.2 →
      (z.1 : ℝ) / (z.2 : ℝ) ∈ characteristicRatio μ ν '' J₀ →
      MemLp (fun ω => D.pointSourceHeight ω z.1 z.2) 2 uniformInputMeasure ∧
      (∫ ω, (D.pointSourceHeight ω z.1 z.2 -
        shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) ^ 2 ∂uniformInputMeasure) ≤
        C * ((z.1 + z.2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ∧
      Var[fun ω => D.pointSourceHeight ω z.1 z.2; uniformInputMeasure] ≤
        C * ((z.1 + z.2 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
  have hAPC := hPC.approxPolymerConvexOnGaps
  have hD := hPC.monotoneOnGaps
  rcases J₀.eq_empty_or_nonempty with rfl | hJ₀_ne
  · exact ⟨1, zero_lt_one, 1, fun _ _ _ _ h => False.elim (by simp at h)⟩
  -- Enclose `J₀` inside a compact interval `J₁ = [s_lo - δ, s_hi + δ] ⊂ 𝒥` with strict margin.
  obtain ⟨s_lo, s_hi, δ_t, hlo_hi, hδ_t, hJ₀_in_Icc, hmargin⟩ :=
    exists_Icc_margin_of_compact_stationaryTiltDomain hJ₀_comp hJ₀_ne hJ₀_sub
  let J₁ : Set ℝ := Icc (s_lo - δ_t) (s_hi + δ_t)
  have hJ₁_comp : IsCompact J₁ := isCompact_Icc
  have hJ₁_sub : J₁ ⊆ stationaryTiltDomain μ ν := fun r hr =>
    hmargin ⟨by linarith only [hr.1, hδ_t], by linarith only [hr.2, hδ_t]⟩
  have hanti_χ := D.strictAntiOn_characteristicRatio hnμ hnν hAPC
  have hυ_anti : StrictAntiOn (normalizedCharacteristicAngle μ ν) (stationaryTiltDomain μ ν) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    have hχ1 := characteristicRatio_pos hnμ hnν hr₁
    have hχ2 := characteristicRatio_pos hnμ hnν hr₂
    have hχlt := hanti_χ hr₁ hr₂ hlt
    unfold normalizedCharacteristicAngle
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hχ1, hχ2, hχlt]
  -- Define enlarged compact direction interval `K = [υ(s_hi + δ_t/2), υ(s_lo - δ_t/2)] ⊂ υ(int J₁)`.
  let t_lo : ℝ := s_lo - δ_t / 2
  let t_hi : ℝ := s_hi + δ_t / 2
  have ht_lo_int : t_lo ∈ interior J₁ := by
    rw [interior_Icc]
    exact ⟨by dsimp [t_lo]; linarith only [hδ_t], by dsimp [t_lo]; linarith only [hlo_hi, hδ_t]⟩
  have ht_hi_int : t_hi ∈ interior J₁ := by
    rw [interior_Icc]
    exact ⟨by dsimp [t_hi]; linarith only [hlo_hi, hδ_t], by dsimp [t_hi]; linarith only [hδ_t]⟩
  have ht_lt : t_lo < t_hi := by dsimp [t_lo, t_hi]; linarith only [hlo_hi, hδ_t]
  let k_lo : ℝ := normalizedCharacteristicAngle μ ν t_hi
  let k_hi : ℝ := normalizedCharacteristicAngle μ ν t_lo
  have hk_lt : k_lo < k_hi :=
    hυ_anti (hJ₁_sub (interior_subset ht_lo_int)) (hJ₁_sub (interior_subset ht_hi_int)) ht_lt
  have hk_01 : Icc k_lo k_hi ⊆ Ioo (0 : ℝ) 1 := by
    intro y hy
    have hχ_hi := characteristicRatio_pos hnμ hnν (hJ₁_sub (interior_subset ht_hi_int))
    have hχ_lo := characteristicRatio_pos hnμ hnν (hJ₁_sub (interior_subset ht_lo_int))
    have hlo_pos : 0 < k_lo := by dsimp [k_lo, normalizedCharacteristicAngle]; positivity
    have hhi_lt1 : k_hi < 1 := by
      dsimp [k_hi, normalizedCharacteristicAngle]
      exact (div_lt_one (by positivity)).mpr (by linarith only [hχ_lo])
    exact ⟨lt_of_lt_of_le hlo_pos hy.1, lt_of_le_of_lt hy.2 hhi_lt1⟩
  have hk_in : Icc k_lo k_hi ⊆ normalizedCharacteristicAngle μ ν '' interior J₁ := by
    intro y hy
    have hseg : Icc t_lo t_hi ⊆ interior J₁ := fun r hr => by
      rw [interior_Icc]
      exact ⟨by dsimp [t_lo] at hr; linarith only [hr.1, hδ_t],
        by dsimp [t_hi] at hr; linarith only [hr.2, hδ_t]⟩
    have hcont : ContinuousOn (normalizedCharacteristicAngle μ ν) (Icc t_lo t_hi) := fun r hr => by
      have hc := (hasDerivAt_characteristicRatio hnμ hnν (hJ₁_sub (interior_subset (hseg hr)))).1.continuousAt
      have hpos : 0 < 1 + characteristicRatio μ ν r :=
        add_pos zero_lt_one (characteristicRatio_pos hnμ hnν (hJ₁_sub (interior_subset (hseg hr))))
      exact (hc.div (continuousAt_const.add hc) hpos.ne').continuousWithinAt
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' ht_lt.le hcont hy
    exact ⟨r, hseg hr_mem, hr_eq⟩
  -- Positive uniform angular margin `δ₀ > 0` between `υ(J₀)` and `Kᶜ`.
  have hυ_s_hi_gt : k_lo < normalizedCharacteristicAngle μ ν s_hi :=
    hυ_anti (hJ₁_sub ⟨by linarith only [hlo_hi, hδ_t], by linarith only [hδ_t]⟩)
      (hJ₁_sub (interior_subset ht_hi_int)) (by dsimp [t_hi]; linarith only [hδ_t])
  have hυ_s_lo_lt : normalizedCharacteristicAngle μ ν s_lo < k_hi :=
    hυ_anti (hJ₁_sub (interior_subset ht_lo_int))
      (hJ₁_sub ⟨by linarith only [hδ_t], by linarith only [hlo_hi, hδ_t]⟩)
      (by dsimp [t_lo]; linarith only [hδ_t])
  let δ₀ : ℝ := min (normalizedCharacteristicAngle μ ν s_hi - k_lo)
    (k_hi - normalizedCharacteristicAngle μ ν s_lo)
  have hδ₀_pos : 0 < δ₀ := lt_min (sub_pos.mpr hυ_s_hi_gt) (sub_pos.mpr hυ_s_lo_lt)
  -- Assemble coarse bound, `bf:lem:recursion`, `deterministic_sector_induction`, and `bf:eq:upper`.
  obtain ⟨C_coarse, hC_coarse_pos, hcoarse_all⟩ := D.pointSourceDeficit_coarse_bound hD hBI hJ_ne
  obtain ⟨C_rec, hC_rec_pos, L_star, q₀, hq₀_pos, hq₀_lt1, hrec_all⟩ :=
    D.exists_pointSource_deficit_recursion hnμ hnν hPC hBI hJ₁_comp hJ₁_sub hk_lt.le hk_01 hk_in
  obtain ⟨B, hB_pos, hB_ind⟩ := deterministic_sector_induction
    (F := D.pointSourceDeficit) (P := D.cutKernel hD)
    hk_lt hk_01 hC_coarse_pos hC_rec_pos hq₀_pos hq₀_lt1
    D.pointSourceDeficit_nonneg (D.cutKernel_nonneg hD)
    (fun z => (D.sum_cutKernel_exitTargets hD z).le)
    (fun z _ _ => hcoarse_all z)
    (fun z hz1 hz2 hα hL => by
      obtain ⟨h1, h2, h3⟩ := hrec_all z hz1 hz2 hα hL
      exact ⟨fun w hw => ⟨(h1 w hw).1, (h1 w hw).2.1, (h1 w hw).2.2.2⟩, h2, h3⟩)
  obtain ⟨C_pos, hC_pos_pos, hpos_bd⟩ :=
    D.pointSource_positive_part_bound hnμ hnν hPC hBI hJ₀_comp hJ₀_sub
  have hps_mem_all := (D.pointSource_memLp_two_and_coarse_bound hD hBI hJ_ne).1
  let C_total : ℝ := C_pos + (B / δ₀ ^ 2) ^ 2
  have hC_total_pos : 0 < C_total := by dsimp [C_total]; positivity
  refine ⟨C_total, hC_total_pos, 1, fun z hz1 hz2 _ hratio => ?_⟩
  obtain ⟨s, hs_J₀, hs_ratio⟩ := hratio
  have hs_Icc : s ∈ Icc s_lo s_hi := hJ₀_in_Icc hs_J₀
  have hα_eq : normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) = normalizedCharacteristicAngle μ ν s := by
    have hz2_r : (0 : ℝ) < (z.2 : ℝ) := by exact_mod_cast hz2
    have hsum_r : (0 : ℝ) < (z.1 : ℝ) + (z.2 : ℝ) := by positivity
    unfold normalizedAngle normalizedCharacteristicAngle
    rw [hs_ratio]
    field_simp [hz2_r.ne', hsum_r.ne']
    ring
  have hυ_lo : normalizedCharacteristicAngle μ ν s_hi ≤ normalizedCharacteristicAngle μ ν s := by
    rcases hs_Icc.2.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hυ_anti (hJ₀_sub hs_J₀) (hJ₁_sub ⟨by linarith only [hlo_hi, hδ_t], by linarith only [hδ_t]⟩) hlt).le
  have hυ_hi : normalizedCharacteristicAngle μ ν s ≤ normalizedCharacteristicAngle μ ν s_lo := by
    rcases hs_Icc.1.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hυ_anti (hJ₁_sub ⟨by linarith only [hδ_t], by linarith only [hlo_hi, hδ_t]⟩) (hJ₀_sub hs_J₀) hlt).le
  have hα_in : normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) ∈ Ioo k_lo k_hi := by
    rw [hα_eq]
    exact ⟨lt_of_lt_of_le hυ_s_hi_gt hυ_lo, lt_of_le_of_lt hυ_hi hυ_s_lo_lt⟩
  have hδ_ge : δ₀ ≤ min (normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) - k_lo)
      (k_hi - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))) := by
    rw [hα_eq]
    exact le_min (le_trans (min_le_left _ _) (by linarith only [hυ_lo]))
      (le_trans (min_le_right _ _) (by linarith only [hυ_hi]))
  let L : ℝ := ((z.1 + z.2 : ℕ) : ℝ)
  have hL_pos : 0 < L := by dsimp [L]; exact_mod_cast (by omega : 0 < z.1 + z.2)
  have hL13_sq : (L ^ (1 / 3 : ℝ)) ^ 2 = L ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hneg_sqrt : D.pointSourceDeficit z ≤ (B / δ₀ ^ 2) * L ^ (1 / 3 : ℝ) := by
    have h1 := hB_ind z hz1 hz2 hα_in
    have hδ2 : δ₀ ^ 2 ≤ (min (normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) - k_lo)
        (k_hi - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)))) ^ 2 :=
      pow_le_pow_left₀ hδ₀_pos.le hδ_ge 2
    calc
      D.pointSourceDeficit z
          ≤ B * L ^ (1 / 3 : ℝ) / (min (normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) - k_lo)
              (k_hi - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)))) ^ 2 := h1
      _ ≤ B * L ^ (1 / 3 : ℝ) / δ₀ ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδ₀_pos) hδ2
      _ = (B / δ₀ ^ 2) * L ^ (1 / 3 : ℝ) := by ring
  have hneg_sq : (∫ ω, (max (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) -
        D.pointSourceHeight ω z.1 z.2) 0) ^ 2 ∂uniformInputMeasure) ≤
      (B / δ₀ ^ 2) ^ 2 * L ^ (2 / 3 : ℝ) := by
    have hnn : 0 ≤ ∫ ω, (max (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) -
        D.pointSourceHeight ω z.1 z.2) 0) ^ 2 ∂uniformInputMeasure := integral_nonneg fun _ => sq_nonneg _
    have hsq := pow_le_pow_left₀ (D.pointSourceDeficit_nonneg z) hneg_sqrt 2
    unfold pointSourceDeficit at hsq
    rw [Real.sq_sqrt hnn, mul_pow, hL13_sq] at hsq
    exact hsq
  have hpos_sq := hpos_bd z hz1 hz2 ⟨s, hs_J₀, hs_ratio⟩
  -- Combine positive and negative parts: `x^2 = (max x 0)^2 + (max (-x) 0)^2`.
  have hsplit (ω : InputSite → ℝ) :
      (D.pointSourceHeight ω z.1 z.2 - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) ^ 2 =
        (max (D.pointSourceHeight ω z.1 z.2 - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) 0) ^ 2 +
        (max (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) - D.pointSourceHeight ω z.1 z.2) 0) ^ 2 := by
    rcases le_total (D.pointSourceHeight ω z.1 z.2) (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) with h | h
    · rw [max_eq_right (by linarith only [h]), max_eq_left (by linarith only [h])]; ring
    · rw [max_eq_left (by linarith only [h]), max_eq_right (by linarith only [h])]; ring
  have hpos_mem : MemLp (fun ω => max (D.pointSourceHeight ω z.1 z.2 -
      shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) 0) 2 uniformInputMeasure :=
    ((hps_mem_all z.1 z.2).sub (memLp_const _)).pos_part
  have hneg_mem : MemLp (fun ω => max (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) -
      D.pointSourceHeight ω z.1 z.2) 0) 2 uniformInputMeasure :=
    ((memLp_const _).sub (hps_mem_all z.1 z.2)).pos_part
  have hmse : (∫ ω, (D.pointSourceHeight ω z.1 z.2 -
        shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) ^ 2 ∂uniformInputMeasure) ≤
      C_total * L ^ (2 / 3 : ℝ) := by
    rw [show (fun ω => (D.pointSourceHeight ω z.1 z.2 - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) ^ 2) =
        fun ω => (max (D.pointSourceHeight ω z.1 z.2 - shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ))) 0) ^ 2 +
          (max (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) - D.pointSourceHeight ω z.1 z.2) 0) ^ 2 from
        funext hsplit,
      integral_add hpos_mem.integrable_sq hneg_mem.integrable_sq]
    dsimp [C_total]; linarith only [hpos_sq, hneg_sq]
  refine ⟨hps_mem_all z.1 z.2, hmse,
    (variance_le_integral_sub_sq (hps_mem_all z.1 z.2) _).trans hmse⟩

end LatticeGrowth.ConditionalUpdate
