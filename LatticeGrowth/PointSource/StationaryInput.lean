module

public import LatticeGrowth.PointSource.VerticalExit
public import LatticeGrowth.Stationary.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact-uniform stationary inputs for point-source growth (`bf:lem:stationary-input`)

Under nondegeneracy of both boundary laws and exact polymer convexity `(PC)`, for any compact
subset `J₁ ⊂ 𝒥 = stationaryTiltDomain μ ν` (which need not contain `0`) and any `A ≥ 0`, this
module proves Lemma `bf:lem:stationary-input`: there exists a single constant `C > 0` such that
for every `s ∈ J₁` and all `m, n : ℕ` with `|Δ_s(m, n)| ≤ A (m + n)^{2/3}`,
1. `Var(H^{(s,-s)}_{m,n}) ≤ C (m + n)^{2/3}`, and
2. `𝔼[𝔼_{Q^{(s,-s)}_{m,n}}[(τ_X + τ_Y)^4]] ≤ C (m + n)^{8/3}`.

No boundary integrability `(BI)` or zero-tilt membership `0 ∈ 𝒥` is assumed.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (D : ConditionalUpdate μ ν)

/-- Square integrability of the opposite-tilted common-uniform stationary height at any interior
tilt `s ∈ 𝒥` (`bf:lem:stationary-input`). -/
theorem memLp_coupledHeight_oppositeTilt {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) (m n : ℕ) :
    MemLp (fun ω => D.coupledHeight s (-s) ω m n) 2 uniformInputMeasure := by
  obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  have hμ_exp : Integrable (fun x => Real.exp (s * x)) μ :=
    interior_subset (s := integrableExpSet id μ) hsμ
  have hν_exp : Integrable (fun y => Real.exp (-s * y)) ν :=
    interior_subset (s := integrableExpSet id ν) hsν
  have : IsProbabilityMeasure (μ.tilted (fun x => s * x)) := isProbabilityMeasure_tilted hμ_exp
  have : IsProbabilityMeasure (ν.tilted (fun y => -s * y)) := isProbabilityMeasure_tilted hν_exp
  have hcov := (D.oppositeTilt s hμ_exp hν_exp).height_covariance
    (memLp_tilted_mul hsμ 2) (memLp_tilted_mul hsν 2) m n
  exact hcov.1.comp_measurePreserving (measurePreserving_boundaryQuantileEnvironment
    (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Any nonempty compact subset `J₁` of the open convex set `stationaryTiltDomain μ ν` is contained
in an enlarged compact interval `[s_lo - 2δ, s_hi + 2δ] ⊆ stationaryTiltDomain μ ν` with `δ > 0`. -/
theorem exists_Icc_margin_of_compact_stationaryTiltDomain {J₁ : Set ℝ}
    (hJ₁_comp : IsCompact J₁) (hJ₁_ne : J₁.Nonempty)
    (hJ₁_sub : J₁ ⊆ stationaryTiltDomain μ ν) :
    ∃ s_lo s_hi δ : ℝ, s_lo ≤ s_hi ∧ 0 < δ ∧
      J₁ ⊆ Icc s_lo s_hi ∧ Icc (s_lo - 2 * δ) (s_hi + 2 * δ) ⊆ stationaryTiltDomain μ ν := by
  obtain ⟨s_lo, hs_lo_mem, hs_lo_min⟩ := hJ₁_comp.exists_isMinOn hJ₁_ne continuousOn_id
  obtain ⟨s_hi, hs_hi_mem, hs_hi_max⟩ := hJ₁_comp.exists_isMaxOn hJ₁_ne continuousOn_id
  have hlo_le_hi : s_lo ≤ s_hi := isMinOn_iff.mp hs_lo_min s_hi hs_hi_mem
  have hsub : J₁ ⊆ Icc s_lo s_hi := fun s hs =>
    ⟨isMinOn_iff.mp hs_lo_min s hs, isMaxOn_iff.mp hs_hi_max s hs⟩
  have hIcc_sub : Icc s_lo s_hi ⊆ stationaryTiltDomain μ ν := by
    intro s hs
    have hconv := convex_stationaryTiltDomain μ ν
    exact hconv.ordConnected.out (hJ₁_sub hs_lo_mem) (hJ₁_sub hs_hi_mem) hs
  have hopen : IsOpen (stationaryTiltDomain μ ν) := isOpen_interior
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hopen s_lo (hJ₁_sub hs_lo_mem)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hopen s_hi (hJ₁_sub hs_hi_mem)
  let δ : ℝ := min δ₁ δ₂ / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨s_lo, s_hi, δ, hlo_le_hi, hδ, hsub, ?_⟩
  have hlo' : s_lo - 2 * δ ∈ stationaryTiltDomain μ ν := by
    apply hball₁
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : 2 * δ < δ₁ := by dsimp [δ]; linarith [min_le_left δ₁ δ₂]
    rw [show s_lo - 2 * δ - s_lo = -(2 * δ) by ring, abs_neg, abs_of_pos (by positivity)]
    exact h1
  have hhi' : s_hi + 2 * δ ∈ stationaryTiltDomain μ ν := by
    apply hball₂
    rw [Metric.mem_ball, Real.dist_eq]
    have h2 : 2 * δ < δ₂ := by dsimp [δ]; linarith [min_le_right δ₁ δ₂]
    rw [show s_hi + 2 * δ - s_hi = 2 * δ by ring, abs_of_pos (by positivity)]
    exact h2
  intro s hs
  exact (convex_stationaryTiltDomain μ ν).ordConnected.out hlo' hhi' hs

/-- Compact-interval form of Lemma `bf:lem:stationary-input`: given `[s_lo, s_hi]` with interior
margin `δ > 0` inside `stationaryTiltDomain μ ν` and `A ≥ 0`, one constant `C > 0` bounds both
`Var(H^{(s,-s)}_{m,n}) ≤ C (m + n)^{2/3}` and
`𝔼[𝔼_{Q^{(s,-s)}_{m,n}}[(τ_X + τ_Y)^4]] ≤ C (m + n)^{8/3}` for all `s ∈ [s_lo, s_hi]` and
`m, n : ℕ` with `|Δ_s(m, n)| ≤ A (m + n)^{2/3}`. -/
theorem exists_uniform_stationary_input_of_Icc
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hPC : D.PolymerConvexOnGaps)
    {s_lo s_hi δ A : ℝ} (hslo_hi : s_lo ≤ s_hi) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hJ : Icc (s_lo - 2 * δ) (s_hi + 2 * δ) ⊆ stationaryTiltDomain μ ν) :
    ∃ C > 0,
      ∀ {s : ℝ}, s ∈ Icc s_lo s_hi →
      ∀ (m n : ℕ),
        |cgfImbalance μ ν s m n| ≤ A * ((m : ℝ) + (n : ℝ)) ^ (2 / 3 : ℝ) →
        MemLp (fun ω => D.coupledHeight s (-s) ω m n) 2 uniformInputMeasure ∧
        D.coupledHeightVariance s (-s) m n ≤ C * ((m : ℝ) + (n : ℝ)) ^ (2 / 3 : ℝ) ∧
        Integrable
          (fun ω => ∫ p, (((p.exit.1 : ℝ) + (p.exit.2 : ℝ)) ^ 4)
            ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
          uniformInputMeasure ∧
        (∫ ω, ∫ p, (((p.exit.1 : ℝ) + (p.exit.2 : ℝ)) ^ 4)
            ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure) ≤
          C * ((m : ℝ) + (n : ℝ)) ^ (8 / 3 : ℝ) := by
  have hsub_base : Icc s_lo s_hi ⊆ Icc (s_lo - 2 * δ) (s_hi + 2 * δ) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨Cx, hCx_pos, hx4⟩ := D.exact_exit_fourth_moment_le_of_Icc hnμ hPC hslo_hi hδ hA hJ
  obtain ⟨Cy, hCy_pos, hy4⟩ := D.exact_vertical_exit_fourth_moment_le_of_Icc hnν hPC hslo_hi hδ hA hJ
  obtain ⟨Cerr, hCerr_nn, hve⟩ :=
    exists_uniform_tilted_variance_exit_lengths (D := D) hPC.convexOnGaps isCompact_Icc
      (hsub_base.trans hJ)
  have hcont_μ2 : ContinuousOn (iteratedDeriv 2 (cgf id μ)) (Icc s_lo s_hi) := fun s hs =>
    (analyticOnNhd_iteratedDeriv_cgf id μ 2 s
      ((mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ (hsub_base hs))).1)).continuousAt.continuousWithinAt
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn ⟨s_lo, le_rfl, hslo_hi⟩ hcont_μ2
  let Vmax : ℝ := max 0 (iteratedDeriv 2 (cgf id μ) s_max)
  have hVmax_nn : 0 ≤ Vmax := le_max_left _ _
  have hVmax_ge : ∀ s ∈ Icc s_lo s_hi, iteratedDeriv 2 (cgf id μ) s ≤ Vmax :=
    fun s hs => (isMaxOn_iff.mp hs_max s hs).trans (le_max_right _ _)
  let C_var : ℝ := A + 2 * Vmax * (1 + Cx) + Cerr
  let C_out : ℝ := max (Cx + Cy) C_var
  have hC_out_pos : 0 < C_out :=
    lt_of_lt_of_le (by positivity : 0 < Cx + Cy) (le_max_left _ _)
  refine ⟨C_out, hC_out_pos, ?_⟩
  intro s hs m n hΔ
  obtain ⟨hint_x, hbd_x⟩ := hx4 hs m n hΔ
  obtain ⟨hint_y, hbd_y⟩ := hy4 hs m n hΔ
  -- Identify `(τ_X + τ_Y)^4 = τ_X^4 + τ_Y^4` using `τ_X * τ_Y = 0` (`UpRightPath.exit_on_axes`).
  have hsum4_eq (ω : InputSite → ℝ) :
      (∫ p, (((p.exit.1 : ℝ) + (p.exit.2 : ℝ)) ^ 4)
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n) =
      (∫ p, ((p.exit.1 : ℝ) ^ 4) ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n) +
      (∫ p, ((p.exit.2 : ℝ) ^ 4) ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n) := by
    rw [← integral_add Integrable.of_finite Integrable.of_finite]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    rcases p.exit_on_axes with ⟨_, h0⟩ | ⟨h0, _⟩ <;> simp [h0]
  have hint_xy : Integrable
      (fun ω => ∫ p, (((p.exit.1 : ℝ) + (p.exit.2 : ℝ)) ^ 4)
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
      uniformInputMeasure := by
    simp_rw [hsum4_eq]
    exact hint_x.add hint_y
  have hbd_xy :
      (∫ ω, ∫ p, (((p.exit.1 : ℝ) + (p.exit.2 : ℝ)) ^ 4)
        ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure) ≤
        C_out * ((m : ℝ) + (n : ℝ)) ^ (8 / 3 : ℝ) := by
    simp_rw [hsum4_eq]
    rw [integral_add hint_x hint_y]
    have hsum : (Cx + Cy) * ((m : ℝ) + (n : ℝ)) ^ (8 / 3 : ℝ) ≤
        C_out * ((m : ℝ) + (n : ℝ)) ^ (8 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  refine ⟨D.memLp_coupledHeight_oppositeTilt (hJ (hsub_base hs)) m n, ?_, hint_xy, hbd_xy⟩
  -- Variance upper bound via horizontal exit mean and `exists_uniform_tilted_variance_exit_lengths`.
  by_cases hmn0 : m + n = 0
  · have hm0 : m = 0 := Nat.eq_zero_of_add_eq_zero_right hmn0
    have hn0 : n = 0 := Nat.eq_zero_of_add_eq_zero_left hmn0
    subst hm0; subst hn0
    have hzero : (fun ω => D.inputHeight (boundaryQuantileEnvironment
        (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)) ω) 0 0) = 0 := by
      funext ω; exact D.coupledHeight_origin s (-s) ω
    change Var[fun ω => D.inputHeight (boundaryQuantileEnvironment
        (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)) ω) 0 0; uniformInputMeasure] ≤ _
    rw [hzero, variance_zero]
    positivity
  · let L : ℝ := (m : ℝ) + (n : ℝ)
    have hL_ge1 : (1 : ℝ) ≤ L := by
      have : 1 ≤ m + n := Nat.one_le_iff_ne_zero.mpr hmn0
      dsimp [L]; exact_mod_cast this
    have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
    have hL23_pos : 0 < L ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hL_pos _
    -- Bound horizontal exit mean `e_X ≤ (1 + Cx) L^{2/3}` via `x / t ≤ 1 + (x / t)^4`.
    have heX_le : D.coupledAnnealedExit hPC.convexOnGaps.monotoneOnGaps s (-s) (m := m) (n := n)
        (fun p => p.exit.1) ≤ (1 + Cx) * L ^ (2 / 3 : ℝ) := by
      have hm_eq : hPC.convexOnGaps.monotoneOnGaps = hPC.monotoneOnGaps := Subsingleton.elim _ _
      rw [hm_eq]
      unfold coupledAnnealedExit
      have hpt_ω (ω : InputSite → ℝ) :
          (∫ p, (p.exit.1 : ℝ) ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n) ≤
            L ^ (2 / 3 : ℝ) + (L ^ (2 : ℝ))⁻¹ *
              (∫ p, ((p.exit.1 : ℝ) ^ 4) ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n) := by
        let Q := D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n
        have hpt_p (p : UpRightPath m n) :
            (p.exit.1 : ℝ) ≤ L ^ (2 / 3 : ℝ) + (L ^ (2 : ℝ))⁻¹ * (p.exit.1 : ℝ) ^ 4 := by
          let u : ℝ := (p.exit.1 : ℝ) / L ^ (2 / 3 : ℝ)
          have hu_nn : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hL23_pos.le
          have hu_le : u ≤ 1 + u ^ 4 := by
            rcases le_total u 1 with h1 | h1
            · linarith [pow_nonneg hu_nn 4]
            · have h2 : u ≤ u ^ 2 := by nlinarith
              have h4 : u ^ 2 ≤ u ^ 4 := by nlinarith
              linarith
          have hmul := mul_le_mul_of_nonneg_left hu_le hL23_pos.le
          have hL2 : (L ^ (2 / 3 : ℝ)) ^ 3 = L ^ (2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
            norm_num
          have h1 : L ^ (2 / 3 : ℝ) * u = (p.exit.1 : ℝ) := by
            dsimp [u]; field_simp [hL23_pos.ne']
          have h2 : L ^ (2 / 3 : ℝ) * u ^ 4 = (L ^ (2 : ℝ))⁻¹ * (p.exit.1 : ℝ) ^ 4 := by
            dsimp [u]
            rw [div_pow, ← hL2]
            field_simp [hL23_pos.ne']
          linarith
        have hmono := integral_mono (μ := Q) Integrable.of_finite Integrable.of_finite hpt_p
        rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
          probReal_univ, one_smul, integral_const_mul] at hmono
        exact hmono
      have hmeas_1 : Measurable (fun ω => ∫ p, (p.exit.1 : ℝ)
          ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n) :=
        (measurable_integral_quenchedPathMeasure (fun p : UpRightPath m n => (p.exit.1 : ℝ))).comp
          ((D.measurable_transitionField (measurable_diniRoute hPC.monotoneOnGaps)).comp
            (Measurable.of_eval fun site => by
              cases site with
              | bottom i => exact (measurable_lowerQuantile _).comp (measurable_pi_apply _)
              | left j => exact (measurable_lowerQuantile _).comp (measurable_pi_apply _)
              | bulk i j => exact measurable_pi_apply _))
      have hint_1 : Integrable (fun ω => ∫ p, (p.exit.1 : ℝ)
          ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n) uniformInputMeasure := by
        refine (integrable_const (m : ℝ)).mono' hmeas_1.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
        have hnn : 0 ≤ ∫ p, (p.exit.1 : ℝ) ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n :=
          integral_nonneg fun p => Nat.cast_nonneg _
        have hbd : ∫ p, (p.exit.1 : ℝ) ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ≤ (m : ℝ) := by
          have hm := integral_mono (μ := D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
            Integrable.of_finite Integrable.of_finite
            (fun p : UpRightPath m n => show (p.exit.1 : ℝ) ≤ (m : ℝ) by
              rcases p.exit_on_axes with ⟨hle, _⟩ | ⟨h0, _⟩
              · exact_mod_cast hle
              · simp [h0])
          simpa only [integral_const, probReal_univ, one_smul] using hm
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact hbd
      have hint_rhs : Integrable (fun ω => L ^ (2 / 3 : ℝ) + (L ^ (2 : ℝ))⁻¹ *
          (∫ p, ((p.exit.1 : ℝ) ^ 4) ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n))
          uniformInputMeasure :=
        (integrable_const _).add (hint_x.const_mul _)
      have hle := integral_mono hint_1 hint_rhs hpt_ω
      rw [integral_add (integrable_const _) (hint_x.const_mul _), integral_const,
        probReal_univ, one_smul, integral_const_mul] at hle
      have hpow_cancel : (L ^ (2 : ℝ))⁻¹ * (Cx * L ^ (8 / 3 : ℝ)) = Cx * L ^ (2 / 3 : ℝ) := by
        have h8 : L ^ (8 / 3 : ℝ) = L ^ (2 : ℝ) * L ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add hL_pos]; norm_num
        rw [h8]
        have hL2_pos : 0 < L ^ (2 : ℝ) := Real.rpow_pos_of_pos hL_pos 2
        field_simp [hL2_pos.ne']
      have hterm2 : (L ^ (2 : ℝ))⁻¹ *
          (∫ ω, ∫ p, ((p.exit.1 : ℝ) ^ 4)
            ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure) ≤
          Cx * L ^ (2 / 3 : ℝ) := by
        calc
          (L ^ (2 : ℝ))⁻¹ *
              (∫ ω, ∫ p, ((p.exit.1 : ℝ) ^ 4)
                ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure)
            ≤ (L ^ (2 : ℝ))⁻¹ * (Cx * L ^ (8 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left hbd_x (by positivity)
          _ = Cx * L ^ (2 / 3 : ℝ) := hpow_cancel
      linarith
    have hve_x := (hve s hs m n).2
    have hsqrt_le : Real.sqrt (m : ℝ) ≤ L ^ (2 / 3 : ℝ) := by
      have hm_le_L : (m : ℝ) ≤ L := le_add_of_nonneg_right (Nat.cast_nonneg n)
      calc
        Real.sqrt (m : ℝ) ≤ Real.sqrt L := Real.sqrt_le_sqrt hm_le_L
        _ = L ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow L
        _ ≤ L ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
    have hvx_nn : 0 ≤ iteratedDeriv 2 (cgf id μ) s := by
      have h1 := (mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ (hsub_base hs))).1
      rw [← variance_tilted_mul h1]
      exact variance_nonneg _ _
    have heX_nn : 0 ≤ D.coupledAnnealedExit hPC.convexOnGaps.monotoneOnGaps s (-s) (m := m) (n := n)
        (fun p => p.exit.1) := by
      unfold coupledAnnealedExit
      exact integral_nonneg fun ω => integral_nonneg fun p => Nat.cast_nonneg _
    have h2ve : 2 * iteratedDeriv 2 (cgf id μ) s *
        D.coupledAnnealedExit hPC.convexOnGaps.monotoneOnGaps s (-s) (m := m) (n := n)
          (fun p => p.exit.1) ≤ 2 * Vmax * (1 + Cx) * L ^ (2 / 3 : ℝ) := by
      have h1 : iteratedDeriv 2 (cgf id μ) s *
          D.coupledAnnealedExit hPC.convexOnGaps.monotoneOnGaps s (-s) (m := m) (n := n)
            (fun p => p.exit.1) ≤ Vmax * ((1 + Cx) * L ^ (2 / 3 : ℝ)) :=
        mul_le_mul (hVmax_ge s hs) heX_le heX_nn hVmax_nn
      linarith
    have hΔ_le : -cgfImbalance μ ν s m n ≤ A * L ^ (2 / 3 : ℝ) := (neg_le_abs _).trans hΔ
    have herr_le : Cerr * Real.sqrt (m : ℝ) ≤ Cerr * L ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_le hCerr_nn
    have hvar_le : D.coupledHeightVariance s (-s) m n ≤ C_var * L ^ (2 / 3 : ℝ) := by
      have hup := (abs_le.mp hve_x).2
      dsimp only [C_var]
      change D.coupledHeightVariance s (-s) m n -
          (-cgfImbalance μ ν s m n + 2 * iteratedDeriv 2 (cgf id μ) s *
            D.coupledAnnealedExit hPC.convexOnGaps.monotoneOnGaps s (-s) (m := m) (n := n)
              (fun p => p.exit.1)) ≤ Cerr * Real.sqrt (m : ℝ) at hup
      linarith
    exact hvar_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL23_pos.le)

/-- Lemma `bf:lem:stationary-input`: under nondegeneracy of both boundary laws and `(PC)`, for any
compact subset `J₁ ⊂ 𝒥` (not necessarily containing `0`) and any `A ≥ 0`, there exists `C > 0`
such that for every `s ∈ J₁` and all `m, n : ℕ` (in particular all `m, n ≥ 1`) with
`|Δ_s(m, n)| ≤ A (m + n)^{2/3}`,
`Var(H^{(s,-s)}_{m,n}) ≤ C (m + n)^{2/3}` and
`𝔼[𝔼_{Q^{(s,-s)}_{m,n}}[(τ_X + τ_Y)^4]] ≤ C (m + n)^{8/3}`. -/
theorem exists_uniform_stationary_input
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hPC : D.PolymerConvexOnGaps)
    {J₁ : Set ℝ} (hJ₁_comp : IsCompact J₁) (hJ₁_sub : J₁ ⊆ stationaryTiltDomain μ ν)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ C > 0,
      ∀ {s : ℝ}, s ∈ J₁ →
      ∀ (m n : ℕ),
        |cgfImbalance μ ν s m n| ≤ A * ((m : ℝ) + (n : ℝ)) ^ (2 / 3 : ℝ) →
        MemLp (fun ω => D.coupledHeight s (-s) ω m n) 2 uniformInputMeasure ∧
        D.coupledHeightVariance s (-s) m n ≤ C * ((m : ℝ) + (n : ℝ)) ^ (2 / 3 : ℝ) ∧
        Integrable
          (fun ω => ∫ p, (((p.exit.1 : ℝ) + (p.exit.2 : ℝ)) ^ 4)
            ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n)
          uniformInputMeasure ∧
        (∫ ω, ∫ p, (((p.exit.1 : ℝ) + (p.exit.2 : ℝ)) ^ 4)
            ∂D.diniPathMeasure hPC.monotoneOnGaps s (-s) ω m n ∂uniformInputMeasure) ≤
          C * ((m : ℝ) + (n : ℝ)) ^ (8 / 3 : ℝ) := by
  rcases J₁.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun hs => False.elim hs⟩
  · obtain ⟨s_lo, s_hi, δ, hlo_hi, hδ, hsub, hmargin⟩ :=
      exists_Icc_margin_of_compact_stationaryTiltDomain hJ₁_comp hne hJ₁_sub
    obtain ⟨C, hC_pos, hbd⟩ :=
      D.exists_uniform_stationary_input_of_Icc hnμ hnν hPC hlo_hi hδ hA hmargin
    exact ⟨C, hC_pos, fun hs m n hΔ => hbd (hsub hs) m n hΔ⟩

end LatticeGrowth.ConditionalUpdate
