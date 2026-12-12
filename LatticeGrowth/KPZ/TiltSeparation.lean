module

public import LatticeGrowth.KPZ.VarianceUpper
public import LatticeGrowth.Stationary.Nonlinearity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tilted mean separation and opposite-tilt controls in the characteristic window

This module proves the opposite-tilt mean-separation and variance/exit-length estimates (`eq:phi''_bd`,
`eq:variance-tilt-separation`, `eq:variance-tilted-controls`) in the proof of the stationary KPZ
variance lower bound (`thm:variance`), together with the tilted CGF shift/third-cumulant identities
and the characteristic-ratio derivative formula (`eq:characteristic-ratio`,
`eq:characteristic-ratio-derivative`):
- Identifies the first CGF derivative `K_η'(s)` with the tilted mean `𝔼[X^{(s)}]`, proves the tilted
  CGF shift law `K_{η^{(s)}}(u) = K_η(s + u) - K_η(s)` and higher-derivative shift
  `K_{η^{(s)}}^{(k)}(0) = K_η^{(k)}(s)`, and identifies `K_η'''(s)` with `thirdCumulant η^{(s)}`.
- Defines the characteristic variance ratio `χ(s) = K_ν''(-s) / K_μ''(s)` (`characteristicRatio`),
  proves `-d/ds log χ(s) = K_μ'''(s) / K_μ''(s) + K_ν'''(-s) / K_ν''(-s) = C_3(μ^{(s)}, ν^{(-s)})`
  (`eq:characteristic-ratio-derivative`), and deduces `StrictAntiOn χ 𝒥` under `APC`.
- Defines `φ_{m,n}(s) = m K_μ'(s) + n K_ν'(-s) = 𝔼[H^{(s,-s)}_{m,n}]` (`tiltedMeanPhi`), proves
  `φ'_{m,n}(s) = Δ_s(m, n)` (`cgfImbalance`), and establishes
  `φ''_{m,n}(0) = n Var(ν) C_3(μ, ν) + (κ_3(μ) / Var(μ)) Δ_0(m, n)`.
- Combines strict positivity `C_3(μ, ν) > 0` (`Nonlinearity.lean`) with compact-uniform fourth-order
  CGF bounds to obtain uniform positive curvature `c_2 N ≤ φ''_{m,n}(s) ≤ C_2 N` near zero
  (`eq:phi''_bd`), uniform mean separation
  `𝔼[H^{(-ε,ε)}_{m,n}] - 𝔼[H_{m,n}] ≥ a ϑ^2 N^{1/3}` for `ε = ϑ N^{-1/3}`
  (`eq:variance-tilt-separation`), and the tilted variance and vertical exit-mean bounds
  (`eq:variance-tilted-controls`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ENNReal

namespace LatticeGrowth

section CGFDerivatives

/-- At any interior tilt `s ∈ int(𝒟(η))`, the first CGF derivative `K_η'(s)` equals the mean of the
exponentially tilted law `η.tilted (s * ·)` (`eq:tilts`, `eq:exp_tilt`). -/
theorem deriv_cgf_eq_integral_tilted {η : Measure ℝ} [IsProbabilityMeasure η] {s : ℝ}
    (hs : s ∈ interior (integrableExpSet id η)) :
    deriv (cgf id η) s = ∫ x, x ∂η.tilted (fun x => s * x) := by
  rw [deriv_cgf hs, integral_tilted (μ := η) (f := fun x => s * x)]
  change (∫ x, x * Real.exp (s * x) ∂η) / mgf id η s =
    ∫ x, (Real.exp (s * x) / ∫ z, Real.exp (s * z) ∂η) • x ∂η
  simp only [smul_eq_mul, mgf, id_eq]
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

/-- At zero tilt `0 ∈ int(𝒟(η))`, `K_η'(0) = 𝔼_η[X]`. -/
theorem deriv_cgf_zero_eq_integral {η : Measure ℝ} [IsProbabilityMeasure η]
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet id η)) :
    deriv (cgf id η) 0 = ∫ x, x ∂η := by
  rw [deriv_cgf_eq_integral_tilted h0]
  have hz : (fun x : ℝ => (0 : ℝ) * x) = 0 := by funext x; simp
  rw [hz, tilted_zero]

/-- At zero tilt `0 ∈ int(𝒟(η))`, the third CGF derivative `K_η'''(0)` equals the third centered
moment `thirdCumulant η = 𝔼_η[(X - 𝔼_η[X])^3]` (`eq:nonlinearity-coefficient`, `thm:variance`). -/
theorem iteratedDeriv_three_cgf_zero {η : Measure ℝ} [IsProbabilityMeasure η]
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet id η)) :
    iteratedDeriv 3 (cgf id η) 0 = thirdCumulant η := by
  let U : Set ℝ := interior (integrableExpSet id η)
  let K : ℝ → ℝ := cgf id η
  have hK_deriv : ∀ k : ℕ, ∀ t ∈ U, HasDerivAt (iteratedDeriv k K) (iteratedDeriv (k + 1) K t) t := by
    intro k t ht
    rw [iteratedDeriv_succ]
    exact (analyticOnNhd_iteratedDeriv_cgf id η k t ht).differentiableAt.hasDerivAt
  have hsq_deriv : ∀ {f f' : ℝ → ℝ} {t : ℝ}, HasDerivAt f (f' t) t →
      HasDerivAt (fun s => (f s) ^ 2) (2 * f t * f' t) t := by
    intro f f' t hf
    have hm : HasDerivAt (fun s => f s * f s) (f' t * f t + f t * f' t) t := hf.mul hf
    convert hm using 1
    · funext s; ring
    · ring
  have hcb_deriv : ∀ {f f' : ℝ → ℝ} {t : ℝ}, HasDerivAt f (f' t) t →
      HasDerivAt (fun s => (f s) ^ 3) (3 * (f t) ^ 2 * f' t) t := by
    intro f f' t hf
    have hm : HasDerivAt (fun s => (f s) ^ 2 * f s) (2 * f t * f' t * f t + (f t) ^ 2 * f' t) t :=
      (hsq_deriv hf).mul hf
    convert hm using 1
    · funext s; ring
    · ring
  let E₀ : ℝ → ℝ := fun t => Real.exp (K t)
  let E₁ : ℝ → ℝ := fun t => deriv K t * Real.exp (K t)
  let E₂ : ℝ → ℝ := fun t => (iteratedDeriv 2 K t + (deriv K t) ^ 2) * Real.exp (K t)
  let E₃ : ℝ → ℝ := fun t =>
    (iteratedDeriv 3 K t + 3 * deriv K t * iteratedDeriv 2 K t + (deriv K t) ^ 3) * Real.exp (K t)
  have hdE₀ : ∀ t ∈ U, HasDerivAt E₀ (E₁ t) t := by
    intro t ht
    have h0' : HasDerivAt K (deriv K t) t := by
      simpa [iteratedDeriv_zero, iteratedDeriv_one] using hK_deriv 0 t ht
    have he := h0'.exp
    convert he using 1
    ring
  have hdE₁ : ∀ t ∈ U, HasDerivAt E₁ (E₂ t) t := by
    intro t ht
    have h0' : HasDerivAt K (deriv K t) t := by
      simpa [iteratedDeriv_zero, iteratedDeriv_one] using hK_deriv 0 t ht
    have h1' : HasDerivAt (deriv K) (iteratedDeriv 2 K t) t := by
      simpa [iteratedDeriv_one] using hK_deriv 1 t ht
    have hm := h1'.mul h0'.exp
    convert hm using 1
    dsimp [E₂]
    ring
  have hdE₂ : ∀ t ∈ U, HasDerivAt E₂ (E₃ t) t := by
    intro t ht
    have h0' : HasDerivAt K (deriv K t) t := by
      simpa [iteratedDeriv_zero, iteratedDeriv_one] using hK_deriv 0 t ht
    have h1' : HasDerivAt (deriv K) (iteratedDeriv 2 K t) t := by
      simpa [iteratedDeriv_one] using hK_deriv 1 t ht
    have h2' : HasDerivAt (iteratedDeriv 2 K) (iteratedDeriv 3 K t) t := hK_deriv 2 t ht
    have hsum := h2'.add (hsq_deriv h1')
    have hm := hsum.mul h0'.exp
    convert hm using 1
    dsimp [E₃]
    ring
  have hU_nhds : U ∈ 𝓝 (0 : ℝ) := isOpen_interior.mem_nhds h0
  -- Identify `E₀ =ᶠ[𝓝 0] mgf id η` and match third derivatives at `0`.
  have hE₀_eq_mgf : E₀ =ᶠ[𝓝 (0 : ℝ)] mgf id η := by
    filter_upwards [hU_nhds] with t ht
    have hpos : 0 < mgf id η t := by
      simpa only [mgf, id_eq] using
        integral_exp_pos (μ := η) (interior_subset (s := integrableExpSet id η) ht)
    dsimp [E₀, K, cgf]
    exact Real.exp_log hpos
  have hderiv1_eq : deriv E₀ =ᶠ[𝓝 (0 : ℝ)] E₁ := by
    filter_upwards [hU_nhds] with t ht
    exact (hdE₀ t ht).deriv
  have hderiv2_eq : iteratedDeriv 2 E₀ =ᶠ[𝓝 (0 : ℝ)] E₂ := by
    have hU_open : IsOpen U := isOpen_interior
    filter_upwards [hU_nhds] with t ht
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have hloc : deriv E₀ =ᶠ[𝓝 t] E₁ := by
      filter_upwards [hU_open.mem_nhds ht] with s hs
      exact (hdE₀ s hs).deriv
    exact (hloc.hasDerivAt_iff.mpr (hdE₁ t ht)).deriv
  have hderiv3_E₀ : iteratedDeriv 3 E₀ 0 = E₃ 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
    exact (hderiv2_eq.hasDerivAt_iff.mpr (hdE₂ 0 h0)).deriv
  have hmgf3 : iteratedDeriv 3 E₀ 0 = ∫ x, x ^ 3 ∂η := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq 3 hE₀_eq_mgf, iteratedDeriv_mgf_zero h0 3]
    simp
  -- Express `E₃ 0` and `thirdCumulant η` in terms of raw moments `m₁, m₂, m₃`.
  let m₁ : ℝ := ∫ x, x ∂η
  let m₂ : ℝ := ∫ x, x ^ 2 ∂η
  let m₃ : ℝ := ∫ x, x ^ 3 ∂η
  have hη₃ : MemLp id 3 η := memLp_of_mem_interior_integrableExpSet h0 3
  have hη₂ : MemLp id 2 η := hη₃.mono_exponent (by norm_num)
  have hη₁ : Integrable id η := hη₃.integrable (by norm_num)
  have hint2 : Integrable (fun x : ℝ => x ^ 2) η := hη₂.integrable_sq
  have hint3 : Integrable (fun x : ℝ => x ^ 3) η := by
    have hnorm : Integrable (fun x : ℝ => ‖x‖ ^ 3) η := by
      simpa using hη₃.integrable_norm_rpow (by norm_num) (by norm_num)
    refine hnorm.mono' (aestronglyMeasurable_id.pow 3) (ae_of_all _ fun x => ?_)
    rw [norm_pow]
  have hK0 : K 0 = 0 := by simp [K]
  have hdK0 : deriv K 0 = m₁ := deriv_cgf_zero_eq_integral h0
  have hd2K0 : iteratedDeriv 2 K 0 = m₂ - m₁ ^ 2 := by
    rw [iteratedDeriv_two_cgf_zero h0, variance_eq_integral aemeasurable_id]
    change (∫ x, (x - m₁) ^ 2 ∂η) = m₂ - m₁ ^ 2
    have hsub : ∀ x : ℝ, (x - m₁) ^ 2 = (x ^ 2 - (2 * m₁) * x) + m₁ ^ 2 := fun x => by ring
    have h2m_int : Integrable (fun x : ℝ => (2 * m₁) * x) η := hη₁.const_mul (2 * m₁)
    have hdiff_int : Integrable (fun x : ℝ => x ^ 2 - (2 * m₁) * x) η := hint2.sub h2m_int
    simp_rw [hsub]
    rw [integral_add hdiff_int (integrable_const (m₁ ^ 2)),
      integral_sub hint2 h2m_int, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    change m₂ - 2 * m₁ * m₁ + m₁ ^ 2 = m₂ - m₁ ^ 2
    ring
  have hE₃_val : E₃ 0 = iteratedDeriv 3 K 0 + 3 * m₁ * m₂ - 2 * m₁ ^ 3 := by
    dsimp [E₃]
    rw [hK0, Real.exp_zero, mul_one, hdK0, hd2K0]
    ring
  have hcum3_val : thirdCumulant η = m₃ - 3 * m₁ * m₂ + 2 * m₁ ^ 3 := by
    unfold thirdCumulant
    change (∫ x, (x - m₁) ^ 3 ∂η) = m₃ - 3 * m₁ * m₂ + 2 * m₁ ^ 3
    have hsub : ∀ x : ℝ, (x - m₁) ^ 3 =
        ((x ^ 3 - (3 * m₁) * x ^ 2) + (3 * m₁ ^ 2) * x) - m₁ ^ 3 := fun x => by ring
    have hi_a : Integrable (fun x : ℝ => (3 * m₁) * x ^ 2) η := hint2.const_mul (3 * m₁)
    have hi_b : Integrable (fun x : ℝ => x ^ 3 - (3 * m₁) * x ^ 2) η := hint3.sub hi_a
    have hi_c : Integrable (fun x : ℝ => (3 * m₁ ^ 2) * x) η := hη₁.const_mul (3 * m₁ ^ 2)
    have hi_d : Integrable (fun x : ℝ => (x ^ 3 - (3 * m₁) * x ^ 2) + (3 * m₁ ^ 2) * x) η :=
      hi_b.add hi_c
    simp_rw [hsub]
    rw [integral_sub hi_d (integrable_const (m₁ ^ 3)),
      integral_add hi_b hi_c,
      integral_sub hint3 hi_a,
      integral_const_mul, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    change m₃ - 3 * m₁ * m₂ + 3 * m₁ ^ 2 * m₁ - m₁ ^ 3 = m₃ - 3 * m₁ * m₂ + 2 * m₁ ^ 3
    ring
  have hm₃_eq : E₃ 0 = m₃ := hderiv3_E₀.symm.trans hmgf3
  dsimp only [K] at hE₃_val
  linarith

/-- Convexity of the finite MGF domain `integrableExpSet id η` on `ℝ`. -/
theorem convex_integrableExpSet (η : Measure ℝ) : Convex ℝ (integrableExpSet id η) := by
  intro s hs t ht a b ha hb hab
  simp only [integrableExpSet, mem_ofPred_eq, id_eq, smul_eq_mul] at hs ht ⊢
  refine ((hs.const_mul a).add (ht.const_mul b)).mono'
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hconv := convexOn_exp.2 (mem_univ (s * x)) (mem_univ (t * x)) ha hb hab
  simp only [smul_eq_mul] at hconv
  have harg : (a * s + b * t) * x = a * (s * x) + b * (t * x) := by ring
  rw [harg]
  exact hconv

/-- Convexity of the interior opposite-tilt domain `stationaryTiltDomain μ ν` (`eq:J_def`). -/
theorem convex_stationaryTiltDomain (μ ν : Measure ℝ) : Convex ℝ (stationaryTiltDomain μ ν) := by
  have hneg : Convex ℝ ((fun t : ℝ => -t) ⁻¹' integrableExpSet id ν) := by
    intro s hs t ht a b ha hb hab
    simp only [mem_preimage, smul_eq_mul] at hs ht ⊢
    rw [show -(a * s + b * t) = a * (-s) + b * (-t) by ring]
    exact convex_integrableExpSet ν hs ht ha hb hab
  exact ((convex_integrableExpSet μ).inter hneg).interior

/-- Tilted CGF shift identity `K_{η^{(s)}}(u) = K_η(s + u) - K_η(s)` for admissible tilts `s` and
`s + u` (`eq:tilts`, `eq:exp_tilt`). -/
theorem cgf_tilted_mul {η : Measure ℝ} [IsProbabilityMeasure η] {s u : ℝ}
    (hs : Integrable (fun x => Real.exp (s * x)) η)
    (hsu : Integrable (fun x => Real.exp ((s + u) * x)) η) :
    cgf id (η.tilted (fun x => s * x)) u = cgf id η (s + u) - cgf id η s := by
  let _ : IsProbabilityMeasure (η.tilted (fun x => s * x)) := isProbabilityMeasure_tilted hs
  have hmgf :
      mgf id (η.tilted (fun x => s * x)) u = Real.exp (cgf id η (s + u) - cgf id η s) := by
    change (∫ x, Real.exp (u * x) ∂η.tilted (fun x => s * x)) = _
    have hid : (fun x : ℝ => s * x) = fun x => s * id x := rfl
    rw [hid, integral_tilted_mul_eq_cgf (X := id) (fun x => Real.exp (u * x)) hs]
    calc
      (∫ x, Real.exp (s * id x - cgf id η s) • Real.exp (u * x) ∂η)
        = Real.exp (-cgf id η s) * ∫ x, Real.exp ((s + u) * id x) ∂η := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          simp only [id_eq, smul_eq_mul, ← Real.exp_add]
          ring_nf
      _ = Real.exp (-cgf id η s) * Real.exp (cgf id η (s + u)) := by
          have hdef : (∫ x, Real.exp ((s + u) * id x) ∂η) = mgf id η (s + u) := rfl
          rw [hdef, exp_cgf (X := id) hsu]
      _ = Real.exp (cgf id η (s + u) - cgf id η s) := by
          rw [← Real.exp_add]; congr 1; ring
  rw [cgf, hmgf, Real.log_exp]

/-- If `s ∈ int(𝒟(η))`, then `0 ∈ int(𝒟(η^{(s)}))`. -/
theorem zero_mem_interior_integrableExpSet_tilted {η : Measure ℝ} [IsProbabilityMeasure η] {s : ℝ}
    (hs : s ∈ interior (integrableExpSet id η)) :
    (0 : ℝ) ∈ interior (integrableExpSet id (η.tilted (fun x => s * x))) := by
  have hs_int : Integrable (fun x => Real.exp (s * x)) η :=
    interior_subset (s := integrableExpSet id η) hs
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (isOpen_interior.mem_nhds hs)
  refine mem_interior.mpr ⟨Metric.ball 0 r, ?_, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
  intro u hu
  have hsu : s + u ∈ integrableExpSet id η := by
    apply interior_subset (s := integrableExpSet id η)
    apply hball
    rw [Metric.mem_ball, Real.dist_eq] at hu ⊢
    simpa using hu
  simp only [integrableExpSet, mem_ofPred_eq, id_eq] at hsu ⊢
  rw [integrable_tilted_iff hs_int]
  simp only [smul_eq_mul]
  have heq : (fun x : ℝ => Real.exp (s * x) * Real.exp (u * x)) =
      fun x => Real.exp ((s + u) * x) := by
    funext x; rw [← Real.exp_add]; congr 1; ring
  rwa [heq]

/-- For every `k ≥ 1` and interior tilt `s ∈ int(𝒟(η))`, the `k`-th CGF derivative at zero of the
tilted law `η^{(s)}` equals `K_η^{(k)}(s)`. -/
theorem iteratedDeriv_cgf_tilted_zero {η : Measure ℝ} [IsProbabilityMeasure η] {s : ℝ}
    (hs : s ∈ interior (integrableExpSet id η)) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (cgf id (η.tilted (fun x => s * x))) 0 = iteratedDeriv k (cgf id η) s := by
  have hs_int : Integrable (fun x => Real.exp (s * x)) η :=
    interior_subset (s := integrableExpSet id η) hs
  let U : Set ℝ := interior (integrableExpSet id η)
  have hU_open : IsOpen U := isOpen_interior
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hU_open.mem_nhds hs)
  have hloc : cgf id (η.tilted (fun x => s * x)) =ᶠ[𝓝 (0 : ℝ)]
      fun u => cgf id η (s + u) - cgf id η s := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with u hu
    have hsu_U : s + u ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq] at hu ⊢
      simpa using hu
    exact cgf_tilted_mul hs_int (interior_subset (s := integrableExpSet id η) hsu_U)
  rw [Filter.EventuallyEq.iteratedDeriv_eq k hloc]
  have hshift : ∀ (m : ℕ), ∀ u ∈ Metric.ball (0 : ℝ) r,
      iteratedDeriv m (fun v => cgf id η (s + v) - cgf id η s) u =
        iteratedDeriv m (cgf id η) (s + u) - (if m = 0 then cgf id η s else 0) := by
    intro m
    induction m with
    | zero =>
      intro u _
      simp
    | succ m ih =>
      intro u hu
      have hsu_U : s + u ∈ U := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq] at hu ⊢
        simpa using hu
      have hloc_m : iteratedDeriv m (fun v => cgf id η (s + v) - cgf id η s) =ᶠ[𝓝 u]
          fun v => iteratedDeriv m (cgf id η) (s + v) - (if m = 0 then cgf id η s else 0) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu] with v hv
        exact ih v hv
      have hd_base : HasDerivAt (iteratedDeriv m (cgf id η))
          (iteratedDeriv (m + 1) (cgf id η) (s + u)) (s + u) := by
        rw [iteratedDeriv_succ]
        exact (analyticOnNhd_iteratedDeriv_cgf id η m (s + u) hsu_U).differentiableAt.hasDerivAt
      have hd_comp : HasDerivAt
          (fun v => iteratedDeriv m (cgf id η) (s + v) - (if m = 0 then cgf id η s else 0))
          (iteratedDeriv (m + 1) (cgf id η) (s + u)) u := by
        have hc := (hd_base.comp u ((hasDerivAt_id u).const_add s)).sub_const
          (if m = 0 then cgf id η s else 0)
        simpa using hc
      rw [iteratedDeriv_succ, (hloc_m.hasDerivAt_iff.mpr hd_comp).deriv]
      simp
  have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr
  have hval := hshift k 0 h0_mem
  have hkne : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  simpa [hkne] using hval

/-- At any interior tilt `s ∈ int(𝒟(η))`, the third CGF derivative `K_η'''(s)` equals the third
cumulant `thirdCumulant (η.tilted (fun x => s * x))` of the tilted law `η^{(s)}`
(`eq:characteristic-ratio-derivative`). -/
theorem iteratedDeriv_three_cgf_eq_thirdCumulant_tilted
    {η : Measure ℝ} [IsProbabilityMeasure η] {s : ℝ}
    (hs : s ∈ interior (integrableExpSet id η)) :
    iteratedDeriv 3 (cgf id η) s = thirdCumulant (η.tilted (fun x => s * x)) := by
  have hs_int : Integrable (fun x => Real.exp (s * x)) η :=
    interior_subset (s := integrableExpSet id η) hs
  let _ : IsProbabilityMeasure (η.tilted (fun x => s * x)) := isProbabilityMeasure_tilted hs_int
  rw [← iteratedDeriv_cgf_tilted_zero hs (by decide : 1 ≤ 3)]
  exact iteratedDeriv_three_cgf_zero (zero_mem_interior_integrableExpSet_tilted hs)

/-- Exponential tilting preserves nondegeneracy (`η ≠ dirac x`) for every admissible tilt. -/
theorem tilted_ne_dirac {η : Measure ℝ} [IsProbabilityMeasure η]
    (hn : ∀ x : ℝ, η ≠ Measure.dirac x) {s : ℝ}
    (hs : Integrable (fun x => Real.exp (s * x)) η) :
    ∀ x : ℝ, η.tilted (fun z => s * z) ≠ Measure.dirac x := by
  intro x hdir
  have hac := absolutelyContinuous_tilted (μ := η) (f := fun z => s * z) hs
  have h0_tilt : (η.tilted (fun z => s * z)) ({x}ᶜ) = 0 := by
    rw [hdir]
    simp
  have h0_η : η ({x}ᶜ) = 0 := hac h0_tilt
  exact (measure_compl_singleton_pos_of_ne_dirac hn x).ne' h0_η

end CGFDerivatives

section CharacteristicRatio

/-- Characteristic variance ratio `χ(s) = K_ν''(-s) / K_μ''(s)` (`eq:characteristic-ratio`). -/
@[expose] noncomputable def characteristicRatio (μ ν : Measure ℝ) (s : ℝ) : ℝ :=
  iteratedDeriv 2 (cgf id ν) (-s) / iteratedDeriv 2 (cgf id μ) s

/-- Identification of `characteristicRatio μ ν s` with `Var(ν^{(-s)}) / Var(μ^{(s)})` on
`stationaryTiltDomain μ ν` (`eq:characteristic-ratio`). -/
theorem characteristicRatio_eq_variance_tilted {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : ℝ}
    (hs : s ∈ stationaryTiltDomain μ ν) :
    characteristicRatio μ ν s =
      Var[id; ν.tilted (fun y => -s * y)] / Var[id; μ.tilted (fun x => s * x)] := by
  obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  rw [characteristicRatio, ← variance_tilted_mul hsν, ← variance_tilted_mul hsμ]
  rfl

/-- Strict positivity `0 < χ(s)` for nondegenerate boundary laws on `stationaryTiltDomain μ ν`. -/
theorem characteristicRatio_pos {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) :
    0 < characteristicRatio μ ν s := by
  obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  exact div_pos (iteratedDeriv_two_cgf_pos_of_nonDirac hnν hsν)
    (iteratedDeriv_two_cgf_pos_of_nonDirac hnμ hsμ)

/-- Exact derivative of the characteristic ratio `χ(s)` on `stationaryTiltDomain μ ν`
(`eq:characteristic-ratio-derivative`):
`χ'(s) = -χ(s) * (K_μ'''(s) / K_μ''(s) + K_ν'''(-s) / K_ν''(-s)) = -χ(s) * C_3(μ^{(s)}, ν^{(-s)})`. -/
theorem hasDerivAt_characteristicRatio {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) :
    HasDerivAt (characteristicRatio μ ν)
      (-characteristicRatio μ ν s *
        (iteratedDeriv 3 (cgf id μ) s / iteratedDeriv 2 (cgf id μ) s +
          iteratedDeriv 3 (cgf id ν) (-s) / iteratedDeriv 2 (cgf id ν) (-s))) s ∧
      iteratedDeriv 3 (cgf id μ) s / iteratedDeriv 2 (cgf id μ) s +
          iteratedDeriv 3 (cgf id ν) (-s) / iteratedDeriv 2 (cgf id ν) (-s) =
        nonlinearityCoeff (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)) := by
  obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  have hvx_pos : 0 < iteratedDeriv 2 (cgf id μ) s :=
    iteratedDeriv_two_cgf_pos_of_nonDirac hnμ hsμ
  have hvy_pos : 0 < iteratedDeriv 2 (cgf id ν) (-s) :=
    iteratedDeriv_two_cgf_pos_of_nonDirac hnν hsν
  have hdμ : HasDerivAt (iteratedDeriv 2 (cgf id μ)) (iteratedDeriv 3 (cgf id μ) s) s := by
    have h := (analyticOnNhd_iteratedDeriv_cgf id μ 2 s hsμ).differentiableAt.hasDerivAt
    rwa [← iteratedDeriv_succ] at h
  have hdν_b : HasDerivAt (iteratedDeriv 2 (cgf id ν)) (iteratedDeriv 3 (cgf id ν) (-s)) (-s) := by
    have h := (analyticOnNhd_iteratedDeriv_cgf id ν 2 (-s) hsν).differentiableAt.hasDerivAt
    rwa [← iteratedDeriv_succ] at h
  have hdν : HasDerivAt (fun t => iteratedDeriv 2 (cgf id ν) (-t))
      (-iteratedDeriv 3 (cgf id ν) (-s)) s := by
    simpa [Function.comp_def] using hdν_b.comp s (hasDerivAt_id s).neg
  have hquot := hdν.div hdμ hvx_pos.ne'
  refine ⟨?_, ?_⟩
  · refine hquot.congr_deriv ?_
    dsimp [characteristicRatio]
    field_simp [hvx_pos.ne', hvy_pos.ne']
    ring
  · unfold nonlinearityCoeff
    rw [iteratedDeriv_three_cgf_eq_thirdCumulant_tilted hsμ,
      iteratedDeriv_three_cgf_eq_thirdCumulant_tilted hsν,
      ← variance_tilted_mul hsμ, ← variance_tilted_mul hsν]
    rfl

/-- Logarithmic derivative formula for the characteristic ratio (`eq:characteristic-ratio-derivative`):
`-d/ds log χ(s) = K_μ'''(s) / K_μ''(s) + K_ν'''(-s) / K_ν''(-s) = C_3(μ^{(s)}, ν^{(-s)})`. -/
theorem hasDerivAt_log_characteristicRatio {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) :
    HasDerivAt (fun t => Real.log (characteristicRatio μ ν t))
      (-nonlinearityCoeff (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y))) s := by
  obtain ⟨hdχ, hC3_eq⟩ := hasDerivAt_characteristicRatio hnμ hnν hs
  have hχ_pos : 0 < characteristicRatio μ ν s := characteristicRatio_pos hnμ hnν hs
  have hlog := hdχ.log hχ_pos.ne'
  refine hlog.congr_deriv ?_
  rw [hC3_eq]
  field_simp [hχ_pos.ne']

theorem neg_deriv_log_characteristicRatio {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) :
    -deriv (fun t => Real.log (characteristicRatio μ ν t)) s =
      nonlinearityCoeff (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)) := by
  rw [(hasDerivAt_log_characteristicRatio hnμ hnν hs).deriv, neg_neg]

end CharacteristicRatio

section TiltedMeanFunction

/-- Opposite-tilt stationary mean function `φ_{m,n}(s) = m K_μ'(s) + n K_ν'(-s)` (`thm:variance`,
`eq:phi''_bd`). -/
@[expose] noncomputable def tiltedMeanPhi (μ ν : Measure ℝ) (m n : ℕ) (s : ℝ) : ℝ :=
  (m : ℝ) * deriv (cgf id μ) s + (n : ℝ) * deriv (cgf id ν) (-s)

/-- First derivative of `φ_{m,n}` at any interior opposite tilt `s ∈ 𝒥`:
`φ'_{m,n}(s) = Δ_s(m, n) = m K_μ''(s) - n K_ν''(-s)` (`thm:variance`). -/
theorem hasDerivAt_tiltedMeanPhi {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (m n : ℕ) {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) :
    HasDerivAt (tiltedMeanPhi μ ν m n) (cgfImbalance μ ν s m n) s := by
  obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  have hdμ : HasDerivAt (deriv (cgf id μ)) (iteratedDeriv 2 (cgf id μ) s) s := by
    have h := (analyticOnNhd_iteratedDeriv_cgf id μ 1 s hsμ).differentiableAt.hasDerivAt
    rwa [← iteratedDeriv_succ, iteratedDeriv_one] at h
  have hdν_base : HasDerivAt (deriv (cgf id ν)) (iteratedDeriv 2 (cgf id ν) (-s)) (-s) := by
    have h := (analyticOnNhd_iteratedDeriv_cgf id ν 1 (-s) hsν).differentiableAt.hasDerivAt
    rwa [← iteratedDeriv_succ, iteratedDeriv_one] at h
  have hdν : HasDerivAt (fun t => deriv (cgf id ν) (-t)) (-iteratedDeriv 2 (cgf id ν) (-s)) s := by
    have hc : HasDerivAt (fun t => deriv (cgf id ν) (-t))
        (iteratedDeriv 2 (cgf id ν) (-s) * (-1)) s :=
      hdν_base.comp s (hasDerivAt_id s).neg
    convert hc using 1
    ring
  have hcomb : HasDerivAt (tiltedMeanPhi μ ν m n)
      ((m : ℝ) * iteratedDeriv 2 (cgf id μ) s + (n : ℝ) * (-iteratedDeriv 2 (cgf id ν) (-s))) s :=
    (hdμ.const_mul (m : ℝ)).add (hdν.const_mul (n : ℝ))
  convert hcomb using 1
  dsimp [cgfImbalance]
  ring

theorem deriv_tiltedMeanPhi {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (m n : ℕ) {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) :
    deriv (tiltedMeanPhi μ ν m n) s = cgfImbalance μ ν s m n :=
  (hasDerivAt_tiltedMeanPhi m n hs).deriv

/-- Derivative of `s ↦ Δ_s(m, n)` at any `s ∈ 𝒥`:
`Δ'_s(m, n) = m K_μ'''(s) + n K_ν'''(-s)` (`thm:variance`). -/
theorem hasDerivAt_cgfImbalance {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (m n : ℕ) {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) :
    HasDerivAt (fun t => cgfImbalance μ ν t m n)
      ((m : ℝ) * iteratedDeriv 3 (cgf id μ) s + (n : ℝ) * iteratedDeriv 3 (cgf id ν) (-s)) s := by
  obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  have hdμ : HasDerivAt (iteratedDeriv 2 (cgf id μ)) (iteratedDeriv 3 (cgf id μ) s) s := by
    have h := (analyticOnNhd_iteratedDeriv_cgf id μ 2 s hsμ).differentiableAt.hasDerivAt
    rwa [← iteratedDeriv_succ] at h
  have hdν_base : HasDerivAt (iteratedDeriv 2 (cgf id ν))
      (iteratedDeriv 3 (cgf id ν) (-s)) (-s) := by
    have h := (analyticOnNhd_iteratedDeriv_cgf id ν 2 (-s) hsν).differentiableAt.hasDerivAt
    rwa [← iteratedDeriv_succ] at h
  have hdν : HasDerivAt (fun t => iteratedDeriv 2 (cgf id ν) (-t))
      (-iteratedDeriv 3 (cgf id ν) (-s)) s := by
    have hc : HasDerivAt (fun t => iteratedDeriv 2 (cgf id ν) (-t))
        (iteratedDeriv 3 (cgf id ν) (-s) * (-1)) s :=
      hdν_base.comp s (hasDerivAt_id s).neg
    convert hc using 1
    ring
  have hcomb : HasDerivAt (fun t => cgfImbalance μ ν t m n)
      ((m : ℝ) * iteratedDeriv 3 (cgf id μ) s - (n : ℝ) * (-iteratedDeriv 3 (cgf id ν) (-s))) s :=
    (hdμ.const_mul (m : ℝ)).sub (hdν.const_mul (n : ℝ))
  convert hcomb using 1
  ring

/-- Second derivative of `φ_{m,n}` at any `s ∈ 𝒥`:
`φ''_{m,n}(s) = m K_μ'''(s) + n K_ν'''(-s)` (`thm:variance`). -/
theorem iteratedDeriv_two_tiltedMeanPhi {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (m n : ℕ) {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) :
    iteratedDeriv 2 (tiltedMeanPhi μ ν m n) s =
      (m : ℝ) * iteratedDeriv 3 (cgf id μ) s + (n : ℝ) * iteratedDeriv 3 (cgf id ν) (-s) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hloc : deriv (tiltedMeanPhi μ ν m n) =ᶠ[𝓝 s] fun t => cgfImbalance μ ν t m n := by
    filter_upwards [isOpen_interior.mem_nhds hs] with t ht
    exact deriv_tiltedMeanPhi m n ht
  exact (hloc.hasDerivAt_iff.mpr (hasDerivAt_cgfImbalance m n hs)).deriv

/-- Explicit decomposition of `φ''_{m,n}(0)` in terms of the nonlinearity coefficient `C_3(μ, ν)`
and the zero-tilt variance imbalance `Δ_0(m, n)` (`thm:variance`):
`φ''_{m,n}(0) = n Var(ν) C_3(μ, ν) + (κ_3(μ) / Var(μ)) Δ_0(m, n)`. -/
theorem iteratedDeriv_two_tiltedMeanPhi_zero {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν))
    (m n : ℕ) :
    iteratedDeriv 2 (tiltedMeanPhi μ ν m n) 0 =
      (n : ℝ) * Var[id; ν] * nonlinearityCoeff μ ν +
        (thirdCumulant μ / Var[id; μ]) * ((m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]) := by
  obtain ⟨a, ha, hJ⟩ := exists_Icc_subset_stationaryTiltDomain hdom
  have h0J : (0 : ℝ) ∈ stationaryTiltDomain μ ν := hJ ⟨by linarith, by linarith⟩
  rw [interior_inter] at hdom
  have hμ₂ : MemLp id 2 μ := memLp_of_mem_interior_integrableExpSet hdom.1 2
  have hν₂ : MemLp id 2 ν := memLp_of_mem_interior_integrableExpSet hdom.2 2
  have hva : (Var[id; μ]) ≠ 0 := (variance_pos_of_ne_dirac hnμ hμ₂).ne'
  have hvb : (Var[id; ν]) ≠ 0 := (variance_pos_of_ne_dirac hnν hν₂).ne'
  rw [iteratedDeriv_two_tiltedMeanPhi m n h0J, neg_zero,
    iteratedDeriv_three_cgf_zero hdom.1, iteratedDeriv_three_cgf_zero hdom.2]
  unfold nonlinearityCoeff
  field_simp [hva, hvb]
  ring

end TiltedMeanFunction

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (D : ConditionalUpdate μ ν)

/-- At any interior opposite tilt `s ∈ 𝒥`, the common-uniform height `D.coupledHeight s (-s) · m n`
is integrable and has expectation `tiltedMeanPhi μ ν m n s = m K_μ'(s) + n K_ν'(-s)`
(`prop:moments`, `cor:opposite-tilts`). -/
theorem integral_coupledHeight_oppositeTilt {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν)
    (m n : ℕ) :
    Integrable (fun ω => D.coupledHeight s (-s) ω m n) uniformInputMeasure ∧
      (∫ ω, D.coupledHeight s (-s) ω m n ∂uniformInputMeasure = tiltedMeanPhi μ ν m n s) := by
  obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  have hintμ : Integrable (fun x => Real.exp (s * x)) μ :=
    interior_subset (s := integrableExpSet id μ) hsμ
  have hintν : Integrable (fun y => Real.exp (-s * y)) ν :=
    interior_subset (s := integrableExpSet id ν) hsν
  let μs := μ.tilted (fun x => s * x)
  let νs := ν.tilted (fun y => -s * y)
  let _ : IsProbabilityMeasure μs := isProbabilityMeasure_tilted hintμ
  let _ : IsProbabilityMeasure νs := isProbabilityMeasure_tilted hintν
  have hμs₁ : Integrable id μs :=
    (memLp_tilted_mul hsμ 2).integrable (by norm_num)
  have hνs₁ : Integrable id νs :=
    (memLp_tilted_mul hsν 2).integrable (by norm_num)
  obtain ⟨hH_int, hH_mean⟩ := (D.oppositeTilt s hintμ hintν).height_mean hμs₁ hνs₁ m n
  have hmp := measurePreserving_boundaryQuantileEnvironment μs νs
  have hsame : (D.oppositeTilt s hintμ hintν).inputHeight = D.inputHeight := rfl
  rw [hsame] at hH_int hH_mean
  have hU_int : Integrable (fun ω => D.coupledHeight s (-s) ω m n) uniformInputMeasure :=
    hmp.integrable_comp_of_integrable hH_int
  have hU_mean : ∫ ω, D.coupledHeight s (-s) ω m n ∂uniformInputMeasure =
      ∫ ω, D.inputHeight ω m n ∂inputMeasure μs νs :=
    hmp.hasLaw.integral_comp (D.measurable_inputHeight m n).aestronglyMeasurable
  refine ⟨hU_int, ?_⟩
  rw [hU_mean, hH_mean, ← deriv_cgf_eq_integral_tilted hsμ, ← deriv_cgf_eq_integral_tilted hsν]
  rfl

/-- At zero tilt (`0 ∈ int(𝒟(μ) ∩ 𝒟(ν))`), `tiltedMeanPhi μ ν m n 0` equals the stationary height
expectation `𝔼[H_{m,n}]` on `inputMeasure μ ν`. -/
theorem integral_inputHeight_eq_tiltedMeanPhi_zero
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν)) (m n : ℕ) :
    Integrable (fun ω => D.inputHeight ω m n) (inputMeasure μ ν) ∧
      (∫ ω, D.inputHeight ω m n ∂inputMeasure μ ν = tiltedMeanPhi μ ν m n 0) := by
  rw [interior_inter] at hdom
  have hμ₁ : Integrable id μ :=
    (memLp_of_mem_interior_integrableExpSet hdom.1 2).integrable (by norm_num)
  have hν₁ : Integrable id ν :=
    (memLp_of_mem_interior_integrableExpSet hdom.2 2).integrable (by norm_num)
  obtain ⟨hint, hmean⟩ := D.height_mean hμ₁ hν₁ m n
  refine ⟨hint, ?_⟩
  rw [hmean, ← deriv_cgf_zero_eq_integral hdom.1, ← deriv_cgf_zero_eq_integral hdom.2]
  simp [tiltedMeanPhi]

/-- In the zero-tilt characteristic window (`c₀ N ≤ max(m, n) ≤ C₀ N` and
`|m Var(μ) - n Var(ν)| ≤ A N^{2/3}`), both coordinates `m` and `n` are bounded below by a positive
multiple of `N` for all sufficiently large `N`. -/
theorem exists_window_coord_lower
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hμ₂ : MemLp id 2 μ) (hν₂ : MemLp id 2 ν)
    {c₀ A : ℝ} (hc₀ : 0 < c₀) (hA : 0 ≤ A) :
    ∃ c_coord > 0, ∃ N₁ ≥ (1 : ℝ), ∀ {N : ℝ}, N₁ ≤ N →
      ∀ {m n : ℕ},
        c₀ * N ≤ max (m : ℝ) (n : ℝ) →
        |(m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]| ≤ A * N ^ (2 / 3 : ℝ) →
        c_coord * N ≤ (m : ℝ) ∧ c_coord * N ≤ (n : ℝ) := by
  let a : ℝ := Var[id; μ]
  let b : ℝ := Var[id; ν]
  have ha : 0 < a := variance_pos_of_ne_dirac hnμ hμ₂
  have hb : 0 < b := variance_pos_of_ne_dirac hnν hν₂
  let c_coord : ℝ := min c₀ (min (b * c₀ / (2 * a)) (a * c₀ / (2 * b)))
  have hc_pos : 0 < c_coord := by
    dsimp [c_coord]
    exact lt_min hc₀ (lt_min (by positivity) (by positivity))
  let B : ℝ := max (2 * A / (a * c₀)) (2 * A / (b * c₀))
  have hB_nn : 0 ≤ B := le_max_of_le_left (by positivity)
  let N₁ : ℝ := max 1 (B ^ 3)
  have hN₁_ge : (1 : ℝ) ≤ N₁ := le_max_left _ _
  refine ⟨c_coord, hc_pos, N₁, hN₁_ge, ?_⟩
  intro N hN m n hmin hwin
  have hN_pos : 0 < N := (zero_lt_one.trans_le hN₁_ge).trans_le hN
  have hB_le_N13 : B ≤ N ^ (1 / 3 : ℝ) := by
    have hB3 : B ^ 3 ≤ N := (le_max_right 1 (B ^ 3)).trans hN
    have hrpow := Real.rpow_le_rpow (pow_nonneg hB_nn 3) hB3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hB_cancel : (B ^ 3) ^ (1 / 3 : ℝ) = B := by
      rw [← Real.rpow_natCast B 3, ← Real.rpow_mul hB_nn]
      norm_num
    rwa [hB_cancel] at hrpow
  have hN_split : N ^ (2 / 3 : ℝ) * N ^ (1 / 3 : ℝ) = N := by
    rw [← Real.rpow_add hN_pos]
    norm_num
  have hAN_a : A * N ^ (2 / 3 : ℝ) ≤ (a * c₀ / 2) * N := by
    have h1 : 2 * A / (a * c₀) ≤ N ^ (1 / 3 : ℝ) := (le_max_left _ _).trans hB_le_N13
    have h2 : A ≤ (a * c₀ / 2) * N ^ (1 / 3 : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a * c₀ / 2)
      have hcancel : (a * c₀ / 2) * (2 * A / (a * c₀)) = A := by
        field_simp [ha.ne', hc₀.ne']
      linarith
    calc
      A * N ^ (2 / 3 : ℝ) ≤ ((a * c₀ / 2) * N ^ (1 / 3 : ℝ)) * N ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN_pos.le _)
      _ = (a * c₀ / 2) * (N ^ (2 / 3 : ℝ) * N ^ (1 / 3 : ℝ)) := by ring
      _ = (a * c₀ / 2) * N := by rw [hN_split]
  have hAN_b : A * N ^ (2 / 3 : ℝ) ≤ (b * c₀ / 2) * N := by
    have h1 : 2 * A / (b * c₀) ≤ N ^ (1 / 3 : ℝ) := (le_max_right _ _).trans hB_le_N13
    have h2 : A ≤ (b * c₀ / 2) * N ^ (1 / 3 : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ b * c₀ / 2)
      have hcancel : (b * c₀ / 2) * (2 * A / (b * c₀)) = A := by
        field_simp [hb.ne', hc₀.ne']
      linarith
    calc
      A * N ^ (2 / 3 : ℝ) ≤ ((b * c₀ / 2) * N ^ (1 / 3 : ℝ)) * N ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN_pos.le _)
      _ = (b * c₀ / 2) * (N ^ (2 / 3 : ℝ) * N ^ (1 / 3 : ℝ)) := by ring
      _ = (b * c₀ / 2) * N := by rw [hN_split]
  rcases abs_le.mp hwin with ⟨hwin_l, hwin_r⟩
  change -(A * N ^ (2 / 3 : ℝ)) ≤ (m : ℝ) * a - (n : ℝ) * b at hwin_l
  change (m : ℝ) * a - (n : ℝ) * b ≤ A * N ^ (2 / 3 : ℝ) at hwin_r
  rcases max_choice (m : ℝ) (n : ℝ) with hmax_m | hmax_n
  · rw [hmax_m] at hmin
    have hm_ge : c_coord * N ≤ (m : ℝ) :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hN_pos.le).trans hmin
    have hnb_ge : (a * c₀ / 2) * N ≤ (n : ℝ) * b := by nlinarith
    have hn_ge1 : (a * c₀ / (2 * b)) * N ≤ (n : ℝ) := by
      have := (div_le_iff₀ hb).mpr (by linarith : (a * c₀ / 2) * N ≤ (n : ℝ) * b)
      convert this using 1; ring
    have hc_le_n : c_coord ≤ a * c₀ / (2 * b) :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨hm_ge, (mul_le_mul_of_nonneg_right hc_le_n hN_pos.le).trans hn_ge1⟩
  · rw [hmax_n] at hmin
    have hn_ge : c_coord * N ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hN_pos.le).trans hmin
    have hma_ge : (b * c₀ / 2) * N ≤ (m : ℝ) * a := by nlinarith
    have hm_ge1 : (b * c₀ / (2 * a)) * N ≤ (m : ℝ) := by
      have := (div_le_iff₀ ha).mpr (by linarith : (b * c₀ / 2) * N ≤ (m : ℝ) * a)
      convert this using 1; ring
    have hc_le_m : c_coord ≤ b * c₀ / (2 * a) :=
      (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨(mul_le_mul_of_nonneg_right hc_le_m hN_pos.le).trans hm_ge1, hn_ge⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem taylor_neg_step_lower {φ φ' φ'' : ℝ → ℝ} {ε B : ℝ} (hε : 0 ≤ ε)
    (hdφ : ∀ u ∈ Icc (-ε) 0, HasDerivAt φ (φ' u) u)
    (hdφ' : ∀ u ∈ Icc (-ε) 0, HasDerivAt φ' (φ'' u) u)
    (hlow : ∀ u ∈ Icc (-ε) 0, B ≤ φ'' u) :
    (1 / 2) * B * ε ^ 2 - ε * φ' 0 ≤ φ (-ε) - φ 0 := by
  let g : ℝ → ℝ := fun t => φ (-t) - φ 0 + t * φ' 0 - (1 / 2) * B * t ^ 2
  let g' : ℝ → ℝ := fun t => -φ' (-t) + φ' 0 - B * t
  have hsq : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := fun t => by
    simpa using hasDerivAt_pow 2 t
  have hdg : ∀ t ∈ Icc 0 ε, HasDerivAt g (g' t) t := by
    intro t ht
    have hnt : -t ∈ Icc (-ε) 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 : HasDerivAt (fun s => φ (-s)) (-φ' (-t)) t := by
      simpa [Function.comp_def] using (hdφ (-t) hnt).comp t (hasDerivAt_id t).neg
    have h2 : HasDerivAt (fun s => s * φ' 0) (φ' 0) t := by
      simpa using (hasDerivAt_id t).mul_const (φ' 0)
    have h3 : HasDerivAt (fun s => (1 / 2) * B * s ^ 2) (B * t) t := by
      have hc := (hsq t).const_mul ((1 / 2) * B)
      convert hc using 1; ring
    exact ((h1.sub_const (φ 0)).add h2).sub h3
  have hdg' : ∀ t ∈ Icc 0 ε, HasDerivAt g' (φ'' (-t) - B) t := by
    intro t ht
    have hnt : -t ∈ Icc (-ε) 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 : HasDerivAt (fun s => -φ' (-s)) (φ'' (-t)) t := by
      simpa [Function.comp_def, Pi.neg_def] using ((hdφ' (-t) hnt).comp t (hasDerivAt_id t).neg).neg
    have h2 : HasDerivAt (fun s => B * s) B t := by
      simpa using (hasDerivAt_id t).const_mul B
    exact (h1.add_const (φ' 0)).sub h2
  have hg'_mono : MonotoneOn g' (Icc 0 ε) := monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
    (fun t ht => (hdg' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdg' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht' := interior_subset ht
      rw [(hdg' t ht').deriv]
      have := hlow (-t) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
      linarith)
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg'_nn : ∀ t ∈ Icc 0 ε, 0 ≤ g' t := fun t ht => by
    simpa [hg'0] using hg'_mono ⟨le_rfl, hε⟩ ht ht.1
  have hg_mono : MonotoneOn g (Icc 0 ε) := monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
    (fun t ht => (hdg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht' := interior_subset ht
      rw [(hdg t ht').deriv]
      exact hg'_nn t ht')
  have hg0 : g 0 = 0 := by simp [g]
  have hgε : 0 ≤ g ε := by
    simpa [hg0] using hg_mono ⟨le_rfl, hε⟩ ⟨hε, le_rfl⟩ hε
  dsimp [g] at hgε
  linarith

/-- Uniform two-sided second-derivative bounds `c_2 N ≤ φ''_{m,n}(s)` and `|φ''_{m,n}(s)| ≤ C_2 N`
near zero (`|s| ≤ s_0`) throughout the characteristic window (`eq:phi''_bd`). -/
theorem exists_tiltedMeanPhi_secondDeriv_bounds
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps)
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν))
    {c₀ C₀ A sstar : ℝ} (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀) (hA : 0 ≤ A) (hsstar : 0 < sstar)
    (hJ : Icc (-4 * sstar) (4 * sstar) ⊆ stationaryTiltDomain μ ν) :
    ∃ s₀ ∈ Ioc 0 sstar, ∃ c₂ > 0, ∃ C₂ > 0, ∃ c_coord > 0, ∃ N₁ ≥ (1 : ℝ),
      ∀ {N : ℝ}, N₁ ≤ N →
        ∀ {m n : ℕ},
          c₀ * N ≤ max (m : ℝ) (n : ℝ) →
          max (m : ℝ) (n : ℝ) ≤ C₀ * N →
          |(m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]| ≤ A * N ^ (2 / 3 : ℝ) →
          (c_coord * N ≤ (m : ℝ) ∧ c_coord * N ≤ (n : ℝ)) ∧
            ∀ s ∈ Icc (-s₀) s₀,
              c₂ * N ≤ iteratedDeriv 2 (tiltedMeanPhi μ ν m n) s ∧
                |iteratedDeriv 2 (tiltedMeanPhi μ ν m n) s| ≤ C₂ * N := by
  have hC₀ : 0 < C₀ := hc₀.trans_le hcC
  have hdom' := hdom
  rw [interior_inter] at hdom'
  have hμ₃ : MemLp id 3 μ := memLp_of_mem_interior_integrableExpSet hdom'.1 3
  have hν₃ : MemLp id 3 ν := memLp_of_mem_interior_integrableExpSet hdom'.2 3
  have hμ₂ : MemLp id 2 μ := hμ₃.mono_exponent (by norm_num)
  have hν₂ : MemLp id 2 ν := hν₃.mono_exponent (by norm_num)
  have hva_pos : 0 < Var[id; μ] := variance_pos_of_ne_dirac hnμ hμ₂
  have hvb_pos : 0 < Var[id; ν] := variance_pos_of_ne_dirac hnν hν₂
  -- Strict positivity of `C_3(μ, ν)` from Package B.
  have hC3_pos : 0 < nonlinearityCoeff μ ν := D.nonlinearityCoeff_pos hnμ hnν hμ₃ hν₃ hAPC
  -- Coordinate lower bounds `c_coord * N ≤ m, n` in the window.
  obtain ⟨c_coord, hc_coord_pos, N_coord, hN_coord_ge, hcoord⟩ :=
    exists_window_coord_lower hnμ hnν hμ₂ hν₂ hc₀ hA
  -- Compact-uniform bounds on 3rd and 4th CGF derivatives on `[-sstar, sstar]`.
  obtain ⟨hμI, hνI⟩ :=
    Icc_subset_interior_integrableExpSet_of_stationaryTiltDomain (by ring) hJ
  have hsub_s : Icc (-sstar) sstar ⊆ Icc (-4 * sstar) (4 * sstar) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨M₃μ, _, hM₃μ⟩ := exists_iteratedDeriv_cgf_bound_of_isCompact (X := id) (η := μ)
    isCompact_Icc (hsub_s.trans hμI) 3
  obtain ⟨M₃ν, _, hM₃ν⟩ := exists_iteratedDeriv_cgf_bound_of_isCompact (X := id) (η := ν)
    isCompact_Icc (hsub_s.trans hνI) 3
  obtain ⟨M₄μ, _, hM₄μ⟩ := exists_iteratedDeriv_cgf_bound_of_isCompact (X := id) (η := μ)
    isCompact_Icc (hsub_s.trans hμI) 4
  obtain ⟨M₄ν, _, hM₄ν⟩ := exists_iteratedDeriv_cgf_bound_of_isCompact (X := id) (η := ν)
    isCompact_Icc (hsub_s.trans hνI) 4
  let c_lead : ℝ := c_coord * Var[id; ν] * nonlinearityCoeff μ ν
  have hc_lead_pos : 0 < c_lead := by dsimp [c_lead]; positivity
  let K_err : ℝ := |thirdCumulant μ| / Var[id; μ] * A
  have hK_err_nn : 0 ≤ K_err := by dsimp [K_err]; positivity
  let B_phi : ℝ := 2 * K_err / c_lead
  have hB_phi_nn : 0 ≤ B_phi := by dsimp [B_phi]; positivity
  let N₁ : ℝ := max N_coord (B_phi ^ 3)
  have hN₁_ge : (1 : ℝ) ≤ N₁ := hN_coord_ge.trans (le_max_left _ _)
  let L₄ : ℝ := C₀ * (|M₄μ| + |M₄ν| + 1)
  have hL₄_pos : 0 < L₄ := by dsimp [L₄]; positivity
  let s₀ : ℝ := min sstar (c_lead / (4 * L₄))
  have hs₀_pos : 0 < s₀ := lt_min hsstar (by positivity)
  have hs₀_le : s₀ ≤ sstar := min_le_left _ _
  let c₂ : ℝ := c_lead / 4
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  let C₂ : ℝ := C₀ * (|M₃μ| + |M₃ν| + 1)
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  refine ⟨s₀, ⟨hs₀_pos, hs₀_le⟩, c₂, hc₂_pos, C₂, hC₂_pos, c_coord, hc_coord_pos, N₁, hN₁_ge, ?_⟩
  intro N hN m n hmin hmax hwin
  have hN_ge_one : (1 : ℝ) ≤ N := hN₁_ge.trans hN
  have hN_pos : 0 < N := zero_lt_one.trans_le hN_ge_one
  have hmn_low : c_coord * N ≤ (m : ℝ) ∧ c_coord * N ≤ (n : ℝ) :=
    hcoord ((le_max_left _ _).trans hN) hmin hwin
  have hm_up : (m : ℝ) ≤ C₀ * N := (le_max_left (m : ℝ) (n : ℝ)).trans hmax
  have hn_up : (n : ℝ) ≤ C₀ * N := (le_max_right (m : ℝ) (n : ℝ)).trans hmax
  have hJ_sub : ∀ s ∈ Icc (-sstar) sstar, s ∈ stationaryTiltDomain μ ν := fun s hs =>
    hJ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hphi2_zero : (c_lead / 2) * N ≤ iteratedDeriv 2 (tiltedMeanPhi μ ν m n) 0 := by
    rw [iteratedDeriv_two_tiltedMeanPhi_zero hnμ hnν hdom m n]
    have hlead : c_lead * N ≤ (n : ℝ) * Var[id; ν] * nonlinearityCoeff μ ν := by
      have := mul_le_mul_of_nonneg_right hmn_low.2
        (mul_nonneg (variance_nonneg id ν) hC3_pos.le)
      dsimp [c_lead]
      linarith
    have herr_abs :
        |thirdCumulant μ / Var[id; μ] * ((m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν])| ≤
          K_err * N ^ (2 / 3 : ℝ) := by
      rw [abs_mul, abs_div, abs_of_pos hva_pos]
      dsimp [K_err]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hwin (div_nonneg (abs_nonneg _) hva_pos.le)
    have herr_N : K_err * N ^ (2 / 3 : ℝ) ≤ (c_lead / 2) * N := by
      have hB3 : B_phi ^ 3 ≤ N := (le_max_right _ _).trans hN
      have hrpow := Real.rpow_le_rpow (pow_nonneg hB_phi_nn 3) hB3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have hcancel : (B_phi ^ 3) ^ (1 / 3 : ℝ) = B_phi := by
        rw [← Real.rpow_natCast B_phi 3, ← Real.rpow_mul hB_phi_nn]; norm_num
      rw [hcancel] at hrpow
      have hK_le : K_err ≤ (c_lead / 2) * N ^ (1 / 3 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ c_lead / 2)
        have hc : (c_lead / 2) * B_phi = K_err := by
          dsimp [B_phi]; field_simp [hc_lead_pos.ne']
        linarith
      have hsplit : N ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) = N := by
        rw [← Real.rpow_add hN_pos]; norm_num
      calc
        K_err * N ^ (2 / 3 : ℝ) ≤ ((c_lead / 2) * N ^ (1 / 3 : ℝ)) * N ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hN_pos.le _)
        _ = (c_lead / 2) * (N ^ (1 / 3 : ℝ) * N ^ (2 / 3 : ℝ)) := by ring
        _ = (c_lead / 2) * N := by rw [hsplit]
    have herr_low : -((c_lead / 2) * N) ≤
        (thirdCumulant μ / Var[id; μ]) * ((m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]) := by
      have := (neg_le_abs _).trans herr_abs
      linarith
    linarith
  let ψ : ℝ → ℝ := fun t =>
    (m : ℝ) * iteratedDeriv 3 (cgf id μ) t + (n : ℝ) * iteratedDeriv 3 (cgf id ν) (-t)
  have hψ_deriv : ∀ t ∈ Icc (-s₀) s₀,
      HasDerivAt ψ ((m : ℝ) * iteratedDeriv 4 (cgf id μ) t -
        (n : ℝ) * iteratedDeriv 4 (cgf id ν) (-t)) t ∧
      |(m : ℝ) * iteratedDeriv 4 (cgf id μ) t -
        (n : ℝ) * iteratedDeriv 4 (cgf id ν) (-t)| ≤ L₄ * N := by
    intro t ht
    have ht_star : t ∈ Icc (-sstar) sstar :=
      ⟨by linarith [ht.1, hs₀_le], by linarith [ht.2, hs₀_le]⟩
    have hnt_star : -t ∈ Icc (-sstar) sstar :=
      ⟨by linarith [ht.2, hs₀_le], by linarith [ht.1, hs₀_le]⟩
    have hdμ : HasDerivAt (iteratedDeriv 3 (cgf id μ)) (iteratedDeriv 4 (cgf id μ) t) t := by
      have h := (analyticOnNhd_iteratedDeriv_cgf id μ 3 t ((hsub_s.trans hμI) ht_star)).differentiableAt.hasDerivAt
      rwa [← iteratedDeriv_succ] at h
    have hdν_b : HasDerivAt (iteratedDeriv 3 (cgf id ν))
        (iteratedDeriv 4 (cgf id ν) (-t)) (-t) := by
      have h := (analyticOnNhd_iteratedDeriv_cgf id ν 3 (-t) ((hsub_s.trans hνI) hnt_star)).differentiableAt.hasDerivAt
      rwa [← iteratedDeriv_succ] at h
    have hdν : HasDerivAt (fun u => iteratedDeriv 3 (cgf id ν) (-u))
        (-iteratedDeriv 4 (cgf id ν) (-t)) t := by
      simpa [Function.comp_def] using hdν_b.comp t (hasDerivAt_id t).neg
    have hcomb : HasDerivAt ψ
        ((m : ℝ) * iteratedDeriv 4 (cgf id μ) t -
          (n : ℝ) * iteratedDeriv 4 (cgf id ν) (-t)) t := by
      have := (hdμ.const_mul (m : ℝ)).add (hdν.const_mul (n : ℝ))
      convert this using 1; ring
    have hb1 : |iteratedDeriv 4 (cgf id μ) t| ≤ |M₄μ| :=
      (hM₄μ t ht_star).trans (le_abs_self M₄μ)
    have hb2 : |iteratedDeriv 4 (cgf id ν) (-t)| ≤ |M₄ν| :=
      (hM₄ν (-t) hnt_star).trans (le_abs_self M₄ν)
    have hbd : |(m : ℝ) * iteratedDeriv 4 (cgf id μ) t -
        (n : ℝ) * iteratedDeriv 4 (cgf id ν) (-t)| ≤ L₄ * N := by
      calc
        |(m : ℝ) * iteratedDeriv 4 (cgf id μ) t - (n : ℝ) * iteratedDeriv 4 (cgf id ν) (-t)|
          ≤ |(m : ℝ) * iteratedDeriv 4 (cgf id μ) t| + |(n : ℝ) * iteratedDeriv 4 (cgf id ν) (-t)| :=
            abs_sub _ _
        _ = (m : ℝ) * |iteratedDeriv 4 (cgf id μ) t| + (n : ℝ) * |iteratedDeriv 4 (cgf id ν) (-t)| := by
            simp only [abs_mul, Nat.abs_cast]
        _ ≤ (C₀ * N) * |M₄μ| + (C₀ * N) * |M₄ν| :=
            add_le_add (mul_le_mul hm_up hb1 (abs_nonneg _) (by positivity))
              (mul_le_mul hn_up hb2 (abs_nonneg _) (by positivity))
        _ ≤ L₄ * N := by dsimp [L₄]; nlinarith
    exact ⟨hcomb, hbd⟩
  refine ⟨hmn_low, fun s hs => ?_⟩
  have hs_star : s ∈ Icc (-sstar) sstar :=
    ⟨by linarith [hs.1, hs₀_le], by linarith [hs.2, hs₀_le]⟩
  have hns_star : -s ∈ Icc (-sstar) sstar :=
    ⟨by linarith [hs.2, hs₀_le], by linarith [hs.1, hs₀_le]⟩
  have h0_s₀ : (0 : ℝ) ∈ Icc (-s₀) s₀ := ⟨by linarith, hs₀_pos.le⟩
  have h0_star : (0 : ℝ) ∈ Icc (-sstar) sstar := ⟨by linarith, hsstar.le⟩
  have hup : |iteratedDeriv 2 (tiltedMeanPhi μ ν m n) s| ≤ C₂ * N := by
    rw [iteratedDeriv_two_tiltedMeanPhi m n (hJ_sub s hs_star)]
    have h1 : |iteratedDeriv 3 (cgf id μ) s| ≤ |M₃μ| :=
      (hM₃μ s hs_star).trans (le_abs_self M₃μ)
    have h2 : |iteratedDeriv 3 (cgf id ν) (-s)| ≤ |M₃ν| :=
      (hM₃ν (-s) hns_star).trans (le_abs_self M₃ν)
    calc
      |(m : ℝ) * iteratedDeriv 3 (cgf id μ) s + (n : ℝ) * iteratedDeriv 3 (cgf id ν) (-s)|
        ≤ |(m : ℝ) * iteratedDeriv 3 (cgf id μ) s| + |(n : ℝ) * iteratedDeriv 3 (cgf id ν) (-s)| :=
          abs_add_le _ _
      _ = (m : ℝ) * |iteratedDeriv 3 (cgf id μ) s| + (n : ℝ) * |iteratedDeriv 3 (cgf id ν) (-s)| := by
          simp only [abs_mul, Nat.abs_cast]
      _ ≤ (C₀ * N) * |M₃μ| + (C₀ * N) * |M₃ν| :=
          add_le_add (mul_le_mul hm_up h1 (abs_nonneg _) (by positivity))
            (mul_le_mul hn_up h2 (abs_nonneg _) (by positivity))
      _ ≤ C₂ * N := by dsimp [C₂]; nlinarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ) (s := Icc (-s₀) s₀)
    (C := L₄ * N) (fun t ht => (hψ_deriv t ht).1.hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact (hψ_deriv t ht).2)
    (convex_Icc (-s₀) s₀) h0_s₀ hs
  simp only [Real.norm_eq_abs, sub_zero] at hmvt
  have hψ0 : iteratedDeriv 2 (tiltedMeanPhi μ ν m n) 0 = ψ 0 :=
    iteratedDeriv_two_tiltedMeanPhi m n (hJ_sub 0 h0_star)
  have hψs : iteratedDeriv 2 (tiltedMeanPhi μ ν m n) s = ψ s :=
    iteratedDeriv_two_tiltedMeanPhi m n (hJ_sub s hs_star)
  have hs_abs : |s| ≤ s₀ := abs_le.mpr hs
  have hs₀_bd : L₄ * N * s₀ ≤ (c_lead / 4) * N := by
    have h1 : s₀ ≤ c_lead / (4 * L₄) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L₄ * N)
    have hc : L₄ * N * (c_lead / (4 * L₄)) = (c_lead / 4) * N := by
      field_simp [hL₄_pos.ne']
    linarith
  have hdiff_lip : |iteratedDeriv 2 (tiltedMeanPhi μ ν m n) 0 -
      iteratedDeriv 2 (tiltedMeanPhi μ ν m n) s| ≤ (c_lead / 4) * N := by
    rw [hψ0, hψs, abs_sub_comm]
    exact hmvt.trans ((mul_le_mul_of_nonneg_left hs_abs (by positivity)).trans hs₀_bd)
  have hlow : c₂ * N ≤ iteratedDeriv 2 (tiltedMeanPhi μ ν m n) s := by
    have := (le_abs_self _).trans hdiff_lip
    dsimp [c₂]
    linarith
  exact ⟨hlow, hup⟩

/-- Uniform mean-separation lower bound `𝔼[H^{(-ε,ε)}_{m,n}] - 𝔼[H_{m,n}] ≥ a ϑ^2 N^{1/3}`
(`eq:variance-tilt-separation`) together with tilted variance and vertical exit-mean bounds
(`eq:variance-tilted-controls`). -/
theorem exists_tilt_separation_and_controls
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps)
    (hdom : 0 ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν))
    {c₀ C₀ A sstar : ℝ} (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀) (hA : 0 ≤ A) (hsstar : 0 < sstar)
    (hJ : Icc (-4 * sstar) (4 * sstar) ⊆ stationaryTiltDomain μ ν) :
    ∃ s₀ ∈ Ioc 0 sstar, ∃ a > 0, ∃ ϑ₀ ≥ (1 : ℝ), ∃ C_tilt > 0, ∃ c_coord > 0, ∃ N₁ ≥ (1 : ℝ),
      ∀ {ϑ N : ℝ}, ϑ₀ ≤ ϑ → N₁ ≤ N →
        let ε := ϑ * N ^ (-1 / 3 : ℝ)
        ε ≤ s₀ →
        ∀ {m n : ℕ},
          c₀ * N ≤ max (m : ℝ) (n : ℝ) →
          max (m : ℝ) (n : ℝ) ≤ C₀ * N →
          |(m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν]| ≤ A * N ^ (2 / 3 : ℝ) →
          (c_coord * N ≤ (m : ℝ) ∧ c_coord * N ≤ (n : ℝ)) ∧
            a * ϑ ^ 2 * N ^ (1 / 3 : ℝ) ≤
              (∫ ω, D.coupledHeight (-ε) ε ω m n ∂uniformInputMeasure) -
                (∫ ω, D.inputHeight ω m n ∂inputMeasure μ ν) ∧
            D.coupledHeightVariance (-ε) ε m n ≤ C_tilt * ϑ * N ^ (2 / 3 : ℝ) ∧
            D.coupledAnnealedExit hAPC.monotoneOnGaps (-ε) ε
                (fun (p : UpRightPath m n) => p.exit.2) ≤
              C_tilt * ϑ * N ^ (2 / 3 : ℝ) := by
  have hC₀ : 0 < C₀ := hc₀.trans_le hcC
  have hdom' := hdom
  rw [interior_inter] at hdom'
  obtain ⟨s₀, ⟨hs₀_pos, hs₀_le⟩, c₂, hc₂_pos, C₂, hC₂_pos, c_coord, hc_coord_pos, N₁, hN₁_ge,
    hphi2⟩ :=
    D.exists_tiltedMeanPhi_secondDeriv_bounds hnμ hnν hAPC hdom hc₀ hcC hA hsstar hJ
  obtain ⟨vmin, _, hvmin_pos, _, hvcurv⟩ :=
    exists_uniform_cgf_curvatures hnμ hnν hsstar hJ
  obtain ⟨C_ex, hC_ex_pos, hexits⟩ :=
    D.variance_exits hnμ hnν hAPC hsstar hC₀ hJ
  let a : ℝ := c₂ / 4
  have ha_pos : 0 < a := by dsimp [a]; positivity
  let ϑ₀ : ℝ := max 1 (4 * A / c₂)
  have hϑ₀_ge : (1 : ℝ) ≤ ϑ₀ := le_max_left _ _
  let C_tilt : ℝ := max (A + C₂ + C_ex) ((A + C₂) / vmin + C_ex)
  have hC_tilt_pos : 0 < C_tilt :=
    lt_of_lt_of_le (by positivity : 0 < A + C₂ + C_ex) (le_max_left _ _)
  refine ⟨s₀, ⟨hs₀_pos, hs₀_le⟩, a, ha_pos, ϑ₀, hϑ₀_ge, C_tilt, hC_tilt_pos,
    c_coord, hc_coord_pos, N₁, hN₁_ge, ?_⟩
  intro ϑ N hϑ hN ε hε_s₀ m n hmin hmax hwin
  have hN_ge_one : (1 : ℝ) ≤ N := hN₁_ge.trans hN
  have hN_pos : 0 < N := zero_lt_one.trans_le hN_ge_one
  have hϑ_ge_one : (1 : ℝ) ≤ ϑ := hϑ₀_ge.trans hϑ
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_sstar : ε ≤ sstar := hε_s₀.trans hs₀_le
  have hJ_sub : ∀ s ∈ Icc (-sstar) sstar, s ∈ stationaryTiltDomain μ ν := fun s hs =>
    hJ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hmn_low, hphi2_bounds⟩ := hphi2 hN hmin hmax hwin
  -- 1. Mean separation `φ(-ε) - φ(0) ≥ -ε * Δ_0 + (1/2) * c₂ * N * ε^2 ≥ a * ϑ^2 * N^{1/3}`.
  have hmean_sep :
      a * ϑ ^ 2 * N ^ (1 / 3 : ℝ) ≤
        (∫ ω, D.coupledHeight (-ε) ε ω m n ∂uniformInputMeasure) -
          (∫ ω, D.inputHeight ω m n ∂inputMeasure μ ν) := by
    have hneg_mem : -ε ∈ stationaryTiltDomain μ ν :=
      hJ_sub (-ε) ⟨by linarith, by linarith⟩
    have hmean_hat := (D.integral_coupledHeight_oppositeTilt hneg_mem m n).2
    rw [neg_neg] at hmean_hat
    have hmean_0 := (D.integral_inputHeight_eq_tiltedMeanPhi_zero hdom m n).2
    rw [hmean_hat, hmean_0]
    have htaylor := taylor_neg_step_lower (φ := tiltedMeanPhi μ ν m n)
      (φ' := fun u => cgfImbalance μ ν u m n)
      (φ'' := iteratedDeriv 2 (tiltedMeanPhi μ ν m n))
      (ε := ε) (B := c₂ * N) hε_pos.le
      (fun u hu => hasDerivAt_tiltedMeanPhi m n
        (hJ_sub u ⟨by linarith [hu.1], by linarith [hu.2]⟩))
      (fun u hu => by
        have huJ := hJ_sub u ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [iteratedDeriv_two_tiltedMeanPhi m n huJ]
        exact hasDerivAt_cgfImbalance m n huJ)
      (fun u hu => (hphi2_bounds u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1)
    have hΔ₀_eq : cgfImbalance μ ν 0 m n = (m : ℝ) * Var[id; μ] - (n : ℝ) * Var[id; ν] := by
      dsimp [cgfImbalance]
      rw [neg_zero, iteratedDeriv_two_cgf_zero hdom'.1, iteratedDeriv_two_cgf_zero hdom'.2]
    have hrpow1 : N * (N ^ (-1 / 3 : ℝ)) ^ 2 = N ^ (1 / 3 : ℝ) := by
      have hN1 : N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      calc
        N * (N ^ (-1 / 3 : ℝ)) ^ 2 = N ^ (1 : ℝ) * (N ^ (-1 / 3 : ℝ) * N ^ (-1 / 3 : ℝ)) := by
          rw [← hN1, sq]
        _ = N ^ (1 / 3 : ℝ) := by
          rw [← mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          norm_num
    have hrpow2 : N ^ (-1 / 3 : ℝ) * N ^ (2 / 3 : ℝ) = N ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have hquad_term : (1 / 2) * (c₂ * N) * ε ^ 2 = (c₂ / 2) * ϑ ^ 2 * N ^ (1 / 3 : ℝ) := by
      calc
        (1 / 2) * (c₂ * N) * ε ^ 2 = (c₂ / 2) * ϑ ^ 2 * (N * (N ^ (-1 / 3 : ℝ)) ^ 2) := by
          dsimp [ε]; ring
        _ = (c₂ / 2) * ϑ ^ 2 * N ^ (1 / 3 : ℝ) := by rw [hrpow1]
    have hlin_term : ε * cgfImbalance μ ν 0 m n ≤ A * ϑ * N ^ (1 / 3 : ℝ) := by
      have habs_Δ₀ : cgfImbalance μ ν 0 m n ≤ A * N ^ (2 / 3 : ℝ) := by
        rw [hΔ₀_eq]; exact (le_abs_self _).trans hwin
      calc
        ε * cgfImbalance μ ν 0 m n ≤ ε * (A * N ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left habs_Δ₀ hε_pos.le
        _ = A * ϑ * (N ^ (-1 / 3 : ℝ) * N ^ (2 / 3 : ℝ)) := by dsimp [ε]; ring
        _ = A * ϑ * N ^ (1 / 3 : ℝ) := by rw [hrpow2]
    have hϑ_dom : A ≤ (c₂ / 4) * ϑ := by
      have h4A : 4 * A / c₂ ≤ ϑ := (le_max_right _ _).trans hϑ
      have := mul_le_mul_of_nonneg_left h4A (by positivity : 0 ≤ c₂ / 4)
      have hc : (c₂ / 4) * (4 * A / c₂) = A := by field_simp [hc₂_pos.ne']
      linarith
    have hN13_nn : 0 ≤ N ^ (1 / 3 : ℝ) := Real.rpow_nonneg hN_pos.le _
    have hcoeff : a * ϑ ^ 2 ≤ (c₂ / 2) * ϑ ^ 2 - A * ϑ := by
      dsimp [a]; nlinarith [hϑ_ge_one, hϑ_dom]
    have hcoeff_N : a * ϑ ^ 2 * N ^ (1 / 3 : ℝ) ≤
        ((c₂ / 2) * ϑ ^ 2 - A * ϑ) * N ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hcoeff hN13_nn
    linarith
  -- 2. Tilted imbalance MVT bound `|Δ_{-ε}(m, n)| ≤ (A + C₂) * ϑ * N^{2/3}` and `variance_exits`.
  have hΔ_negε : |cgfImbalance μ ν (-ε) m n| ≤ (A + C₂) * ϑ * N ^ (2 / 3 : ℝ) := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => cgfImbalance μ ν t m n) (s := Icc (-ε) 0) (C := C₂ * N)
      (fun t ht => (hasDerivAt_cgfImbalance m n
        (hJ_sub t ⟨by linarith [ht.1], by linarith [ht.2]⟩)).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs, ← iteratedDeriv_two_tiltedMeanPhi m n
          (hJ_sub t ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
        exact (hphi2_bounds t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2)
      (convex_Icc (-ε) 0) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
    simp only [Real.norm_eq_abs, sub_zero, abs_neg, abs_of_pos hε_pos] at hmvt
    have hΔ0_bd : |cgfImbalance μ ν 0 m n| ≤ A * N ^ (2 / 3 : ℝ) := by
      dsimp [cgfImbalance]
      rwa [neg_zero, iteratedDeriv_two_cgf_zero hdom'.1, iteratedDeriv_two_cgf_zero hdom'.2]
    have hrpow_Nε : N * N ^ (-1 / 3 : ℝ) = N ^ (2 / 3 : ℝ) := by
      have hN1 : N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      calc
        N * N ^ (-1 / 3 : ℝ) = N ^ (1 : ℝ) * N ^ (-1 / 3 : ℝ) := by rw [← hN1]
        _ = N ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
    have hstep : C₂ * N * ε = C₂ * ϑ * N ^ (2 / 3 : ℝ) := by
      calc
        C₂ * N * ε = C₂ * ϑ * (N * N ^ (-1 / 3 : ℝ)) := by dsimp [ε]; ring
        _ = C₂ * ϑ * N ^ (2 / 3 : ℝ) := by rw [hrpow_Nε]
    have htri : |cgfImbalance μ ν (-ε) m n| ≤
        |cgfImbalance μ ν (-ε) m n - cgfImbalance μ ν 0 m n| + |cgfImbalance μ ν 0 m n| := by
      have := abs_add_le (cgfImbalance μ ν (-ε) m n - cgfImbalance μ ν 0 m n)
        (cgfImbalance μ ν 0 m n)
      simpa using this
    have hN23_nn : 0 ≤ N ^ (2 / 3 : ℝ) := Real.rpow_nonneg hN_pos.le _
    have hA_ϑ : A * N ^ (2 / 3 : ℝ) ≤ A * ϑ * N ^ (2 / 3 : ℝ) := by
      have : A ≤ A * ϑ := le_mul_of_one_le_right hA hϑ_ge_one
      exact mul_le_mul_of_nonneg_right this hN23_nn
    linarith
  -- Apply `D.variance_exits` at `s = -ε`.
  have hnegε_abs : |-ε| ≤ sstar := by rw [abs_neg, abs_of_pos hε_pos]; exact hε_sstar
  obtain ⟨_, heY_bd, _, hV_bd⟩ := hexits hN_ge_one hnegε_abs hmax
  rw [neg_neg] at heY_bd hV_bd
  have hΔ_def : (m : ℝ) * iteratedDeriv 2 (cgf id μ) (-ε) -
      (n : ℝ) * iteratedDeriv 2 (cgf id ν) ε = cgfImbalance μ ν (-ε) m n := by
    dsimp [cgfImbalance]; rw [neg_neg]
  rw [hΔ_def] at heY_bd hV_bd
  have hN23_nn : 0 ≤ N ^ (2 / 3 : ℝ) := Real.rpow_nonneg hN_pos.le _
  have hV_ctrl : D.coupledHeightVariance (-ε) ε m n ≤ C_tilt * ϑ * N ^ (2 / 3 : ℝ) := by
    have hCex_ϑ : C_ex * N ^ (2 / 3 : ℝ) ≤ C_ex * ϑ * N ^ (2 / 3 : ℝ) := by
      have : C_ex ≤ C_ex * ϑ := le_mul_of_one_le_right hC_ex_pos.le hϑ_ge_one
      exact mul_le_mul_of_nonneg_right this hN23_nn
    have hle_Ctilt : A + C₂ + C_ex ≤ C_tilt := le_max_left _ _
    have hmul_Ctilt : (A + C₂ + C_ex) * ϑ * N ^ (2 / 3 : ℝ) ≤ C_tilt * ϑ * N ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_Ctilt (by positivity)) hN23_nn
    linarith
  have heY_ctrl :
      D.coupledAnnealedExit hAPC.monotoneOnGaps (-ε) ε (fun (p : UpRightPath m n) => p.exit.2) ≤
        C_tilt * ϑ * N ^ (2 / 3 : ℝ) := by
    have hvy_ge : vmin ≤ iteratedDeriv 2 (cgf id ν) ε := by
      have := (hvcurv hnegε_abs).2.1
      rwa [neg_neg] at this
    have hvy_pos : 0 < iteratedDeriv 2 (cgf id ν) ε := hvmin_pos.trans_le hvy_ge
    have hmax_le : max (-cgfImbalance μ ν (-ε) m n) 0 ≤ |cgfImbalance μ ν (-ε) m n| :=
      max_le (neg_le_abs _) (abs_nonneg _)
    have hquot_le :
        max (-cgfImbalance μ ν (-ε) m n) 0 / iteratedDeriv 2 (cgf id ν) ε ≤
          ((A + C₂) / vmin) * ϑ * N ^ (2 / 3 : ℝ) := by
      calc
        max (-cgfImbalance μ ν (-ε) m n) 0 / iteratedDeriv 2 (cgf id ν) ε
          ≤ |cgfImbalance μ ν (-ε) m n| / iteratedDeriv 2 (cgf id ν) ε :=
            div_le_div_of_nonneg_right hmax_le hvy_pos.le
        _ ≤ |cgfImbalance μ ν (-ε) m n| / vmin :=
            div_le_div_of_nonneg_left (abs_nonneg _) hvmin_pos hvy_ge
        _ ≤ ((A + C₂) * ϑ * N ^ (2 / 3 : ℝ)) / vmin :=
            div_le_div_of_nonneg_right hΔ_negε hvmin_pos.le
        _ = ((A + C₂) / vmin) * ϑ * N ^ (2 / 3 : ℝ) := by ring
    have hCex_ϑ : C_ex * N ^ (2 / 3 : ℝ) ≤ C_ex * ϑ * N ^ (2 / 3 : ℝ) := by
      have : C_ex ≤ C_ex * ϑ := le_mul_of_one_le_right hC_ex_pos.le hϑ_ge_one
      exact mul_le_mul_of_nonneg_right this hN23_nn
    have hle_Ctilt : (A + C₂) / vmin + C_ex ≤ C_tilt := le_max_right _ _
    have hmul_Ctilt :
        ((A + C₂) / vmin + C_ex) * ϑ * N ^ (2 / 3 : ℝ) ≤ C_tilt * ϑ * N ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_Ctilt (by positivity)) hN23_nn
    linarith
  exact ⟨hmn_low, hmean_sep, hV_ctrl, heY_ctrl⟩

/-- Under `APC` and nondegenerate boundary laws, `χ'(s) < 0` at every interior opposite tilt
`s ∈ stationaryTiltDomain μ ν` (`eq:characteristic-ratio-derivative`,
`prop:cumulant-dichotomy` (ii)). -/
theorem deriv_characteristicRatio_neg
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps)
    {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) :
    deriv (characteristicRatio μ ν) s < 0 := by
  obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  have hintμ : Integrable (fun x => Real.exp (s * x)) μ :=
    interior_subset (s := integrableExpSet id μ) hsμ
  have hintν : Integrable (fun y => Real.exp (-s * y)) ν :=
    interior_subset (s := integrableExpSet id ν) hsν
  let _ : IsProbabilityMeasure (μ.tilted (fun x => s * x)) := isProbabilityMeasure_tilted hintμ
  let _ : IsProbabilityMeasure (ν.tilted (fun y => -s * y)) := isProbabilityMeasure_tilted hintν
  have hnμ_s := tilted_ne_dirac hnμ hintμ
  have hnν_s := tilted_ne_dirac hnν hintν
  have hμs₃ : MemLp id 3 (μ.tilted (fun x => s * x)) := memLp_tilted_mul hsμ 3
  have hνs₃ : MemLp id 3 (ν.tilted (fun y => -s * y)) := memLp_tilted_mul hsν 3
  have hAPCs : (D.oppositeTilt s hintμ hintν).ApproxPolymerConvexOnGaps :=
    hAPC.oppositeTilt s hintμ hintν
  have hC3_pos : 0 < nonlinearityCoeff (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)) :=
    (D.oppositeTilt s hintμ hintν).nonlinearityCoeff_pos hnμ_s hnν_s hμs₃ hνs₃ hAPCs
  have hχ_pos : 0 < characteristicRatio μ ν s := characteristicRatio_pos hnμ hnν hs
  obtain ⟨hdχ, hC3_eq⟩ := hasDerivAt_characteristicRatio hnμ hnν hs
  rw [hdχ.deriv, hC3_eq]
  nlinarith

/-- Under `APC` and nondegenerate boundary laws, the characteristic ratio `χ` is strictly
decreasing on the entire interior opposite-tilt domain `stationaryTiltDomain μ ν`
(`eq:characteristic-ratio-derivative`, `sec:boundary`). -/
theorem strictAntiOn_characteristicRatio
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hAPC : D.ApproxPolymerConvexOnGaps) :
    StrictAntiOn (characteristicRatio μ ν) (stationaryTiltDomain μ ν) := by
  have hJ_open : IsOpen (stationaryTiltDomain μ ν) := isOpen_interior
  refine strictAntiOn_of_deriv_neg (convex_stationaryTiltDomain μ ν) ?_ ?_
  · intro s hs
    exact (hasDerivAt_characteristicRatio hnμ hnν hs).1.continuousAt.continuousWithinAt
  · intro s hs
    rw [hJ_open.interior_eq] at hs
    exact D.deriv_characteristicRatio_neg hnμ hnν hAPC hs

end ConditionalUpdate

end LatticeGrowth
