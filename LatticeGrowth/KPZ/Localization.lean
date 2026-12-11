module

public import LatticeGrowth.Model.BoundaryCoupling
public import LatticeGrowth.Model.OppositeTilts
public import LatticeGrowth.Model.StationaryTilts
public import LatticeGrowth.Model.TiltMonotonicity
public import Mathlib.Probability.Moments.Tilted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform localization of the stationary gaps

This module proves Proposition `prop:variance-localization` (`eq:variance-localization`) for the
common-uniform stationary height field `H^{(s,-s)}` (`def:field`, `eq:boundary-quantile-coupling`,
`Vmn_def`, `eq:J_def`, `eq:def-G`), together with its specialization and monotone gap-cutoff
transfer used in Proposition `prop:variance-master`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Real

namespace LatticeGrowth

/-- The open domain `𝒥 = int (𝒟(μ) ∩ (-𝒟(ν)))` of admissible opposite stationary tilts
(`eq:J_def`). -/
abbrev stationaryTiltDomain (μ ν : Measure ℝ) : Set ℝ :=
  interior (integrableExpSet id μ ∩ (fun t : ℝ => -t) ⁻¹' integrableExpSet id ν)

/-- Membership in `stationaryTiltDomain μ ν` gives interior exponential integrability of `μ` at `t`
and of `ν` at `-t` (`eq:J_def`). -/
theorem mem_interior_integrableExpSet_of_mem_stationaryTiltDomain {μ ν : Measure ℝ} {t : ℝ}
    (ht : t ∈ stationaryTiltDomain μ ν) :
    t ∈ interior (integrableExpSet id μ) ∧ -t ∈ interior (integrableExpSet id ν) := by
  rw [stationaryTiltDomain, interior_inter] at ht
  exact ⟨ht.1, (Homeomorph.neg ℝ).isOpenMap.interior_preimage_subset_preimage_interior ht.2⟩

/-- A symmetric closed interval `[a, b] ⊆ 𝒥` (with `a = -b`) lies inside the open
exponential-moment interior of both boundary laws (`eq:J_def`). -/
theorem Icc_subset_interior_integrableExpSet_of_stationaryTiltDomain {μ ν : Measure ℝ} {a b : ℝ}
    (hab : a = -b) (hJ : Icc a b ⊆ stationaryTiltDomain μ ν) :
    Icc a b ⊆ interior (integrableExpSet id μ) ∧
      Icc a b ⊆ interior (integrableExpSet id ν) := by
  constructor
  · intro t ht
    exact (mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ ht)).1
  · intro t ht
    have hneg : -t ∈ Icc a b := ⟨by linarith [ht.2, hab], by linarith [ht.1, hab]⟩
    simpa only [neg_neg] using
      (mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ hneg)).2

/-- Exponential moment of one independent opposite-tilted gap `X^{(s)} - Y^{(-s)}` at `-a`,
expressed through the boundary cumulant-generating functions (`Vmn_def`,
`prop:variance-localization`). -/
theorem gapLaw_oppositeTilt_exp_integral {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s a : ℝ)
    (hsμ : Integrable (fun x => exp (s * x)) μ)
    (hsν : Integrable (fun y => exp (-s * y)) ν)
    (hsaμ : Integrable (fun x => exp ((s - a) * x)) μ)
    (hsaν : Integrable (fun y => exp ((-s + a) * y)) ν) :
    (∫ v, exp (-a * v)
      ∂gapLaw (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y))) =
      exp (cgf id μ (s - a) - cgf id μ s + cgf id ν (-s + a) - cgf id ν (-s)) := by
  have : IsProbabilityMeasure (μ.tilted (fun x => s * x)) := isProbabilityMeasure_tilted hsμ
  have : IsProbabilityMeasure (ν.tilted (fun y => -s * y)) := isProbabilityMeasure_tilted hsν
  have hsub : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
  have hexp : Measurable (fun v : ℝ => exp (-a * v)) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_id)
  rw [gapLaw_eq_map, integral_map hsub.aemeasurable hexp.aestronglyMeasurable]
  have hsplit : (fun p : ℝ × ℝ => exp (-a * (p.1 - p.2))) =
      fun p : ℝ × ℝ => exp (-a * p.1) * exp (a * p.2) := by
    funext p
    rw [← Real.exp_add]
    ring_nf
  rw [hsplit, integral_prod_mul (f := fun x => exp (-a * x)) (g := fun y => exp (a * y))]
  have hX : (∫ x, exp (-a * x) ∂μ.tilted (fun x => s * x)) =
      exp (cgf id μ (s - a) - cgf id μ s) := by
    change (∫ x, exp (-a * x) ∂μ.tilted (fun x => s * id x)) = _
    rw [integral_tilted_mul_eq_cgf (X := id) (fun x => exp (-a * x)) hsμ]
    calc
      (∫ x, exp (s * id x - cgf id μ s) • exp (-a * x) ∂μ) =
          exp (-cgf id μ s) * ∫ x, exp ((s - a) * id x) ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [id_eq, smul_eq_mul, ← Real.exp_add]
        ring_nf
      _ = exp (-cgf id μ s) * mgf id μ (s - a) := rfl
      _ = exp (-cgf id μ s) * exp (cgf id μ (s - a)) := by rw [exp_cgf (X := id) hsaμ]
      _ = exp (cgf id μ (s - a) - cgf id μ s) := by
        rw [← Real.exp_add]
        ring_nf
  have hY : (∫ y, exp (a * y) ∂ν.tilted (fun y => -s * y)) =
      exp (cgf id ν (-s + a) - cgf id ν (-s)) := by
    change (∫ y, exp (a * y) ∂ν.tilted (fun y => -s * id y)) = _
    rw [integral_tilted_mul_eq_cgf (X := id) (fun y => exp (a * y)) hsν]
    calc
      (∫ y, exp (-s * id y - cgf id ν (-s)) • exp (a * y) ∂ν) =
          exp (-cgf id ν (-s)) * ∫ y, exp ((-s + a) * id y) ∂ν := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [id_eq, smul_eq_mul, ← Real.exp_add]
        ring_nf
      _ = exp (-cgf id ν (-s)) * mgf id ν (-s + a) := rfl
      _ = exp (-cgf id ν (-s)) * exp (cgf id ν (-s + a)) := by rw [exp_cgf (X := id) hsaν]
      _ = exp (cgf id ν (-s + a) - cgf id ν (-s)) := by
        rw [← Real.exp_add]
        ring_nf
  rw [hX, hY, ← Real.exp_add]
  ring_nf

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)

/-- The common-uniform height field `H^{(a,b)}` (`def:field`, `eq:boundary-quantile-coupling`)
using the chosen conditional-quantile update `D` and boundary tilts `(a, b)`. -/
noncomputable abbrev coupledHeight (a b : ℝ) (ω : InputSite → ℝ) : ℕ → ℕ → ℝ :=
  D.inputHeight (boundaryQuantileEnvironment
    (μ.tilted (fun x => a * x)) (ν.tilted (fun y => b * y)) ω)

/-- The common-uniform height field vanishes at the origin (`def:field`,
`eq:boundary-quantile-coupling`). -/
@[simp] theorem coupledHeight_origin (a b : ℝ) (ω : InputSite → ℝ) :
    D.coupledHeight a b ω 0 0 = 0 := by
  simp [coupledHeight, inputHeight, heightField]

/-- Along the horizontal axis `(i, 0)`, `coupledHeight a b ω i 0` depends only on the horizontal
tilt `a` and is independent of the vertical tilt `b` (`def:field`,
`eq:boundary-quantile-coupling`, `prop:variance-master`). -/
theorem coupledHeight_zero_right (a b₁ b₂ : ℝ) (ω : InputSite → ℝ) (i : ℕ) :
    D.coupledHeight a b₁ ω i 0 = D.coupledHeight a b₂ ω i 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    simpa only [coupledHeight, inputHeight, heightField, height_bottom_succ,
      boundaryQuantileEnvironment, boundaryQuantile] using
      congrArg (· + lowerQuantile (μ.tilted (fun x => a * x)) (ω (.bottom i))) ih

/-- Along the vertical axis `(0, j)`, `coupledHeight a b ω 0 j` depends only on the vertical tilt
`b` and is independent of the horizontal tilt `a` (`def:field`,
`eq:boundary-quantile-coupling`). -/
theorem coupledHeight_zero_left (a₁ a₂ b : ℝ) (ω : InputSite → ℝ) (j : ℕ) :
    D.coupledHeight a₁ b ω 0 j = D.coupledHeight a₂ b ω 0 j := by
  induction j with
  | zero => simp
  | succ j ih =>
    simpa only [coupledHeight, inputHeight, heightField, height_left_succ,
      boundaryQuantileEnvironment, boundaryQuantile] using
      congrArg (· + lowerQuantile (ν.tilted (fun y => b * y)) (ω (.left j))) ih

/-- Zero-based incoming gap `V^{(a,b)}_{i,j} = H^{(a,b)}(i+1,j) - H^{(a,b)}(i,j+1)` at cell `(i,j)`
(corresponding to `1 ≤ i+1, 1 ≤ j+1` in `Vmn_def`) on the common-uniform probability space. -/
noncomputable abbrev coupledGap (a b : ℝ) (ω : InputSite → ℝ) (i j : ℕ) : ℝ :=
  D.coupledHeight a b ω (i + 1) j - D.coupledHeight a b ω i (j + 1)

/-- Measurability of `boundaryQuantileEnvironment α β` holds without probability assumptions on
`α` and `β`. -/
private theorem measurable_boundaryQuantileEnvironment_any (α β : Measure ℝ) :
    Measurable (boundaryQuantileEnvironment α β) := by
  refine Measurable.of_eval fun s => ?_
  cases s with
  | bottom i => exact (measurable_lowerQuantile α).comp (measurable_pi_apply (InputSite.bottom i))
  | left j => exact (measurable_lowerQuantile β).comp (measurable_pi_apply (InputSite.left j))
  | bulk i j => exact measurable_pi_apply (InputSite.bulk i j)

/-- Each height coordinate of the common-uniform coupled field is measurable (`def:field`). -/
theorem measurable_coupledHeight (a b : ℝ) (m n : ℕ) :
    Measurable (fun ω => D.coupledHeight a b ω m n) :=
  (D.measurable_inputHeight m n).comp (measurable_boundaryQuantileEnvironment_any _ _)

/-- Each incoming gap of the common-uniform coupled field is measurable (`Vmn_def`). -/
theorem measurable_coupledGap (a b : ℝ) (i j : ℕ) :
    Measurable (fun ω => D.coupledGap a b ω i j) :=
  (D.measurable_coupledHeight a b (i + 1) j).sub (D.measurable_coupledHeight a b i (j + 1))

/-- Good gap-localization event `𝒢^s_{m,n}(r)` (`eq:def-G`) on the common-uniform space:
every incoming gap `V^{(s,-s)}_{i,j}` with `i < m` and `j < n` satisfies
`V^{(s,-s)}_{i,j} ≥ -(log (1 / r)) ^ 2`. -/
@[expose] noncomputable def gapGoodEvent (s : ℝ) (m n : ℕ) (r : ℝ) : Set (InputSite → ℝ) :=
  {ω | ∀ i < m, ∀ j < n, -(log (1 / r)) ^ 2 ≤ D.coupledGap s (-s) ω i j}

/-- The good localization event `𝒢^s_{m,n}(r)` is measurable for all parameters (`eq:def-G`). -/
theorem measurableSet_gapGoodEvent (s : ℝ) (m n : ℕ) (r : ℝ) :
    MeasurableSet (D.gapGoodEvent s m n r) := by
  have heq : D.gapGoodEvent s m n r =
      ⋂ i ∈ Finset.range m, ⋂ j ∈ Finset.range n,
        {ω | -(log (1 / r)) ^ 2 ≤ D.coupledGap s (-s) ω i j} := by
    ext ω
    simp [gapGoodEvent]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun i _ => Finset.measurableSet_biInter _ fun j _ => ?_
  exact measurableSet_le measurable_const (D.measurable_coupledGap s (-s) i j)

/-- The good localization event `𝒢^s_{0,n}(r)` is the whole sample space when the horizontal
side length is zero (`eq:def-G`). -/
@[simp] theorem gapGoodEvent_zero_left (s : ℝ) (n : ℕ) (r : ℝ) :
    D.gapGoodEvent s 0 n r = univ := by
  ext ω
  simp [gapGoodEvent]

/-- The good localization event `𝒢^s_{m,0}(r)` is the whole sample space when the vertical
side length is zero (`eq:def-G`). -/
@[simp] theorem gapGoodEvent_zero_right (s : ℝ) (m : ℕ) (r : ℝ) :
    D.gapGoodEvent s m 0 r = univ := by
  ext ω
  simp [gapGoodEvent]

/-- The bad event `(𝒢^s_{0,n}(r))ᶜ` is empty when the horizontal side length is zero
(`eq:def-G`). -/
@[simp] theorem compl_gapGoodEvent_zero_left (s : ℝ) (n : ℕ) (r : ℝ) :
    (D.gapGoodEvent s 0 n r)ᶜ = ∅ := by
  simp

/-- The bad event `(𝒢^s_{m,0}(r))ᶜ` is empty when the vertical side length is zero
(`eq:def-G`). -/
@[simp] theorem compl_gapGoodEvent_zero_right (s : ℝ) (m : ℕ) (r : ℝ) :
    (D.gapGoodEvent s m 0 r)ᶜ = ∅ := by
  simp

section Probability

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Under admissible opposite tilts `(s, -s)`, each incoming gap of the common-uniform stationary
field has law `gapLaw μ^{(s)} ν^{(-s)}` (`Vmn_def`, `cor:opposite-tilts`). -/
theorem coupledGap_hasLaw (s : ℝ)
    (hsμ : Integrable (fun x => exp (s * x)) μ)
    (hsν : Integrable (fun y => exp (-s * y)) ν) (i j : ℕ) :
    HasLaw (fun ω => D.coupledGap s (-s) ω i j)
      (gapLaw (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)))
      uniformInputMeasure := by
  let μs := μ.tilted (fun x => s * x)
  let νs := ν.tilted (fun y => -s * y)
  have : IsProbabilityMeasure μs := isProbabilityMeasure_tilted hsμ
  have : IsProbabilityMeasure νs := isProbabilityMeasure_tilted hsν
  have hgap := (D.oppositeTilt s hsμ hsν).incomingGap_hasLaw i j
  have henv := (measurePreserving_boundaryQuantileEnvironment μs νs).hasLaw
  exact hgap.comp henv

/-- Exponential moment identity for one incoming gap in the canonical opposite-tilted product
environment (`Vmn_def`, `prop:variance-localization`). -/
theorem incomingGap_oppositeTilt_exp_integral (s a : ℝ)
    (hsμ : Integrable (fun x => exp (s * x)) μ)
    (hsν : Integrable (fun y => exp (-s * y)) ν)
    (hsaμ : Integrable (fun x => exp ((s - a) * x)) μ)
    (hsaν : Integrable (fun y => exp ((-s + a) * y)) ν) (i j : ℕ) :
    let := isProbabilityMeasure_tilted hsμ
    let := isProbabilityMeasure_tilted hsν
    (∫ ω, exp (-a * (D.inputHeight ω (i + 1) j - D.inputHeight ω i (j + 1)))
      ∂inputMeasure (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y))) =
      exp (cgf id μ (s - a) - cgf id μ s + cgf id ν (-s + a) - cgf id ν (-s)) := by
  have := isProbabilityMeasure_tilted hsμ
  have := isProbabilityMeasure_tilted hsν
  have hgap := (D.oppositeTilt s hsμ hsν).incomingGap_hasLaw i j
  have hexp : Measurable (fun v : ℝ => exp (-a * v)) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_id)
  exact (hgap.integral_comp hexp.aestronglyMeasurable).trans
    (gapLaw_oppositeTilt_exp_integral s a hsμ hsν hsaμ hsaν)

/-- Exponential moment identity for one actual incoming gap of the common-uniform stationary field
`H^{(s,-s)}` (`Vmn_def`, `prop:variance-localization`). -/
theorem coupledGap_exp_integral (s a : ℝ)
    (hsμ : Integrable (fun x => exp (s * x)) μ)
    (hsν : Integrable (fun y => exp (-s * y)) ν)
    (hsaμ : Integrable (fun x => exp ((s - a) * x)) μ)
    (hsaν : Integrable (fun y => exp ((-s + a) * y)) ν) (i j : ℕ) :
    (∫ ω, exp (-a * D.coupledGap s (-s) ω i j) ∂uniformInputMeasure) =
      exp (cgf id μ (s - a) - cgf id μ s + cgf id ν (-s + a) - cgf id ν (-s)) := by
  have hgap := D.coupledGap_hasLaw s hsμ hsν i j
  have hexp : Measurable (fun v : ℝ => exp (-a * v)) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_id)
  exact (hgap.integral_comp hexp.aestronglyMeasurable).trans
    (gapLaw_oppositeTilt_exp_integral s a hsμ hsν hsaμ hsaν)

/-- Integrability of `exp (-a * V^{(s,-s)}_{i,j})` on the common-uniform probability space
(`Vmn_def`, `prop:variance-localization`). -/
theorem integrable_coupledGap_exp (s a : ℝ)
    (hsμ : Integrable (fun x => exp (s * x)) μ)
    (hsν : Integrable (fun y => exp (-s * y)) ν)
    (hsaμ : Integrable (fun x => exp ((s - a) * x)) μ)
    (hsaν : Integrable (fun y => exp ((-s + a) * y)) ν) (i j : ℕ) :
    Integrable (fun ω => exp (-a * D.coupledGap s (-s) ω i j)) uniformInputMeasure := by
  by_contra hn
  have heq := D.coupledGap_exp_integral s a hsμ hsν hsaμ hsaν i j
  rw [integral_undef hn] at heq
  exact (Real.exp_ne_zero _) heq.symm

/-- Compactness bound for the one-cell exponential moment `𝔼[exp(-a V^{(s,-s)}_{i,j})]`
uniformly over `|s| ≤ 2a` when `[-4a, 4a] ⊆ 𝒥` (`eq:J_def`, `prop:variance-localization`). -/
theorem exists_coupledGap_exp_bound {a : ℝ} (ha : 0 < a)
    (hJ : Icc (-4 * a) (4 * a) ⊆ stationaryTiltDomain μ ν) :
    ∃ C > 0, ∀ s : ℝ, |s| ≤ 2 * a → ∀ i j : ℕ,
      Integrable (fun ω => exp (-a * D.coupledGap s (-s) ω i j)) uniformInputMeasure ∧
        (∫ ω, exp (-a * D.coupledGap s (-s) ω i j) ∂uniformInputMeasure) ≤ C := by
  obtain ⟨hμI, hνI⟩ :=
    Icc_subset_interior_integrableExpSet_of_stationaryTiltDomain (by ring) hJ
  have hcontμ : ContinuousOn (cgf id μ) (Icc (-4 * a) (4 * a)) :=
    fun t ht => (analyticAt_cgf (hμI ht)).continuousAt.continuousWithinAt
  have hcontν : ContinuousOn (cgf id ν) (Icc (-4 * a) (4 * a)) :=
    fun t ht => (analyticAt_cgf (hνI ht)).continuousAt.continuousWithinAt
  let φ : ℝ → ℝ := fun s =>
    exp (cgf id μ (s - a) - cgf id μ s + cgf id ν (-s + a) - cgf id ν (-s))
  have hsub₁ : MapsTo (fun s : ℝ => s - a) (Icc (-2 * a) (2 * a)) (Icc (-4 * a) (4 * a)) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsub₂ : MapsTo (fun s : ℝ => s) (Icc (-2 * a) (2 * a)) (Icc (-4 * a) (4 * a)) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsub₃ : MapsTo (fun s : ℝ => -s + a) (Icc (-2 * a) (2 * a)) (Icc (-4 * a) (4 * a)) := by
    intro s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hsub₄ : MapsTo (fun s : ℝ => -s) (Icc (-2 * a) (2 * a)) (Icc (-4 * a) (4 * a)) := by
    intro s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcontφ : ContinuousOn φ (Icc (-2 * a) (2 * a)) := by
    have h₁ := hcontμ.comp (continuous_id.sub continuous_const).continuousOn hsub₁
    have h₂ := hcontμ.comp continuous_id.continuousOn hsub₂
    have h₃ := hcontν.comp (continuous_neg.add continuous_const).continuousOn hsub₃
    have h₄ := hcontν.comp continuous_neg.continuousOn hsub₄
    exact Real.continuous_exp.comp_continuousOn (((h₁.sub h₂).add h₃).sub h₄)
  have hne : (Icc (-2 * a) (2 * a)).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn hne hcontφ
  refine ⟨φ s₀, Real.exp_pos _, ?_⟩
  intro s hs i j
  have hsI : s ∈ Icc (-2 * a) (2 * a) := by
    rw [abs_le] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsμ : Integrable (fun x => exp (s * x)) μ :=
    interior_subset (s := integrableExpSet id μ) (hμI (hsub₂ hsI))
  have hsν : Integrable (fun y => exp (-s * y)) ν :=
    interior_subset (s := integrableExpSet id ν) (hνI (hsub₄ hsI))
  have hsaμ : Integrable (fun x => exp ((s - a) * x)) μ :=
    interior_subset (s := integrableExpSet id μ) (hμI (hsub₁ hsI))
  have hsaν : Integrable (fun y => exp ((-s + a) * y)) ν :=
    interior_subset (s := integrableExpSet id ν) (hνI (hsub₃ hsI))
  refine ⟨D.integrable_coupledGap_exp s a hsμ hsν hsaμ hsaν i j, ?_⟩
  rw [D.coupledGap_exp_integral s a hsμ hsν hsaμ hsaν i j]
  exact isMaxOn_iff.mp hs₀ s hsI

/-- Uniform stationary gap localization for every `r > 0` (`prop:variance-localization`,
`eq:J_def`, `eq:def-G`, `eq:variance-localization`). -/
theorem variance_localization_pos {a : ℝ} (ha : 0 < a)
    (hJ : Icc (-4 * a) (4 * a) ⊆ stationaryTiltDomain μ ν) :
    ∃ C > 0, ∀ (s : ℝ), |s| ≤ 2 * a → ∀ {r : ℝ}, 0 < r → ∀ m n : ℕ,
      uniformInputMeasure.real ((D.gapGoodEvent s m n r)ᶜ) ≤
        C * (m : ℝ) * (n : ℝ) * exp (-a * (log (1 / r)) ^ 2) := by
  obtain ⟨C, hCpos, hC⟩ := D.exists_coupledGap_exp_bound ha hJ
  refine ⟨C, hCpos, ?_⟩
  intro s hs r _ m n
  let L : ℝ := (log (1 / r)) ^ 2
  let bad : ℕ × ℕ → Set (InputSite → ℝ) := fun p => {ω | D.coupledGap s (-s) ω p.1 p.2 < -L}
  have hcompl : (D.gapGoodEvent s m n r)ᶜ =
      ⋃ p ∈ Finset.range m ×ˢ Finset.range n, bad p := by
    ext ω
    simp only [gapGoodEvent, mem_compl_iff, mem_ofPred_eq, not_forall, not_le,
      mem_iUnion, Finset.mem_product, Finset.mem_range, Prod.exists, bad, L]
    constructor
    · rintro ⟨i, hi, j, hj, hlt⟩
      exact ⟨i, j, ⟨hi, hj⟩, hlt⟩
    · rintro ⟨i, j, ⟨hi, hj⟩, hlt⟩
      exact ⟨i, hi, j, hj, hlt⟩
  have hone (p : ℕ × ℕ) :
      uniformInputMeasure.real (bad p) ≤ C * exp (-a * L) := by
    obtain ⟨hint, hbd⟩ := hC s hs p.1 p.2
    have hsub : bad p ⊆ {ω | exp (a * L) ≤ exp (-a * D.coupledGap s (-s) ω p.1 p.2)} := by
      intro ω hω
      simp only [bad, mem_ofPred_eq] at hω ⊢
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hmarkov : exp (a * L) *
        uniformInputMeasure.real {ω | exp (a * L) ≤ exp (-a * D.coupledGap s (-s) ω p.1 p.2)} ≤
        ∫ ω, exp (-a * D.coupledGap s (-s) ω p.1 p.2) ∂uniformInputMeasure :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le) hint _
    have hle : uniformInputMeasure.real (bad p) ≤
        (∫ ω, exp (-a * D.coupledGap s (-s) ω p.1 p.2) ∂uniformInputMeasure) * exp (-a * L) := by
      have hm : uniformInputMeasure.real (bad p) ≤
          uniformInputMeasure.real
            {ω | exp (a * L) ≤ exp (-a * D.coupledGap s (-s) ω p.1 p.2)} :=
        measureReal_mono hsub (measure_ne_top _ _)
      have h1 : exp (a * L) * uniformInputMeasure.real (bad p) ≤
          ∫ ω, exp (-a * D.coupledGap s (-s) ω p.1 p.2) ∂uniformInputMeasure :=
        (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans hmarkov
      calc
        uniformInputMeasure.real (bad p) =
            (exp (a * L) * uniformInputMeasure.real (bad p)) * exp (-a * L) := by
          rw [mul_comm (exp (a * L)), mul_assoc, ← Real.exp_add]
          simp
        _ ≤ (∫ ω, exp (-a * D.coupledGap s (-s) ω p.1 p.2) ∂uniformInputMeasure) *
            exp (-a * L) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    exact hle.trans (mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le)
  rw [hcompl]
  calc
    uniformInputMeasure.real (⋃ p ∈ Finset.range m ×ˢ Finset.range n, bad p)
      ≤ ∑ p ∈ Finset.range m ×ˢ Finset.range n, uniformInputMeasure.real (bad p) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ Finset.range m ×ˢ Finset.range n, C * exp (-a * L) :=
        Finset.sum_le_sum fun p _ => hone p
    _ = C * (m : ℝ) * (n : ℝ) * exp (-a * L) := by
        simp only [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul,
          Nat.cast_mul]
        ring

/-- Manuscript specialization of Proposition `prop:variance-localization`
(`eq:variance-localization`) on the range `0 < r ≤ r₀`. -/
theorem variance_localization {a : ℝ} (ha : 0 < a) (r₀ : ℝ)
    (hJ : Icc (-4 * a) (4 * a) ⊆ stationaryTiltDomain μ ν) :
    ∃ C > 0, ∀ (s : ℝ), |s| ≤ 2 * a → ∀ {r : ℝ}, 0 < r → r ≤ r₀ → ∀ m n : ℕ,
      uniformInputMeasure.real ((D.gapGoodEvent s m n r)ᶜ) ≤
        C * (m : ℝ) * (n : ℝ) * exp (-a * (log (1 / r)) ^ 2) := by
  obtain ⟨C, hCpos, hC⟩ := D.variance_localization_pos ha hJ
  exact ⟨C, hCpos, fun s hs {_} hr _ m n => hC s hs hr m n⟩

/-- Specialization of `prop:variance-localization` to the bad-event term in
`prop:variance-master`, with `k = m - h` and `r = ε / 2` (`eq:variance-localization`,
`prop:variance-master`). -/
theorem variance_master_badEvent_bound {a C₀ : ℝ} (ha : 0 < a) (hC₀ : 0 < C₀) (r₀ : ℝ)
    (hJ : Icc (-4 * a) (4 * a) ⊆ stationaryTiltDomain μ ν) :
    ∃ C' > 0, ∀ {N s ε : ℝ} {m n h : ℕ},
      h < m → |s| ≤ a → 0 < ε → ε ≤ min (a / 2) (2 * r₀) →
      max (m : ℝ) (n : ℝ) ≤ C₀ * N →
      uniformInputMeasure.real ((D.gapGoodEvent s (m - h) n (ε / 2))ᶜ) ≤
        C' * N ^ 2 * exp (-a * (log (2 / ε)) ^ 2) := by
  obtain ⟨C, hCpos, hC⟩ := D.variance_localization ha r₀ hJ
  refine ⟨C * C₀ ^ 2, by positivity, ?_⟩
  intro N s ε m n h _ hs hεpos hεle hmax
  have hs2 : |s| ≤ 2 * a := by linarith
  have hrpos : 0 < ε / 2 := by positivity
  have hrle : ε / 2 ≤ r₀ := by
    have h2 : ε ≤ 2 * r₀ := hεle.trans (min_le_right _ _)
    linarith
  have hmN : (m : ℝ) ≤ C₀ * N := (le_max_left (m : ℝ) (n : ℝ)).trans hmax
  have hnN : (n : ℝ) ≤ C₀ * N := (le_max_right (m : ℝ) (n : ℝ)).trans hmax
  have hkN : ((m - h : ℕ) : ℝ) ≤ C₀ * N :=
    (Nat.cast_le.mpr (Nat.sub_le m h)).trans hmN
  have hrect : ((m - h : ℕ) : ℝ) * (n : ℝ) ≤ C₀ ^ 2 * N ^ 2 := by
    calc
      ((m - h : ℕ) : ℝ) * (n : ℝ) ≤ (C₀ * N) * (C₀ * N) :=
        mul_le_mul hkN hnN (Nat.cast_nonneg n) ((Nat.cast_nonneg _).trans hkN)
      _ = C₀ ^ 2 * N ^ 2 := by ring
  have hdiv : 1 / (ε / 2) = 2 / ε := by ring
  calc
    uniformInputMeasure.real ((D.gapGoodEvent s (m - h) n (ε / 2))ᶜ)
      ≤ C * ((m - h : ℕ) : ℝ) * (n : ℝ) * exp (-a * (log (1 / (ε / 2))) ^ 2) :=
        hC s hs2 hrpos hrle (m - h) n
    _ = C * (((m - h : ℕ) : ℝ) * (n : ℝ)) * exp (-a * (log (2 / ε)) ^ 2) := by
        rw [hdiv]
        ring
    _ ≤ C * (C₀ ^ 2 * N ^ 2) * exp (-a * (log (2 / ε)) ^ 2) := by
        gcongr
    _ = C * C₀ ^ 2 * N ^ 2 * exp (-a * (log (2 / ε)) ^ 2) := by
        ring

/-- Under assumption (M), `edgeOrdered_of_tilts` and `EdgeOrdered.gap_le` transfer the lower gap
cutoff on `𝒢^s_{k,n}(r)` almost surely to any pair of coupled fields whose tilts dominate `(s, -s)`
in the monotone order (`cor:tilt-monotonicity`, `eq:def-G`). -/
theorem ae_coupledGap_cutoff_of_tilts (hD : D.MonotoneOnGaps)
    {s a₁ b₁ a₂ b₂ : ℝ} (hsa₁ : s ≤ a₁) (ha₁a₂ : a₁ ≤ a₂) (hb₁s : b₁ ≤ -s) (hb₂b₁ : b₂ ≤ b₁)
    (hsμ : Integrable (fun x => exp (s * x)) μ)
    (hsν : Integrable (fun y => exp (-s * y)) ν)
    (ha₁ : Integrable (fun x => exp (a₁ * x)) μ)
    (hb₁ : Integrable (fun y => exp (b₁ * y)) ν)
    (ha₂ : Integrable (fun x => exp (a₂ * x)) μ)
    (hb₂ : Integrable (fun y => exp (b₂ * y)) ν)
    (k n : ℕ) (r : ℝ) :
    ∀ᵐ ω ∂uniformInputMeasure,
      (∀ i j, D.coupledGap s (-s) ω i j ≤ D.coupledGap a₁ b₁ ω i j ∧
        D.coupledGap a₁ b₁ ω i j ≤ D.coupledGap a₂ b₂ ω i j) ∧
      (ω ∈ D.gapGoodEvent s k n r →
        ∀ i < k, ∀ j < n,
          -(log (1 / r)) ^ 2 ≤ D.coupledGap a₁ b₁ ω i j ∧
          D.coupledGap a₁ b₁ ω i j ≤ D.coupledGap a₂ b₂ ω i j) := by
  have h₁ := D.edgeOrdered_of_tilts hD hsa₁ hb₁s hsμ hsν ha₁ hb₁
  have h₂ := D.edgeOrdered_of_tilts hD ha₁a₂ hb₂b₁ ha₁ hb₁ ha₂ hb₂
  filter_upwards [h₁, h₂] with ω hω₁ hω₂
  have hgap : ∀ i j, D.coupledGap s (-s) ω i j ≤ D.coupledGap a₁ b₁ ω i j ∧
      D.coupledGap a₁ b₁ ω i j ≤ D.coupledGap a₂ b₂ ω i j :=
    fun i j => ⟨hω₁.gap_le i j, hω₂.gap_le i j⟩
  refine ⟨hgap, ?_⟩
  intro hgood i hi j hj
  exact ⟨(hgood i hi j hj).trans (hgap i j).1, (hgap i j).2⟩

/-- Almost-sure transfer of the lower gap cutoff on `𝒢^s_{m-h,n}(ε/2)` under assumption (M) to
the coupled fields with tilts `(s + ε, -s)` and `(s + ε, -s - 2ε)` used in
`prop:variance-master` (`cor:tilt-monotonicity`, `eq:def-G`, `prop:variance-master`). -/
theorem ae_variance_master_gap_cutoff (hD : D.MonotoneOnGaps)
    {a : ℝ} (r₀ : ℝ) {s ε : ℝ}
    (hJ : Icc (-4 * a) (4 * a) ⊆ stationaryTiltDomain μ ν)
    (hs : |s| ≤ a) (hεpos : 0 < ε) (hεle : ε ≤ min (a / 2) (2 * r₀)) :
    ∀ᵐ ω ∂uniformInputMeasure, ∀ {m h : ℕ} (n : ℕ), h < m →
      ω ∈ D.gapGoodEvent s (m - h) n (ε / 2) →
        ∀ i < m - h, ∀ j < n,
          -(log (2 / ε)) ^ 2 ≤ D.coupledGap (s + ε) (-s) ω i j ∧
          D.coupledGap (s + ε) (-s) ω i j ≤ D.coupledGap (s + ε) (-s - 2 * ε) ω i j ∧
          -(log (2 / ε)) ^ 2 ≤ D.coupledGap (s + ε) (-s - 2 * ε) ω i j := by
  obtain ⟨hμI, hνI⟩ :=
    Icc_subset_interior_integrableExpSet_of_stationaryTiltDomain (by ring) hJ
  have hεa : ε ≤ a / 2 := hεle.trans (min_le_left _ _)
  have hsI : s ∈ Icc (-a) a := abs_le.mp hs
  have hsμ : Integrable (fun x => exp (s * x)) μ :=
    interior_subset (s := integrableExpSet id μ)
      (hμI ⟨by linarith [hsI.1], by linarith [hsI.2]⟩)
  have hsν : Integrable (fun y => exp (-s * y)) ν :=
    interior_subset (s := integrableExpSet id ν)
      (hνI ⟨by linarith [hsI.2], by linarith [hsI.1]⟩)
  have ha₁ : Integrable (fun x => exp ((s + ε) * x)) μ :=
    interior_subset (s := integrableExpSet id μ)
      (hμI ⟨by linarith [hsI.1], by linarith [hsI.2]⟩)
  have hb₂ : Integrable (fun y => exp ((-s - 2 * ε) * y)) ν :=
    interior_subset (s := integrableExpSet id ν)
      (hνI ⟨by linarith [hsI.2], by linarith [hsI.1]⟩)
  have h₁ := D.edgeOrdered_of_tilts hD (by linarith : s ≤ s + ε) (le_rfl : -s ≤ -s)
    hsμ hsν ha₁ hsν
  have h₂ := D.edgeOrdered_of_tilts hD (le_rfl : s + ε ≤ s + ε) (by linarith : -s - 2 * ε ≤ -s)
    ha₁ hsν ha₁ hb₂
  have hdiv : 1 / (ε / 2) = 2 / ε := by ring
  filter_upwards [h₁, h₂] with ω hω₁ hω₂ m h n _hh hgood i hi j hj
  have h0 := hgood i hi j hj
  rw [hdiv] at h0
  have hle₁ := hω₁.gap_le i j
  have hle₂ := hω₂.gap_le i j
  exact ⟨h0.trans hle₁, hle₂, (h0.trans hle₁).trans hle₂⟩

/-- Deterministic edge and gap comparison of two common-uniform coupled fields at any sample `ω`
with all input coordinates in `(0, 1)` (`cor:tilt-monotonicity`,
`eq:boundary-quantile-coupling`). -/
theorem edgeOrdered_coupledHeight_of_inputLevels (hD : D.MonotoneOnGaps)
    {ω : InputSite → ℝ} (hω : ∀ p, ω p ∈ Ioo (0 : ℝ) 1)
    {a b a' b' : ℝ} (haa' : a ≤ a') (hb'b : b' ≤ b)
    (ha : Integrable (fun x => exp (a * x)) μ)
    (hb : Integrable (fun y => exp (b * y)) ν)
    (ha' : Integrable (fun x => exp (a' * x)) μ)
    (hb' : Integrable (fun y => exp (b' * y)) ν) :
    EdgeOrdered (D.coupledHeight a b ω) (D.coupledHeight a' b' ω) := by
  have supp (η : Measure ℝ) [IsProbabilityMeasure η] (t : ℝ)
      (ht : Integrable (fun x => exp (t * x)) η) (p : InputSite) :
      lowerQuantile (η.tilted (fun x => t * x)) (ω p) ∈ η.support := by
    have := isProbabilityMeasure_tilted ht
    exact (tilted_absolutelyContinuous _ _).support_mono (lowerQuantile_mem_support _ (hω p))
  exact edgeOrdered_of_boundaries hD
    (fun i => lowerQuantile (μ.tilted (fun x => a * x)) (ω (.bottom i)))
    (fun j => lowerQuantile (ν.tilted (fun y => b * y)) (ω (.left j)))
    (fun i => lowerQuantile (μ.tilted (fun x => a' * x)) (ω (.bottom i)))
    (fun j => lowerQuantile (ν.tilted (fun y => b' * y)) (ω (.left j)))
    (fun i j => ω (.bulk i j))
    (fun i j => hω (.bulk i j))
    (fun i => supp μ a ha (.bottom i))
    (fun j => supp ν b hb (.left j))
    (fun i => supp μ a' ha' (.bottom i))
    (fun j => supp ν b' hb' (.left j))
    (fun i => lowerQuantile_tilted_mono μ haa' ha ha' (hω (.bottom i)))
    (fun j => lowerQuantile_tilted_mono ν hb'b hb' hb (hω (.left j)))

/-- Simultaneous almost-sure edge and gap ordering of the common-uniform coupled height fields
across all admissible boundary tilts on the single full-measure event `ae_inputLevels`
(`cor:tilt-monotonicity`, `eq:boundary-quantile-coupling`). -/
theorem ae_all_edgeOrdered_coupledHeight (hD : D.MonotoneOnGaps) :
    ∀ᵐ ω ∂uniformInputMeasure,
      ∀ {a b a' b' : ℝ}, a ≤ a' → b' ≤ b →
        Integrable (fun x => exp (a * x)) μ →
        Integrable (fun y => exp (b * y)) ν →
        Integrable (fun x => exp (a' * x)) μ →
        Integrable (fun y => exp (b' * y)) ν →
        EdgeOrdered (D.coupledHeight a b ω) (D.coupledHeight a' b' ω) := by
  filter_upwards [ae_inputLevels] with ω hω _ _ _ _ haa' hb'b ha hb ha' hb'
  exact D.edgeOrdered_coupledHeight_of_inputLevels hD hω haa' hb'b ha hb ha' hb'

/-- Simultaneous almost-sure transfer of the lower gap cutoff on `𝒢^s_{k,n}(r)` under
assumption (M), holding on a single `uniformInputMeasure`-full event simultaneously over all
admissible real tilts `s, a₁, b₁, a₂, b₂`, rectangle dimensions `k, n`, and cutoffs `r`
(`cor:tilt-monotonicity`, `eq:def-G`). -/
theorem ae_all_coupledGap_cutoff_of_tilts (hD : D.MonotoneOnGaps) :
    ∀ᵐ ω ∂uniformInputMeasure,
      ∀ {s a₁ b₁ a₂ b₂ : ℝ}, s ≤ a₁ → a₁ ≤ a₂ → b₁ ≤ -s → b₂ ≤ b₁ →
        Integrable (fun x => exp (s * x)) μ →
        Integrable (fun y => exp (-s * y)) ν →
        Integrable (fun x => exp (a₁ * x)) μ →
        Integrable (fun y => exp (b₁ * y)) ν →
        Integrable (fun x => exp (a₂ * x)) μ →
        Integrable (fun y => exp (b₂ * y)) ν →
        (∀ i j, D.coupledGap s (-s) ω i j ≤ D.coupledGap a₁ b₁ ω i j ∧
          D.coupledGap a₁ b₁ ω i j ≤ D.coupledGap a₂ b₂ ω i j) ∧
        ∀ (k n : ℕ) (r : ℝ), ω ∈ D.gapGoodEvent s k n r →
          ∀ i < k, ∀ j < n,
            -(log (1 / r)) ^ 2 ≤ D.coupledGap a₁ b₁ ω i j ∧
            D.coupledGap a₁ b₁ ω i j ≤ D.coupledGap a₂ b₂ ω i j := by
  filter_upwards [D.ae_all_edgeOrdered_coupledHeight hD] with ω hω
  intro s a₁ b₁ a₂ b₂ hsa₁ ha₁a₂ hb₁s hb₂b₁ hsμ hsν ha₁ hb₁ ha₂ hb₂
  have h₁ := hω hsa₁ hb₁s hsμ hsν ha₁ hb₁
  have h₂ := hω ha₁a₂ hb₂b₁ ha₁ hb₁ ha₂ hb₂
  have hgap : ∀ i j, D.coupledGap s (-s) ω i j ≤ D.coupledGap a₁ b₁ ω i j ∧
      D.coupledGap a₁ b₁ ω i j ≤ D.coupledGap a₂ b₂ ω i j :=
    fun i j => ⟨h₁.gap_le i j, h₂.gap_le i j⟩
  refine ⟨hgap, fun _ _ _ hgood i hi j hj => ?_⟩
  exact ⟨(hgood i hi j hj).trans (hgap i j).1, (hgap i j).2⟩

/-- Simultaneous almost-sure transfer of the lower gap cutoff on `𝒢^s_{m-h,n}(ε/2)` under
assumption (M) to the coupled fields with tilts `(s + ε, -s)` and `(s + ε, -s - 2ε)` in
`prop:variance-master`, holding on a single `uniformInputMeasure`-full event simultaneously over
all `|s| ≤ a`, `0 < ε ≤ min (a / 2) (2 * r₀)`, and `m, h, n : ℕ` with `h < m`
(`cor:tilt-monotonicity`, `eq:def-G`, `prop:variance-master`). -/
theorem ae_all_variance_master_gap_cutoff (hD : D.MonotoneOnGaps)
    {a : ℝ} (r₀ : ℝ)
    (hJ : Icc (-4 * a) (4 * a) ⊆ stationaryTiltDomain μ ν) :
    ∀ᵐ ω ∂uniformInputMeasure,
      ∀ {s ε : ℝ} {m h : ℕ} (n : ℕ),
        h < m → |s| ≤ a → 0 < ε → ε ≤ min (a / 2) (2 * r₀) →
        ω ∈ D.gapGoodEvent s (m - h) n (ε / 2) →
          ∀ i < m - h, ∀ j < n,
            -(log (2 / ε)) ^ 2 ≤ D.coupledGap (s + ε) (-s) ω i j ∧
            D.coupledGap (s + ε) (-s) ω i j ≤ D.coupledGap (s + ε) (-s - 2 * ε) ω i j ∧
            -(log (2 / ε)) ^ 2 ≤ D.coupledGap (s + ε) (-s - 2 * ε) ω i j := by
  obtain ⟨hμI, hνI⟩ :=
    Icc_subset_interior_integrableExpSet_of_stationaryTiltDomain (by ring) hJ
  filter_upwards [D.ae_all_coupledGap_cutoff_of_tilts hD] with ω hω
  intro s ε m h n _hh hs hεpos hεle hgood i hi j hj
  have hεa : ε ≤ a / 2 := hεle.trans (min_le_left _ _)
  have hsI : s ∈ Icc (-a) a := abs_le.mp hs
  have hsμ : Integrable (fun x => exp (s * x)) μ :=
    interior_subset (s := integrableExpSet id μ)
      (hμI ⟨by linarith [hsI.1], by linarith [hsI.2]⟩)
  have hsν : Integrable (fun y => exp (-s * y)) ν :=
    interior_subset (s := integrableExpSet id ν)
      (hνI ⟨by linarith [hsI.2], by linarith [hsI.1]⟩)
  have ha₁ : Integrable (fun x => exp ((s + ε) * x)) μ :=
    interior_subset (s := integrableExpSet id μ)
      (hμI ⟨by linarith [hsI.1], by linarith [hsI.2]⟩)
  have hb₂ : Integrable (fun y => exp ((-s - 2 * ε) * y)) ν :=
    interior_subset (s := integrableExpSet id ν)
      (hνI ⟨by linarith [hsI.2], by linarith [hsI.1]⟩)
  have hcut := (hω (by linarith : s ≤ s + ε) (le_rfl : s + ε ≤ s + ε)
    (le_rfl : -s ≤ -s) (by linarith : -s - 2 * ε ≤ -s)
    hsμ hsν ha₁ hsν ha₁ hb₂).2 (m - h) n (ε / 2) hgood i hi j hj
  have hdiv : 1 / (ε / 2) = 2 / ε := by ring
  rw [hdiv] at hcut
  exact ⟨hcut.1, hcut.2, hcut.1.trans hcut.2⟩

end Probability

end ConditionalUpdate

end LatticeGrowth
