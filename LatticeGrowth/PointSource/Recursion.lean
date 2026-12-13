module

public import LatticeGrowth.Analysis.WeightedWalk
public import LatticeGrowth.PointSource.Cut
public import LatticeGrowth.PointSource.Shape
public import LatticeGrowth.PointSource.StationaryInput
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Point-source deficit recursion and fourth angular moment (`bf:lem:recursion`)

This module formalizes Lemma `bf:lem:recursion` (`bf:eq:chain-size`, `bf:eq:recursion`,
`bf:eq:angle-moment`):
Given a compact subset `J₁ ⊂ 𝒥` and a compact normalized direction interval `K = [k_lo, k_hi]`
contained in `υ(int J₁)` (where `υ(s) = χ(s) / (1 + χ(s))`), for every `z ∈ ℕ × ℕ` with
`α(z) ∈ K` and `L = z.1 + z.2 > L_*`:
1. Defines the midpoint cut `z⁻ = (z.1 / 2, z.2 / 2)`, `d = z - z⁻`, `s = s(d) ∈ J₁`, the finite
   exit-target set `exitTargets z`, the annealed transition probabilities `cutKernel z w`, and the
   negative-part `L²` deficit `pointSourceDeficit D z = ‖(𝔣(z) - H□_{o+z})_+‖₂`.
2. Proves the support and contraction bounds `w.1 > 0`, `w.2 > 0`, and `L / 3 ≤ |w|_1 ≤ q₀ L` for
   a fixed `q₀ ∈ (0, 1)` (`bf:eq:chain-size`).
3. Combines `bf:lem:cut`, `bf:lem:stationary-input`, `bf:lem:walk`, and `bf:lem:shape` to prove
   the `L²` deficit recursion `F(z) ≤ (∑_w P(z, w) F(w)^2)^{1/2} + C L^{1/3}` (`bf:eq:recursion`)
   and the fourth angular moment `∑_w P(z, w) |α(w) - α(z)|^4 ≤ C L^{-4/3}` (`bf:eq:angle-moment`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (D : ConditionalUpdate μ ν)

local instance : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ioo]⟩

/-! ### 1. Midpoint cut geometry, deficit `F(z)`, and annealed exit kernel `P(z, w)` -/

/-- Lower-half displacement `z⁻ = (⌊z₁/2⌋, ⌊z₂/2⌋)` (`cds_quantities`). -/
@[expose] def halfFloor (z : ℕ × ℕ) : ℕ × ℕ := (z.1 / 2, z.2 / 2)

/-- Upper-half displacement `d = z - z⁻` (`cds_quantities`). -/
@[expose] def halfCeil (z : ℕ × ℕ) : ℕ × ℕ := (z.1 - z.1 / 2, z.2 - z.2 / 2)

/-- Finite set of all attainable vertices `z⁻ + (τ_X, τ_Y)` for paths in `UpRightPath d.1 d.2`. -/
@[expose] def exitTargets (z : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range ((halfCeil z).1 + 1)).image (fun k => ((halfFloor z).1 + k, (halfFloor z).2))) ∪
    ((Finset.range ((halfCeil z).2 + 1)).image (fun l => ((halfFloor z).1, (halfFloor z).2 + l)))

/-- Negative-part `L²` deficit `F(z) = (𝔼[(𝔣(z) - H□_{o+z})_+^2])^{1/2}` (`eq:alpha_v_F_def`). -/
@[expose] noncomputable def pointSourceDeficit (z : ℕ × ℕ) : ℝ :=
  Real.sqrt (∫ ω, (max (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) -
    D.pointSourceHeight ω z.1 z.2) 0) ^ 2 ∂uniformInputMeasure)

/-- Characteristic tilt `s(d)` associated to the upper half `d = halfCeil z` (`cds_quantities`). -/
@[expose] noncomputable def cutTilt (z : ℕ × ℕ) : ℝ :=
  characteristicTilt μ ν (((halfCeil z).1 : ℝ), ((halfCeil z).2 : ℝ))

/-- Annealed exit transition probability `P(z, w) = 𝔼[Q̂^{(s,-s)}_d(z⁻ + (τ_X, τ_Y) = w)]`
(`bf:lem:recursion`). -/
@[expose] noncomputable def cutKernel (hD : D.MonotoneOnGaps) (z w : ℕ × ℕ) : ℝ :=
  ∫ ω, (D.cutPathMeasure hD (cutTilt (μ := μ) (ν := ν) z) (halfFloor z) ω
      (halfCeil z).1 (halfCeil z).2).real
    {π | ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2) = w} ∂uniformInputMeasure

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem pointSourceDeficit_nonneg (z : ℕ × ℕ) : 0 ≤ D.pointSourceDeficit z :=
  Real.sqrt_nonneg _

theorem cutKernel_nonneg (hD : D.MonotoneOnGaps) (z w : ℕ × ℕ) : 0 ≤ D.cutKernel hD z w :=
  integral_nonneg fun _ => measureReal_nonneg

private theorem probMeasureReal_le_one {α : Type*} [MeasurableSpace α]
    (Q : Measure α) [IsProbabilityMeasure Q] (s : Set α) : Q.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private theorem exit_add_mem_exitTargets (z : ℕ × ℕ) (π : UpRightPath (halfCeil z).1 (halfCeil z).2) :
    ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2) ∈ exitTargets z := by
  unfold exitTargets
  rw [Finset.mem_union]
  rcases π.exit_on_axes with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [Finset.mem_image]
    exact ⟨π.exit.1, Finset.mem_range.mpr (by omega), by simp [h2]⟩
  · right
    rw [Finset.mem_image]
    exact ⟨π.exit.2, Finset.mem_range.mpr (by omega), by simp [h1]⟩

private theorem measurable_cutPathMeasure_real (hD : D.MonotoneOnGaps) (s : ℝ) (z₀ : ℕ × ℕ)
    (d₁ d₂ : ℕ) (E : Set (UpRightPath d₁ d₂)) :
    Measurable (fun ω => (D.cutPathMeasure hD s z₀ ω d₁ d₂).real E) :=
  (ENNReal.measurable_toReal.comp (Measure.measurable_coe MeasurableSet.of_discrete)).comp
    ((D.measurable_diniPathMeasure hD s (-s) d₁ d₂).comp (measurable_cutUniformEnv z₀))

private theorem integrable_cutPathMeasure_real (hD : D.MonotoneOnGaps) (s : ℝ) (z₀ : ℕ × ℕ)
    (d₁ d₂ : ℕ) (E : Set (UpRightPath d₁ d₂)) :
    Integrable (fun ω => (D.cutPathMeasure hD s z₀ ω d₁ d₂).real E) uniformInputMeasure := by
  refine (integrable_const (1 : ℝ)).mono'
    (D.measurable_cutPathMeasure_real hD s z₀ d₁ d₂ E).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact probMeasureReal_le_one _ _

private theorem sum_cutPathMeasure_exitTargets_eq_one (hD : D.MonotoneOnGaps) (s : ℝ) (z : ℕ × ℕ)
    (ω : InputSite → ℝ) :
    (∑ w ∈ exitTargets z,
      (D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2).real
        {π | ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2) = w}) = 1 := by
  have hdisj : PairwiseDisjoint (exitTargets z : Set (ℕ × ℕ))
      (fun w => {π : UpRightPath (halfCeil z).1 (halfCeil z).2 |
        ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2) = w}) := by
    intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro π h1 h2
    exact hne (h1.symm.trans h2)
  have hunion :
      (⋃ w ∈ exitTargets z,
        {π : UpRightPath (halfCeil z).1 (halfCeil z).2 |
          ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2) = w}) = Set.univ := by
    ext π
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2), exit_add_mem_exitTargets z π, rfl⟩
  rw [← measureReal_biUnion_finset hdisj (fun _ _ => MeasurableSet.of_discrete), hunion, probReal_univ]

/-- Sum of `cutKernel z w` over `w ∈ exitTargets z` equals `1`. -/
theorem sum_cutKernel_exitTargets (hD : D.MonotoneOnGaps) (z : ℕ × ℕ) :
    (∑ w ∈ exitTargets z, D.cutKernel hD z w) = 1 := by
  unfold cutKernel
  rw [← integral_finsetSum _ fun w _ =>
    D.integrable_cutPathMeasure_real hD (cutTilt (μ := μ) (ν := ν) z) (halfFloor z)
      (halfCeil z).1 (halfCeil z).2 _]
  have hpt (ω : InputSite → ℝ) :
      (∑ w ∈ exitTargets z,
        (D.cutPathMeasure hD (cutTilt (μ := μ) (ν := ν) z) (halfFloor z) ω
          (halfCeil z).1 (halfCeil z).2).real
          {π | ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2) = w}) = 1 :=
    D.sum_cutPathMeasure_exitTargets_eq_one hD _ z ω
  rw [integral_congr_ae (ae_of_all _ hpt), integral_const, probReal_univ, one_smul]

/-- Expanding a quenched expectation of a function of `W = z⁻ + (τ_X, τ_Y)` over `exitTargets z`. -/
private theorem quenched_integral_eq_sum_exitTargets (hD : D.MonotoneOnGaps) (s : ℝ) (z : ℕ × ℕ)
    (ω : InputSite → ℝ) (g : ℕ × ℕ → ℝ) :
    (∫ π, g ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2)
      ∂D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2) =
    ∑ w ∈ exitTargets z,
      (D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2).real
        {π | ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2) = w} * g w := by
  let W (π : UpRightPath (halfCeil z).1 (halfCeil z).2) : ℕ × ℕ :=
    ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2)
  have hpt (π : UpRightPath (halfCeil z).1 (halfCeil z).2) :
      g (W π) = ∑ w ∈ exitTargets z,
        (({q : UpRightPath (halfCeil z).1 (halfCeil z).2 | W q = w}).indicator
          (fun _ : UpRightPath (halfCeil z).1 (halfCeil z).2 => (1 : ℝ)) π) * g w := by
    rw [Finset.sum_eq_single (W π)]
    · simp
    · intro w _ hne
      have hnot : π ∉ {q : UpRightPath (halfCeil z).1 (halfCeil z).2 | W q = w} := by
        simp [hne.symm]
      simp [Set.indicator_of_notMem hnot]
    · intro hnot; exact absurd (exit_add_mem_exitTargets z π) hnot
  simp_rw [show ∀ π, g ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2) = g (W π) from fun _ => rfl, hpt]
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_mul_const]
  have hind : (∫ π, ({q : UpRightPath (halfCeil z).1 (halfCeil z).2 | W q = w}).indicator
      (fun _ : UpRightPath (halfCeil z).1 (halfCeil z).2 => (1 : ℝ)) π
      ∂D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2) =
      (D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2).real
        {q : UpRightPath (halfCeil z).1 (halfCeil z).2 | W q = w} :=
    integral_indicator_one MeasurableSet.of_discrete
  rw [hind]

/-- Square integrability of the opposite-tilted common-uniform stationary height. -/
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

/-! ### 2. Elementary `L²` Minkowski, discrete Minkowski, and uniform centered 4th-moment helpers -/

/-- Elementary `L²` Minkowski inequality on a probability space. -/
private theorem sqrt_integral_add_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂P) ≤
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) + Real.sqrt (∫ ω, (g ω) ^ 2 ∂P) := by
  have hfg_int : Integrable (fun ω => f ω * g ω) P := hf.integrable_mul hg
  have hf2_nn : 0 ≤ ∫ ω, (f ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hg2_nn : 0 ≤ ∫ ω, (g ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hcs : (∫ ω, f ω * g ω ∂P) ≤
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂P) := by
    rcases hf2_nn.eq_or_lt with hfz | hfpos
    · have hfae : (fun ω => (f ω) ^ 2) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (f ω)) hf.integrable_sq).mp hfz.symm
      have hprod0 : (fun ω => f ω * g ω) =ᵐ[P] 0 :=
        hfae.mono fun ω hω => by simp [sq_eq_zero_iff.mp hω]
      rw [integral_congr_ae hprod0]
      simp only [Pi.zero_apply, integral_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · rcases hg2_nn.eq_or_lt with hgz | hgpos
      · have hgae : (fun ω => (g ω) ^ 2) =ᵐ[P] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (g ω)) hg.integrable_sq).mp hgz.symm
        have hprod0 : (fun ω => f ω * g ω) =ᵐ[P] 0 :=
          hgae.mono fun ω hω => by simp [sq_eq_zero_iff.mp hω]
        rw [integral_congr_ae hprod0]
        simp only [Pi.zero_apply, integral_zero]
        exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · let a := Real.sqrt (∫ ω, (f ω) ^ 2 ∂P)
        let b := Real.sqrt (∫ ω, (g ω) ^ 2 ∂P)
        have ha : 0 < a := Real.sqrt_pos.mpr hfpos
        have hb : 0 < b := Real.sqrt_pos.mpr hgpos
        have hpt (ω : Ω) : f ω * g ω / (a * b) ≤
            (1 / 2 : ℝ) * ((f ω) ^ 2 / (∫ z, (f z) ^ 2 ∂P) + (g ω) ^ 2 / (∫ z, (g z) ^ 2 ∂P)) := by
          have ha2 : a ^ 2 = ∫ z, (f z) ^ 2 ∂P := Real.sq_sqrt hfpos.le
          have hb2 : b ^ 2 = ∫ z, (g z) ^ 2 ∂P := Real.sq_sqrt hgpos.le
          rw [← ha2, ← hb2]
          have : (f ω / a - g ω / b) ^ 2 =
              (f ω) ^ 2 / a ^ 2 + (g ω) ^ 2 / b ^ 2 - 2 * (f ω * g ω / (a * b)) := by
            field_simp [ha.ne', hb.ne']; ring
          linarith [sq_nonneg (f ω / a - g ω / b)]
        have hle := integral_mono (hfg_int.div_const (a * b))
          (((hf.integrable_sq.div_const _).add (hg.integrable_sq.div_const _)).const_mul (1 / 2 : ℝ))
          hpt
        rw [integral_div, integral_const_mul] at hle
        have h2 : (∫ ω, ((f ω) ^ 2 / (∫ z, (f z) ^ 2 ∂P) + (g ω) ^ 2 / (∫ z, (g z) ^ 2 ∂P)) ∂P) = 2 := by
          rw [integral_add (hf.integrable_sq.div_const _) (hg.integrable_sq.div_const _),
            integral_div, integral_div, div_self hfpos.ne', div_self hgpos.ne']
          norm_num
        change (∫ ω, f ω * g ω ∂P) / (a * b) ≤ (1 / 2 : ℝ) *
          (∫ ω, ((f ω) ^ 2 / (∫ z, (f z) ^ 2 ∂P) + (g ω) ^ 2 / (∫ z, (g z) ^ 2 ∂P)) ∂P) at hle
        rw [h2] at hle
        exact (div_le_one (mul_pos ha hb)).mp (by linarith)
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have h12_int : Integrable (fun ω => (f ω) ^ 2 + 2 * (f ω * g ω)) P :=
    hf.integrable_sq.add (hfg_int.const_mul 2)
  have hexpand : (∫ ω, (f ω + g ω) ^ 2 ∂P) =
      (∫ ω, (f ω) ^ 2 ∂P) + 2 * (∫ ω, f ω * g ω ∂P) + (∫ ω, (g ω) ^ 2 ∂P) := by
    have hfun : (fun ω => (f ω + g ω) ^ 2) = fun ω => ((f ω) ^ 2 + 2 * (f ω * g ω)) + (g ω) ^ 2 := by
      funext ω; ring
    rw [hfun, integral_add h12_int hg.integrable_sq,
      integral_add hf.integrable_sq (hfg_int.const_mul 2), integral_const_mul]
  have hsq : (Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) + Real.sqrt (∫ ω, (g ω) ^ 2 ∂P)) ^ 2 =
      (∫ ω, (f ω) ^ 2 ∂P) + 2 * (Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂P)) +
        (∫ ω, (g ω) ^ 2 ∂P) := by
    rw [add_sq, Real.sq_sqrt hf2_nn, Real.sq_sqrt hg2_nn]; ring
  linarith

/-- Finite weighted discrete Minkowski inequality:
`√(∑ p (a + b)^2) ≤ √(∑ p a^2) + √(∑ p b^2)` for `p ≥ 0`. -/
private theorem sqrt_finset_sum_weighted_add_sq_le {ι : Type*} (s : Finset ι) (p a b : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    Real.sqrt (∑ i ∈ s, p i * (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, p i * (a i) ^ 2) + Real.sqrt (∑ i ∈ s, p i * (b i) ^ 2) := by
  have ha2_nn : 0 ≤ ∑ i ∈ s, p i * (a i) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  have hb2_nn : 0 ≤ ∑ i ∈ s, p i * (b i) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  have hcs_sq : (∑ i ∈ s, p i * (a i * b i)) ^ 2 ≤
      (∑ i ∈ s, p i * (a i) ^ 2) * (∑ i ∈ s, p i * (b i) ^ 2) := by
    have hrew : (∑ i ∈ s, p i * (a i * b i)) =
        ∑ i ∈ s, (Real.sqrt (p i) * a i) * (Real.sqrt (p i) * b i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hpi := Real.mul_self_sqrt (hp i hi)
      calc
        p i * (a i * b i) = (Real.sqrt (p i) * Real.sqrt (p i)) * (a i * b i) := by rw [hpi]
        _ = (Real.sqrt (p i) * a i) * (Real.sqrt (p i) * b i) := by ring
    rw [hrew]
    calc
      (∑ i ∈ s, (Real.sqrt (p i) * a i) * (Real.sqrt (p i) * b i)) ^ 2
          ≤ (∑ i ∈ s, (Real.sqrt (p i) * a i) ^ 2) * (∑ i ∈ s, (Real.sqrt (p i) * b i) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ i ∈ s, p i * (a i) ^ 2) * (∑ i ∈ s, p i * (b i) ^ 2) := by
            congr 1 <;> refine Finset.sum_congr rfl fun i hi => by
              rw [mul_pow, Real.sq_sqrt (hp i hi)]
  have hcs : (∑ i ∈ s, p i * (a i * b i)) ≤
      Real.sqrt (∑ i ∈ s, p i * (a i) ^ 2) * Real.sqrt (∑ i ∈ s, p i * (b i) ^ 2) := by
    rw [← Real.sqrt_mul ha2_nn]
    exact Real.le_sqrt_of_sq_le hcs_sq
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hexpand : (∑ i ∈ s, p i * (a i + b i) ^ 2) =
      (∑ i ∈ s, p i * (a i) ^ 2) + 2 * (∑ i ∈ s, p i * (a i * b i)) + (∑ i ∈ s, p i * (b i) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsq : (Real.sqrt (∑ i ∈ s, p i * (a i) ^ 2) + Real.sqrt (∑ i ∈ s, p i * (b i) ^ 2)) ^ 2 =
      (∑ i ∈ s, p i * (a i) ^ 2) +
        2 * (Real.sqrt (∑ i ∈ s, p i * (a i) ^ 2) * Real.sqrt (∑ i ∈ s, p i * (b i) ^ 2)) +
        (∑ i ∈ s, p i * (b i) ^ 2) := by
    rw [add_sq, Real.sq_sqrt ha2_nn, Real.sq_sqrt hb2_nn]; ring
  linarith

private theorem integral_sub_pow_four_le {η : Measure ℝ} [IsProbabilityMeasure η]
    (h4 : MemLp id 4 η) (m : ℝ) :
    (∫ x, (x - m) ^ 4 ∂η) ≤ 8 * ((∫ x, x ^ 4 ∂η) + m ^ 4) := by
  have hint : ∀ {f : ℝ → ℝ}, MemLp f 4 η → Integrable (fun x => (f x) ^ 4) η := by
    intro f hf
    have h1 := hf.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h1.mono' (hf.aestronglyMeasurable.pow 4) (ae_of_all _ fun x => ?_)
    have h4eq : (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4eq, Real.rpow_natCast, norm_pow]
  have hsub : Integrable (fun x => (x - m) ^ 4) η := hint (h4.sub (memLp_const m))
  have hx4 : Integrable (fun x => x ^ 4) η := hint h4
  have h8 (x : ℝ) : (x - m) ^ 4 ≤ 8 * (x ^ 4 + m ^ 4) := by
    have h1 : (x - m) ^ 2 ≤ 2 * (x ^ 2 + m ^ 2) := by nlinarith [sq_nonneg (x + m)]
    have h2 : (x - m) ^ 4 ≤ (2 * (x ^ 2 + m ^ 2)) ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg (x - m)) h1 2
      linarith [show ((x - m) ^ 2) ^ 2 = (x - m) ^ 4 by ring]
    nlinarith [sq_nonneg (x ^ 2 - m ^ 2)]
  calc
    (∫ x, (x - m) ^ 4 ∂η) ≤ ∫ x, 8 * (x ^ 4 + m ^ 4) ∂η :=
      integral_mono hsub ((hx4.add (integrable_const (m ^ 4))).const_mul 8) h8
    _ = 8 * ((∫ x, x ^ 4 ∂η) + m ^ 4) := by
      rw [integral_const_mul, integral_add hx4 (integrable_const (m ^ 4)),
        integral_const, probReal_univ, one_smul]

/-- Uniform fourth-moment bound for centered tilted boundary increments over compact `J₁ ⊂ 𝒥`. -/
private theorem exists_uniform_centered_fourthMoment_opposite_tilts
    {J₁ : Set ℝ} (hJ₁_comp : IsCompact J₁) (hJ₁_sub : J₁ ⊆ stationaryTiltDomain μ ν) :
    ∃ M ≥ 0, ∀ s ∈ J₁,
      (∫ x, (x - deriv (cgf id μ) s) ^ 4 ∂μ.tilted (fun x => s * x)) ≤ M ∧
      (∫ y, (y - deriv (cgf id ν) (-s)) ^ 4 ∂ν.tilted (fun y => -s * y)) ≤ M := by
  obtain ⟨B, hB_nn, hB⟩ := exists_uniform_fourthMoment_opposite_tilts μ ν hJ₁_comp hJ₁_sub
  have hcont_μ1 : ContinuousOn (deriv (cgf id μ)) J₁ := fun s hs => by
    have h := (analyticOnNhd_iteratedDeriv_cgf id μ 1 s
      (mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ₁_sub hs)).1).continuousAt
    have h' : ContinuousAt (deriv (cgf id μ)) s := by simpa only [iteratedDeriv_one] using h
    exact h'.continuousWithinAt
  have hcont_ν1 : ContinuousOn (fun s => deriv (cgf id ν) (-s)) J₁ := fun s hs => by
    have h := (analyticOnNhd_iteratedDeriv_cgf id ν 1 (-s)
      (mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ₁_sub hs)).2).continuousAt
    have h' : ContinuousAt (deriv (cgf id ν)) (-s) := by simpa only [iteratedDeriv_one] using h
    exact (h'.comp continuous_neg.continuousAt).continuousWithinAt
  obtain ⟨M1μ, hM1μ⟩ := hJ₁_comp.exists_bound_of_continuousOn hcont_μ1
  obtain ⟨M1ν, hM1ν⟩ := hJ₁_comp.exists_bound_of_continuousOn hcont_ν1
  let M1 : ℝ := max (max M1μ M1ν) 0
  have hM1_nn : 0 ≤ M1 := le_max_right _ _
  refine ⟨8 * (B + M1 ^ 4), by positivity, fun s hs => ?_⟩
  obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain (hJ₁_sub hs)
  have hμ_int : Integrable (fun x => Real.exp (s * x)) μ :=
    interior_subset (s := integrableExpSet id μ) hsμ
  have hν_int : Integrable (fun y => Real.exp (-s * y)) ν :=
    interior_subset (s := integrableExpSet id ν) hsν
  have : IsProbabilityMeasure (μ.tilted (fun x => s * x)) := isProbabilityMeasure_tilted hμ_int
  have : IsProbabilityMeasure (ν.tilted (fun y => -s * y)) := isProbabilityMeasure_tilted hν_int
  have h1 : |deriv (cgf id μ) s| ≤ M1 :=
    (by simpa [Real.norm_eq_abs] using hM1μ s hs : |deriv (cgf id μ) s| ≤ M1μ).trans
      ((le_max_left _ _).trans (le_max_left _ 0))
  have h2 : |deriv (cgf id ν) (-s)| ≤ M1 :=
    (by simpa [Real.norm_eq_abs] using hM1ν s hs : |deriv (cgf id ν) (-s)| ≤ M1ν).trans
      ((le_max_right _ _).trans (le_max_left _ 0))
  have hm1_4 : (deriv (cgf id μ) s) ^ 4 ≤ M1 ^ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) h1 4
    have heq : |deriv (cgf id μ) s| ^ 4 = (deriv (cgf id μ) s) ^ 4 := by
      have := sq_abs (deriv (cgf id μ) s); nlinarith [sq_nonneg (deriv (cgf id μ) s)]
    linarith
  have hm2_4 : (deriv (cgf id ν) (-s)) ^ 4 ≤ M1 ^ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) h2 4
    have heq : |deriv (cgf id ν) (-s)| ^ 4 = (deriv (cgf id ν) (-s)) ^ 4 := by
      have := sq_abs (deriv (cgf id ν) (-s)); nlinarith [sq_nonneg (deriv (cgf id ν) (-s))]
    linarith
  refine ⟨?_, ?_⟩
  · have h4 : MemLp id 4 (μ.tilted (fun x => s * x)) := memLp_tilted_mul hsμ 4
    exact (integral_sub_pow_four_le h4 _).trans (by linarith [(hB s hs).1, hm1_4])
  · have h4 : MemLp id 4 (ν.tilted (fun y => -s * y)) := memLp_tilted_mul hsν 4
    exact (integral_sub_pow_four_le h4 _).trans (by linarith [(hB s hs).2, hm2_4])

/-! ### 3. Pure geometric estimates for the midpoint cut (`bf:eq:chain-size` and angle increments) -/

private theorem add_pow_four_le (x c : ℝ) : (x + c) ^ 4 ≤ 8 * (x ^ 4 + c ^ 4) := by
  have h1 : (x + c) ^ 2 ≤ 2 * (x ^ 2 + c ^ 2) := by nlinarith only [sq_nonneg (x - c)]
  have h2 : (x + c) ^ 4 ≤ (2 * (x ^ 2 + c ^ 2)) ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg (x + c)) h1 2
    linarith only [this, show ((x + c) ^ 2) ^ 2 = (x + c) ^ 4 by ring]
  nlinarith only [h2, sq_nonneg (x ^ 2 - c ^ 2)]

private theorem normalizedAngle_sub_eq {a b c d : ℝ} (hab : 0 < a + b) (hcd : 0 < c + d) :
    normalizedAngle (a, b) - normalizedAngle (c, d) =
      (a * d - b * c) / ((a + b) * (c + d)) := by
  unfold normalizedAngle
  field_simp [hab.ne', hcd.ne']
  ring

private theorem cut_geometry_bounds {k_lo k_hi : ℝ} (hk_le : k_lo ≤ k_hi)
    (hk_01 : Icc k_lo k_hi ⊆ Ioo (0 : ℝ) 1) {z : ℕ × ℕ}
    (hαz : normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) ∈ Icc k_lo k_hi)
    (hL6 : 6 ≤ z.1 + z.2)
    (hL_aK : Nat.ceil (4 / min k_lo (1 - k_hi)) + 1 < z.1 + z.2) :
    let a_K : ℝ := min k_lo (1 - k_hi)
    let q₀ : ℝ := 1 - a_K / 2
    let L : ℝ := ((z.1 + z.2 : ℕ) : ℝ)
    0 < (halfCeil z).1 ∧ 0 < (halfCeil z).2 ∧
    L / 3 ≤ ((halfCeil z).1 : ℝ) + ((halfCeil z).2 : ℝ) ∧
    ((halfCeil z).1 : ℝ) + ((halfCeil z).2 : ℝ) ≤ L ∧
    (∀ w ∈ exitTargets z, 0 < w.1 ∧ 0 < w.2 ∧
      L / 3 ≤ ((w.1 + w.2 : ℕ) : ℝ) ∧ ((w.1 + w.2 : ℕ) : ℝ) ≤ q₀ * L) ∧
    |normalizedAngle (((halfCeil z).1 : ℝ), ((halfCeil z).2 : ℝ)) -
      normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ≤ 2 / L ∧
    (∀ π : UpRightPath (halfCeil z).1 (halfCeil z).2,
      l1Norm ((((halfFloor z).1 + π.exit.1 : ℕ) : ℝ) - ((halfCeil z).1 : ℝ),
              (((halfFloor z).2 + π.exit.2 : ℕ) : ℝ) - ((halfCeil z).2 : ℝ)) ≤
        ((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) + 2) ∧
    (∀ π : UpRightPath (halfCeil z).1 (halfCeil z).2,
      |normalizedAngle ((((halfFloor z).1 + π.exit.1 : ℕ) : ℝ),
                        (((halfFloor z).2 + π.exit.2 : ℕ) : ℝ)) -
        normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4 ≤
        (648 / L ^ 4) * ((((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4) + 1)) := by
  intro a_K q₀ L
  have hk_lo_pos : 0 < k_lo := (hk_01 ⟨le_rfl, hk_le⟩).1
  have hk_hi_lt1 : k_hi < 1 := (hk_01 ⟨hk_le, le_rfl⟩).2
  have ha_K_pos : 0 < a_K := lt_min hk_lo_pos (sub_pos.mpr hk_hi_lt1)
  have hL_ge6 : (6 : ℝ) ≤ L := by dsimp [L]; exact_mod_cast hL6
  have hL_pos : 0 < L := by linarith
  have hL_cast : L = (z.1 : ℝ) + (z.2 : ℝ) := by dsimp [L]; push_cast; ring
  have hz1_ge : a_K * L ≤ (z.1 : ℝ) := by
    have h1 : k_lo ≤ (z.1 : ℝ) / L := by rw [hL_cast]; exact hαz.1
    exact (le_div_iff₀ hL_pos).mp ((min_le_left _ _).trans h1)
  have hz2_ge : a_K * L ≤ (z.2 : ℝ) := by
    have h1 : (z.1 : ℝ) / L ≤ k_hi := by rw [hL_cast]; exact hαz.2
    have hsum : (z.1 : ℝ) / L + (z.2 : ℝ) / L = 1 := by
      rw [← add_div, ← hL_cast, div_self hL_pos.ne']
    exact (le_div_iff₀ hL_pos).mp ((min_le_right _ _).trans (by linarith))
  have haL_gt4 : (4 : ℝ) < a_K * L := by
    have hnat : Nat.ceil (4 / a_K) < z.1 + z.2 := by dsimp only [a_K]; omega
    have hlt : (Nat.ceil (4 / a_K) : ℝ) < L := by dsimp [L]; exact_mod_cast hnat
    have h2 : 4 / a_K < L := lt_of_le_of_lt (Nat.le_ceil (4 / a_K)) hlt
    exact ((div_lt_iff₀ ha_K_pos).mp h2).trans_eq (mul_comm L a_K)
  have hz1_ge4 : 4 ≤ z.1 := by
    have : (4 : ℝ) < (z.1 : ℝ) := lt_of_lt_of_le haL_gt4 hz1_ge
    exact_mod_cast this.le
  have hz2_ge4 : 4 ≤ z.2 := by
    have : (4 : ℝ) < (z.2 : ℝ) := lt_of_lt_of_le haL_gt4 hz2_ge
    exact_mod_cast this.le
  have hz0_1_pos : 0 < (halfFloor z).1 := by simp only [halfFloor]; omega
  have hz0_2_pos : 0 < (halfFloor z).2 := by simp only [halfFloor]; omega
  have hd1_pos : 0 < (halfCeil z).1 := by simp only [halfCeil]; omega
  have hd2_pos : 0 < (halfCeil z).2 := by simp only [halfCeil]; omega
  have hd1_ge : (z.1 : ℝ) / 2 ≤ ((halfCeil z).1 : ℝ) := by
    have : z.1 ≤ 2 * (halfCeil z).1 := by simp only [halfCeil]; omega
    have hcast : (z.1 : ℝ) ≤ 2 * ((halfCeil z).1 : ℝ) := by exact_mod_cast this
    linarith
  have hd2_ge : (z.2 : ℝ) / 2 ≤ ((halfCeil z).2 : ℝ) := by
    have : z.2 ≤ 2 * (halfCeil z).2 := by simp only [halfCeil]; omega
    have hcast : (z.2 : ℝ) ≤ 2 * ((halfCeil z).2 : ℝ) := by exact_mod_cast this
    linarith
  have hd_sum_lo : L / 3 ≤ ((halfCeil z).1 : ℝ) + ((halfCeil z).2 : ℝ) := by linarith [hL_cast]
  have hd_sum_hi : ((halfCeil z).1 : ℝ) + ((halfCeil z).2 : ℝ) ≤ L := by
    have : (halfCeil z).1 + (halfCeil z).2 ≤ z.1 + z.2 := by simp only [halfCeil]; omega
    dsimp [L]; exact_mod_cast this
  have hchain : ∀ w ∈ exitTargets z, 0 < w.1 ∧ 0 < w.2 ∧
      L / 3 ≤ ((w.1 + w.2 : ℕ) : ℝ) ∧ ((w.1 + w.2 : ℕ) : ℝ) ≤ q₀ * L := by
    intro w hw
    have hw_cases : (∃ k ≤ (halfCeil z).1, w = ((halfFloor z).1 + k, (halfFloor z).2)) ∨
        (∃ l ≤ (halfCeil z).2, w = ((halfFloor z).1, (halfFloor z).2 + l)) := by
      unfold exitTargets at hw
      rw [Finset.mem_union] at hw
      rcases hw with hw1 | hw2
      · left; rw [Finset.mem_image] at hw1
        rcases hw1 with ⟨k, hk, rfl⟩
        exact ⟨k, by have := Finset.mem_range.mp hk; omega, rfl⟩
      · right; rw [Finset.mem_image] at hw2
        rcases hw2 with ⟨l, hl, rfl⟩
        exact ⟨l, by have := Finset.mem_range.mp hl; omega, rfl⟩
    have hw1_ge : (halfFloor z).1 ≤ w.1 := by
      rcases hw_cases with ⟨k, _, rfl⟩ | ⟨l, _, rfl⟩ <;> dsimp <;> omega
    have hw2_ge : (halfFloor z).2 ≤ w.2 := by
      rcases hw_cases with ⟨k, _, rfl⟩ | ⟨l, _, rfl⟩ <;> dsimp <;> omega
    have hw_sum_lo : L / 3 ≤ ((w.1 + w.2 : ℕ) : ℝ) := by
      have : z.1 + z.2 ≤ 2 * (w.1 + w.2) + 2 := by simp only [halfFloor] at hw1_ge hw2_ge; omega
      have hcast : L ≤ 2 * ((w.1 + w.2 : ℕ) : ℝ) + 2 := by dsimp [L]; exact_mod_cast this
      linarith [hL_ge6]
    have hw_sum_hi : ((w.1 + w.2 : ℕ) : ℝ) ≤ q₀ * L := by
      rcases hw_cases with ⟨k, hk, rfl⟩ | ⟨l, hl, rfl⟩
      · have hle : (halfFloor z).1 + k + (halfFloor z).2 + (halfCeil z).2 ≤ z.1 + z.2 := by
          simp only [halfFloor, halfCeil] at hk ⊢; omega
        have hcast : (((halfFloor z).1 + k + (halfFloor z).2 : ℕ) : ℝ) + ((halfCeil z).2 : ℝ) ≤ L := by
          dsimp [L]; exact_mod_cast hle
        dsimp [q₀]; linarith [hd2_ge, hz2_ge]
      · have hle : (halfFloor z).1 + ((halfFloor z).2 + l) + (halfCeil z).1 ≤ z.1 + z.2 := by
          simp only [halfFloor, halfCeil] at hl ⊢; omega
        have hcast : (((halfFloor z).1 + ((halfFloor z).2 + l) : ℕ) : ℝ) + ((halfCeil z).1 : ℝ) ≤ L := by
          dsimp [L]; exact_mod_cast hle
        dsimp [q₀]; linarith [hd1_ge, hz1_ge]
    exact ⟨lt_of_lt_of_le hz0_1_pos hw1_ge, lt_of_lt_of_le hz0_2_pos hw2_ge, hw_sum_lo, hw_sum_hi⟩
  have hd_α_diff : |normalizedAngle (((halfCeil z).1 : ℝ), ((halfCeil z).2 : ℝ)) -
      normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ≤ 2 / L := by
    have hd_sum_pos : 0 < ((halfCeil z).1 : ℝ) + ((halfCeil z).2 : ℝ) := by linarith
    have hz_sum_pos : 0 < (z.1 : ℝ) + (z.2 : ℝ) := by linarith [hL_cast]
    rw [normalizedAngle_sub_eq hd_sum_pos hz_sum_pos, ← hL_cast, abs_div,
      abs_of_pos (mul_pos hd_sum_pos hL_pos)]
    have hnum_le : |((halfCeil z).1 : ℝ) * (z.2 : ℝ) - ((halfCeil z).2 : ℝ) * (z.1 : ℝ)| ≤ L := by
      have hr1_0 : 0 ≤ 2 * ((halfCeil z).1 : ℝ) - (z.1 : ℝ) := by linarith [hd1_ge]
      have hr1_1 : 2 * ((halfCeil z).1 : ℝ) - (z.1 : ℝ) ≤ 1 := by
        have : 2 * (halfCeil z).1 ≤ z.1 + 1 := by simp only [halfCeil]; omega
        have hcast : 2 * ((halfCeil z).1 : ℝ) ≤ (z.1 : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hr2_0 : 0 ≤ 2 * ((halfCeil z).2 : ℝ) - (z.2 : ℝ) := by linarith [hd2_ge]
      have hr2_1 : 2 * ((halfCeil z).2 : ℝ) - (z.2 : ℝ) ≤ 1 := by
        have : 2 * (halfCeil z).2 ≤ z.2 + 1 := by simp only [halfCeil]; omega
        have hcast : 2 * ((halfCeil z).2 : ℝ) ≤ (z.2 : ℝ) + 1 := by exact_mod_cast this
        linarith
      have heq2 : 2 * (((halfCeil z).1 : ℝ) * (z.2 : ℝ) - ((halfCeil z).2 : ℝ) * (z.1 : ℝ)) =
          (2 * ((halfCeil z).1 : ℝ) - (z.1 : ℝ)) * (z.2 : ℝ) -
            (2 * ((halfCeil z).2 : ℝ) - (z.2 : ℝ)) * (z.1 : ℝ) := by ring
      have habs2 : |2 * (((halfCeil z).1 : ℝ) * (z.2 : ℝ) - ((halfCeil z).2 : ℝ) * (z.1 : ℝ))| ≤ 2 * L := by
        rw [heq2]
        have h1 : |(2 * ((halfCeil z).1 : ℝ) - (z.1 : ℝ)) * (z.2 : ℝ)| ≤ (z.2 : ℝ) := by
          rw [abs_mul, abs_of_nonneg hr1_0, abs_of_nonneg (Nat.cast_nonneg z.2)]
          nlinarith [Nat.cast_nonneg (α := ℝ) z.2]
        have h2 : |(2 * ((halfCeil z).2 : ℝ) - (z.2 : ℝ)) * (z.1 : ℝ)| ≤ (z.1 : ℝ) := by
          rw [abs_mul, abs_of_nonneg hr2_0, abs_of_nonneg (Nat.cast_nonneg z.1)]
          nlinarith [Nat.cast_nonneg (α := ℝ) z.1]
        have h3 := abs_sub ((2 * ((halfCeil z).1 : ℝ) - (z.1 : ℝ)) * (z.2 : ℝ))
          ((2 * ((halfCeil z).2 : ℝ) - (z.2 : ℝ)) * (z.1 : ℝ))
        linarith [hL_cast]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs2
      linarith
    have hL2_le : L / 2 ≤ ((halfCeil z).1 : ℝ) + ((halfCeil z).2 : ℝ) := by linarith [hL_cast]
    have hden_ge : L ^ 2 / 2 ≤ (((halfCeil z).1 : ℝ) + ((halfCeil z).2 : ℝ)) * L := by nlinarith
    calc
      |((halfCeil z).1 : ℝ) * (z.2 : ℝ) - ((halfCeil z).2 : ℝ) * (z.1 : ℝ)| /
          ((((halfCeil z).1 : ℝ) + ((halfCeil z).2 : ℝ)) * L)
          ≤ L / (L ^ 2 / 2) := div_le_div₀ hL_pos.le hnum_le (by positivity) hden_ge
      _ = 2 / L := by field_simp [hL_pos.ne']
  have hl1_bound : ∀ π : UpRightPath (halfCeil z).1 (halfCeil z).2,
      l1Norm ((((halfFloor z).1 + π.exit.1 : ℕ) : ℝ) - ((halfCeil z).1 : ℝ),
              (((halfFloor z).2 + π.exit.2 : ℕ) : ℝ) - ((halfCeil z).2 : ℝ)) ≤
        ((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) + 2 := by
    intro π
    unfold l1Norm
    have hg1_0 : 0 ≤ ((halfCeil z).1 : ℝ) - ((halfFloor z).1 : ℝ) := by
      have : (halfFloor z).1 ≤ (halfCeil z).1 := by simp only [halfFloor, halfCeil]; omega
      have hcast : ((halfFloor z).1 : ℝ) ≤ ((halfCeil z).1 : ℝ) := by exact_mod_cast this
      linarith
    have hg1_1 : ((halfCeil z).1 : ℝ) - ((halfFloor z).1 : ℝ) ≤ 1 := by
      have : (halfCeil z).1 ≤ (halfFloor z).1 + 1 := by simp only [halfFloor, halfCeil]; omega
      have hcast : ((halfCeil z).1 : ℝ) ≤ ((halfFloor z).1 : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hg2_0 : 0 ≤ ((halfCeil z).2 : ℝ) - ((halfFloor z).2 : ℝ) := by
      have : (halfFloor z).2 ≤ (halfCeil z).2 := by simp only [halfFloor, halfCeil]; omega
      have hcast : ((halfFloor z).2 : ℝ) ≤ ((halfCeil z).2 : ℝ) := by exact_mod_cast this
      linarith
    have hg2_1 : ((halfCeil z).2 : ℝ) - ((halfFloor z).2 : ℝ) ≤ 1 := by
      have : (halfCeil z).2 ≤ (halfFloor z).2 + 1 := by simp only [halfFloor, halfCeil]; omega
      have hcast : ((halfCeil z).2 : ℝ) ≤ ((halfFloor z).2 : ℝ) + 1 := by exact_mod_cast this
      linarith
    have ha1 : |(((halfFloor z).1 + π.exit.1 : ℕ) : ℝ) - ((halfCeil z).1 : ℝ)| ≤ (π.exit.1 : ℝ) + 1 := by
      push_cast
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) π.exit.1], by linarith⟩
    have ha2 : |(((halfFloor z).2 + π.exit.2 : ℕ) : ℝ) - ((halfCeil z).2 : ℝ)| ≤ (π.exit.2 : ℝ) + 1 := by
      push_cast
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) π.exit.2], by linarith⟩
    linarith
  have hang_bound : ∀ π : UpRightPath (halfCeil z).1 (halfCeil z).2,
      |normalizedAngle ((((halfFloor z).1 + π.exit.1 : ℕ) : ℝ),
                        (((halfFloor z).2 + π.exit.2 : ℕ) : ℝ)) -
        normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4 ≤
        (648 / L ^ 4) * ((((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4) + 1) := by
    intro π
    let w : ℕ × ℕ := ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2)
    obtain ⟨hw1, hw2, hw_lo, _⟩ := hchain w (exit_add_mem_exitTargets z π)
    have hw_sum_pos : 0 < (w.1 : ℝ) + (w.2 : ℝ) := by
      have : (0 : ℝ) < (w.1 : ℝ) := by exact_mod_cast hw1
      have : (0 : ℝ) < (w.2 : ℝ) := by exact_mod_cast hw2
      linarith
    have hz_sum_pos : 0 < (z.1 : ℝ) + (z.2 : ℝ) := by linarith [hL_cast]
    have hnum_le : |(w.1 : ℝ) * (z.2 : ℝ) - (w.2 : ℝ) * (z.1 : ℝ)| ≤
        (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) + 1) * L := by
      let r1 : ℝ := (z.1 : ℝ) - 2 * ((halfFloor z).1 : ℝ)
      let r2 : ℝ := (z.2 : ℝ) - 2 * ((halfFloor z).2 : ℝ)
      have hr1_0 : 0 ≤ r1 := by
        have : 2 * (halfFloor z).1 ≤ z.1 := by simp only [halfFloor]; omega
        have hcast : 2 * ((halfFloor z).1 : ℝ) ≤ (z.1 : ℝ) := by exact_mod_cast this
        dsimp [r1]; linarith
      have hr1_1 : r1 ≤ 1 := by
        have : z.1 ≤ 2 * (halfFloor z).1 + 1 := by simp only [halfFloor]; omega
        have hcast : (z.1 : ℝ) ≤ 2 * ((halfFloor z).1 : ℝ) + 1 := by exact_mod_cast this
        dsimp [r1]; linarith
      have hr2_0 : 0 ≤ r2 := by
        have : 2 * (halfFloor z).2 ≤ z.2 := by simp only [halfFloor]; omega
        have hcast : 2 * ((halfFloor z).2 : ℝ) ≤ (z.2 : ℝ) := by exact_mod_cast this
        dsimp [r2]; linarith
      have hr2_1 : r2 ≤ 1 := by
        have : z.2 ≤ 2 * (halfFloor z).2 + 1 := by simp only [halfFloor]; omega
        have hcast : (z.2 : ℝ) ≤ 2 * ((halfFloor z).2 : ℝ) + 1 := by exact_mod_cast this
        dsimp [r2]; linarith
      have heq2 : 2 * ((w.1 : ℝ) * (z.2 : ℝ) - (w.2 : ℝ) * (z.1 : ℝ)) =
          (2 * (π.exit.1 : ℝ) - r1) * (z.2 : ℝ) - (2 * (π.exit.2 : ℝ) - r2) * (z.1 : ℝ) := by
        dsimp [w, r1, r2]; push_cast; ring
      have habs2 : |2 * ((w.1 : ℝ) * (z.2 : ℝ) - (w.2 : ℝ) * (z.1 : ℝ))| ≤
          2 * ((((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) + 1) * L) := by
        rw [heq2]
        have h1 : |(2 * (π.exit.1 : ℝ) - r1) * (z.2 : ℝ)| ≤ (2 * (π.exit.1 : ℝ) + 1) * (z.2 : ℝ) := by
          rw [abs_mul, abs_of_nonneg (a := (z.2 : ℝ)) (Nat.cast_nonneg z.2)]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg z.2)
          exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) π.exit.1], by linarith⟩
        have h2 : |(2 * (π.exit.2 : ℝ) - r2) * (z.1 : ℝ)| ≤ (2 * (π.exit.2 : ℝ) + 1) * (z.1 : ℝ) := by
          rw [abs_mul, abs_of_nonneg (a := (z.1 : ℝ)) (Nat.cast_nonneg z.1)]
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg z.1)
          exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) π.exit.2], by linarith⟩
        have h3 := abs_sub ((2 * (π.exit.1 : ℝ) - r1) * (z.2 : ℝ))
          ((2 * (π.exit.2 : ℝ) - r2) * (z.1 : ℝ))
        have hz1_le_L : (z.1 : ℝ) ≤ L := by linarith only [hL_cast, Nat.cast_nonneg (α := ℝ) z.2]
        have hz2_le_L : (z.2 : ℝ) ≤ L := by linarith only [hL_cast, Nat.cast_nonneg (α := ℝ) z.1]
        nlinarith only [h1, h2, h3, hz1_le_L, hz2_le_L, hL_cast,
          Nat.cast_nonneg (α := ℝ) π.exit.1, Nat.cast_nonneg (α := ℝ) π.exit.2]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs2
      linarith only [habs2]
    have hden_ge : L ^ 2 / 3 ≤ ((w.1 : ℝ) + (w.2 : ℝ)) * L := by
      have hw_cast : ((w.1 + w.2 : ℕ) : ℝ) = (w.1 : ℝ) + (w.2 : ℝ) := by push_cast; ring
      nlinarith only [hw_lo, hw_cast, hL_pos]
    have hang1 : |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ≤
        3 * (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) + 1) / L := by
      rw [normalizedAngle_sub_eq hw_sum_pos hz_sum_pos, ← hL_cast, abs_div,
        abs_of_pos (mul_pos hw_sum_pos hL_pos)]
      have hdiv : |(w.1 : ℝ) * (z.2 : ℝ) - (w.2 : ℝ) * (z.1 : ℝ)| / (((w.1 : ℝ) + (w.2 : ℝ)) * L) ≤
          ((((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) + 1) * L) / (L ^ 2 / 3) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      have hsimp : ((((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) + 1) * L) / (L ^ 2 / 3) =
          3 * (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) + 1) / L := by
        field_simp [hL_pos.ne']
      exact hdiv.trans_eq hsimp
    have hpow4_1 : (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) + 1) ^ 4 ≤
        8 * ((((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4) + 1) := by
      simpa only [one_pow] using add_pow_four_le ((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) 1
    calc
      |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4
          ≤ (3 * (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) + 1) / L) ^ 4 :=
            pow_le_pow_left₀ (abs_nonneg _) hang1 4
      _ = 81 * (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) + 1) ^ 4 / L ^ 4 := by ring
      _ ≤ 81 * (8 * ((((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4) + 1)) / L ^ 4 := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow4_1 (by norm_num))
              (by positivity)
      _ = (648 / L ^ 4) * ((((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4) + 1) := by ring
  exact ⟨hd1_pos, hd2_pos, hd_sum_lo, hd_sum_hi, hchain, hd_α_diff, hl1_bound, hang_bound⟩

/-! ### 4. Stationary cut-error `L²` bound via `bf:lem:walk` -/

private theorem cut_stationary_error_bound (hD : D.MonotoneOnGaps)
    {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) (z₀ d : ℕ × ℕ)
    {C_stat M4 L : ℝ} (hC_stat_pos : 0 < C_stat) (hM4_nn : 0 ≤ M4) (hL_pos : 0 < L)
    (hvar_L : D.coupledHeightVariance s (-s) d.1 d.2 ≤ C_stat * L ^ (2 / 3 : ℝ))
    (hexit4_int : Integrable (fun ω => ∫ π, (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4)
        ∂D.cutPathMeasure hD s z₀ ω d.1 d.2) uniformInputMeasure)
    (hexit4_bd : (∫ ω, ∫ π, (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4)
        ∂D.cutPathMeasure hD s z₀ ω d.1 d.2 ∂uniformInputMeasure) ≤ C_stat * L ^ (8 / 3 : ℝ))
    (hM4_μ : (∫ x, (x - deriv (cgf id μ) s) ^ 4 ∂μ.tilted (fun x => s * x)) ≤ M4)
    (hM4_ν : (∫ y, (y - deriv (cgf id ν) (-s)) ^ 4 ∂ν.tilted (fun y => -s * y)) ≤ M4) :
    let Shat := fun (ω : InputSite → ℝ) (a b : ℕ) =>
      D.cutHeight s z₀ ω a b - shapeLinear μ ν s ((a : ℝ), (b : ℝ))
    let errS := fun (ω : InputSite → ℝ) =>
      Shat ω d.1 d.2 - ∫ π, Shat ω π.exit.1 π.exit.2 ∂D.cutPathMeasure hD s z₀ ω d.1 d.2
    MemLp (fun ω => |errS ω|) 2 uniformInputMeasure ∧
      Real.sqrt (∫ ω, (|errS ω|) ^ 2 ∂uniformInputMeasure) ≤
        Real.sqrt (3 * (C_stat + 2 * (2 * Real.sqrt M4 + 16 * Real.sqrt (C_stat * M4)))) *
          L ^ (1 / 3 : ℝ) := by
  intro Shat errS
  obtain ⟨hsμ, hsν⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  have hμ_exp : Integrable (fun x => Real.exp (s * x)) μ :=
    interior_subset (s := integrableExpSet id μ) hsμ
  have hν_exp : Integrable (fun y => Real.exp (-s * y)) ν :=
    interior_subset (s := integrableExpSet id ν) hsν
  have : IsProbabilityMeasure (μ.tilted (fun x => s * x)) := isProbabilityMeasure_tilted hμ_exp
  have : IsProbabilityMeasure (ν.tilted (fun y => -s * y)) := isProbabilityMeasure_tilted hν_exp
  let μs := μ.tilted (fun x => s * x)
  let νs := ν.tilted (fun y => -s * y)
  have hmp_cut := measurePreserving_cutUniformEnv z₀
  have hShat_d_mem2 : MemLp (fun ω => Shat ω d.1 d.2) 2 uniformInputMeasure :=
    ((D.memLp_coupledHeight_oppositeTilt hs d.1 d.2).comp_measurePreserving hmp_cut).sub (memLp_const _)
  have hShat_d_sq_bd : (∫ ω, (Shat ω d.1 d.2) ^ 2 ∂uniformInputMeasure) ≤ C_stat * L ^ (2 / 3 : ℝ) := by
    have hmean_d : (∫ ω, D.coupledHeight s (-s) ω d.1 d.2 ∂uniformInputMeasure) =
        shapeLinear μ ν s ((d.1 : ℝ), (d.2 : ℝ)) := by
      simpa only [tiltedMeanPhi, shapeLinear] using (D.integral_coupledHeight_oppositeTilt hs d.1 d.2).2
    have hcomp_eq : (∫ ω, (Shat ω d.1 d.2) ^ 2 ∂uniformInputMeasure) =
        ∫ ω, (D.coupledHeight s (-s) ω d.1 d.2 - shapeLinear μ ν s ((d.1 : ℝ), (d.2 : ℝ))) ^ 2
          ∂uniformInputMeasure := by
      have hm : AEStronglyMeasurable
          (fun ω => (D.coupledHeight s (-s) ω d.1 d.2 - shapeLinear μ ν s ((d.1 : ℝ), (d.2 : ℝ))) ^ 2)
          uniformInputMeasure :=
        (((D.measurable_coupledHeight s (-s) d.1 d.2).sub measurable_const).pow_const 2).aestronglyMeasurable
      exact hmp_cut.hasLaw.integral_comp hm
    rw [hcomp_eq, ← hmean_d, ← variance_eq_integral (D.measurable_coupledHeight s (-s) d.1 d.2).aemeasurable]
    exact hvar_L
  let ξ_h : ℕ → (InputSite → ℝ) → ℝ := fun i ω =>
    lowerQuantile μs (ω (.bottom i)) - deriv (cgf id μ) s
  let ξ_v : ℕ → (InputSite → ℝ) → ℝ := fun j ω =>
    lowerQuantile νs (ω (.left j)) - deriv (cgf id ν) (-s)
  have hi_unif : iIndepFun (fun (site : InputSite) (ω : InputSite → ℝ) => ω site) uniformInputMeasure := by
    unfold uniformInputMeasure
    exact iIndepFun_infinitePi (P := fun _ : InputSite => volume.restrict (Ioo (0 : ℝ) 1))
      (X := fun _ x => x) (fun _ => measurable_id)
  have hξ_h_ind : iIndepFun ξ_h uniformInputMeasure :=
    (hi_unif.precomp (fun _ _ h => InputSite.bottom.inj h)).comp
      (fun _ u => lowerQuantile μs u - deriv (cgf id μ) s)
      (fun _ => (measurable_lowerQuantile μs).sub measurable_const)
  have hξ_v_ind : iIndepFun ξ_v uniformInputMeasure :=
    (hi_unif.precomp (fun _ _ h => InputSite.left.inj h)).comp
      (fun _ u => lowerQuantile νs u - deriv (cgf id ν) (-s))
      (fun _ => (measurable_lowerQuantile νs).sub measurable_const)
  have hξ_h_law (i : ℕ) : HasLaw (fun ω => lowerQuantile μs (ω (.bottom i))) μs uniformInputMeasure :=
    (MeasurePreserving.comp ⟨measurable_lowerQuantile μs, map_lowerQuantile μs⟩
      (measurePreserving_eval_infinitePi (fun _ : InputSite => volume.restrict (Ioo (0 : ℝ) 1))
        (.bottom i))).hasLaw
  have hξ_v_law (j : ℕ) : HasLaw (fun ω => lowerQuantile νs (ω (.left j))) νs uniformInputMeasure :=
    (MeasurePreserving.comp ⟨measurable_lowerQuantile νs, map_lowerQuantile νs⟩
      (measurePreserving_eval_infinitePi (fun _ : InputSite => volume.restrict (Ioo (0 : ℝ) 1))
        (.left j))).hasLaw
  have hξ_h_L4 (i : ℕ) : MemLp (ξ_h i) 4 uniformInputMeasure :=
    ((hξ_h_law i).memLp (memLp_tilted_mul hsμ 4)).sub (memLp_const _)
  have hξ_v_L4 (j : ℕ) : MemLp (ξ_v j) 4 uniformInputMeasure :=
    ((hξ_v_law j).memLp (memLp_tilted_mul hsν 4)).sub (memLp_const _)
  have hξ_h_zero (i : ℕ) : (∫ ω, ξ_h i ω ∂uniformInputMeasure) = 0 := by
    have h1 : Integrable (fun ω => lowerQuantile μs (ω (.bottom i))) uniformInputMeasure :=
      ((hξ_h_law i).memLp (memLp_tilted_mul hsμ 2)).integrable (by norm_num)
    rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul,
      (hξ_h_law i).integral_eq, ← deriv_cgf_eq_integral_tilted hsμ, sub_self]
  have hξ_v_zero (j : ℕ) : (∫ ω, ξ_v j ω ∂uniformInputMeasure) = 0 := by
    have h1 : Integrable (fun ω => lowerQuantile νs (ω (.left j))) uniformInputMeasure :=
      ((hξ_v_law j).memLp (memLp_tilted_mul hsν 2)).integrable (by norm_num)
    rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul,
      (hξ_v_law j).integral_eq, ← deriv_cgf_eq_integral_tilted hsν, sub_self]
  have hξ_h_4 (i : ℕ) : (∫ ω, (ξ_h i ω) ^ 4 ∂uniformInputMeasure) ≤ M4 := by
    have hm : AEStronglyMeasurable (fun x : ℝ => (x - deriv (cgf id μ) s) ^ 4) μs :=
      ((continuous_id.sub continuous_const).pow 4).aestronglyMeasurable
    have heq : (∫ ω, (ξ_h i ω) ^ 4 ∂uniformInputMeasure) =
        ∫ x, (x - deriv (cgf id μ) s) ^ 4 ∂μs := (hξ_h_law i).integral_comp hm
    rw [heq]; exact hM4_μ
  have hξ_v_4 (j : ℕ) : (∫ ω, (ξ_v j ω) ^ 4 ∂uniformInputMeasure) ≤ M4 := by
    have hm : AEStronglyMeasurable (fun y : ℝ => (y - deriv (cgf id ν) (-s)) ^ 4) νs :=
      ((continuous_id.sub continuous_const).pow 4).aestronglyMeasurable
    have heq : (∫ ω, (ξ_v j ω) ^ 4 ∂uniformInputMeasure) =
        ∫ y, (y - deriv (cgf id ν) (-s)) ^ 4 ∂νs := (hξ_v_law j).integral_comp hm
    rw [heq]; exact hM4_ν
  have hShat_h_eq (k : ℕ) (ω : InputSite → ℝ) :
      Shat ω k 0 = ∑ i ∈ Finset.range k, ξ_h i ω := by
    dsimp only [Shat, cutHeight, coupledHeight, shapeLinear]
    rw [D.inputHeight_bottom, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    simp only [CharP.cast_eq_zero, zero_mul, add_zero]
    rfl
  have hShat_v_eq (l : ℕ) (ω : InputSite → ℝ) :
      Shat ω 0 l = ∑ j ∈ Finset.range l, ξ_v j ω := by
    dsimp only [Shat, cutHeight, coupledHeight, shapeLinear]
    rw [D.inputHeight_left, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    simp only [CharP.cast_eq_zero, zero_mul, zero_add]
    rfl
  let q_h : ℕ → (InputSite → ℝ) → ℝ := fun k ω =>
    (D.cutPathMeasure hD s z₀ ω d.1 d.2).real {π | π.exit = (k, 0)}
  let q_v : ℕ → (InputSite → ℝ) → ℝ := fun l ω =>
    (D.cutPathMeasure hD s z₀ ω d.1 d.2).real {π | π.exit = (0, l)}
  have hqh_sum_le (ω : InputSite → ℝ) : (∑ k ∈ Finset.range (d.1 + 1), q_h k ω) ≤ 1 := by
    have hdisj : PairwiseDisjoint (Finset.range (d.1 + 1) : Set ℕ)
        (fun k => {π : UpRightPath d.1 d.2 | π.exit = (k, 0)}) := by
      intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Set.disjoint_left]
      intro π h1 h2; exact hne (Prod.mk.inj (h1.symm.trans h2)).1
    rw [← measureReal_biUnion_finset hdisj (fun _ _ => MeasurableSet.of_discrete)]
    exact probMeasureReal_le_one _ _
  have hqv_sum_le (ω : InputSite → ℝ) : (∑ l ∈ Finset.range (d.2 + 1), q_v l ω) ≤ 1 := by
    have hdisj : PairwiseDisjoint (Finset.range (d.2 + 1) : Set ℕ)
        (fun l => {π : UpRightPath d.1 d.2 | π.exit = (0, l)}) := by
      intro l₁ _ l₂ _ hne; change Disjoint _ _; rw [Set.disjoint_left]
      intro π h1 h2; exact hne (Prod.mk.inj (h1.symm.trans h2)).2
    rw [← measureReal_biUnion_finset hdisj (fun _ _ => MeasurableSet.of_discrete)]
    exact probMeasureReal_le_one _ _
  have hqh_mom_pt (ω : InputSite → ℝ) :
      (∑ k ∈ Finset.range (d.1 + 1), q_h k ω * (k : ℝ) ^ 4) ≤
        ∫ π, (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4) ∂D.cutPathMeasure hD s z₀ ω d.1 d.2 := by
    have heq : (∑ k ∈ Finset.range (d.1 + 1), q_h k ω * (k : ℝ) ^ 4) =
        ∫ π, (∑ k ∈ Finset.range (d.1 + 1),
          (({q : UpRightPath d.1 d.2 | q.exit = (k, 0)}).indicator
            (fun _ : UpRightPath d.1 d.2 => (1 : ℝ)) π) * (k : ℝ) ^ 4)
          ∂D.cutPathMeasure hD s z₀ ω d.1 d.2 := by
      rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_mul_const]
      exact congrArg (· * (k : ℝ) ^ 4) (integral_indicator_one MeasurableSet.of_discrete).symm
    rw [heq]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun π => ?_
    by_cases h2 : π.exit.2 = 0
    · have h1 : π.exit.1 < d.1 + 1 := by rcases π.exit_on_axes with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
      rw [Finset.sum_eq_single π.exit.1]
      · have hmem : π ∈ {q : UpRightPath d.1 d.2 | q.exit = (π.exit.1, 0)} := Prod.ext rfl h2
        simp [Set.indicator_of_mem hmem, h2]
      · intro k _ hne
        have hnot : π ∉ {q : UpRightPath d.1 d.2 | q.exit = (k, 0)} := fun hm =>
          hne (congrArg Prod.fst hm).symm
        simp [Set.indicator_of_notMem hnot]
      · intro hnot; exact absurd (Finset.mem_range.mpr h1) hnot
    · have hzero : (∑ k ∈ Finset.range (d.1 + 1),
          (({q : UpRightPath d.1 d.2 | q.exit = (k, 0)}).indicator
            (fun _ : UpRightPath d.1 d.2 => (1 : ℝ)) π) * (k : ℝ) ^ 4) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hnot : π ∉ {q : UpRightPath d.1 d.2 | q.exit = (k, 0)} := fun hm =>
          h2 (congrArg Prod.snd hm)
        simp [Set.indicator_of_notMem hnot]
      rw [hzero]; positivity
  have hqv_mom_pt (ω : InputSite → ℝ) :
      (∑ l ∈ Finset.range (d.2 + 1), q_v l ω * (l : ℝ) ^ 4) ≤
        ∫ π, (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4) ∂D.cutPathMeasure hD s z₀ ω d.1 d.2 := by
    have heq : (∑ l ∈ Finset.range (d.2 + 1), q_v l ω * (l : ℝ) ^ 4) =
        ∫ π, (∑ l ∈ Finset.range (d.2 + 1),
          (({q : UpRightPath d.1 d.2 | q.exit = (0, l)}).indicator
            (fun _ : UpRightPath d.1 d.2 => (1 : ℝ)) π) * (l : ℝ) ^ 4)
          ∂D.cutPathMeasure hD s z₀ ω d.1 d.2 := by
      rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_mul_const]
      exact congrArg (· * (l : ℝ) ^ 4) (integral_indicator_one MeasurableSet.of_discrete).symm
    rw [heq]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun π => ?_
    by_cases h1 : π.exit.1 = 0
    · have h2 : π.exit.2 < d.2 + 1 := by rcases π.exit_on_axes with ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega
      rw [Finset.sum_eq_single π.exit.2]
      · have hmem : π ∈ {q : UpRightPath d.1 d.2 | q.exit = (0, π.exit.2)} := Prod.ext h1 rfl
        simp [Set.indicator_of_mem hmem, h1]
      · intro l _ hne
        have hnot : π ∉ {q : UpRightPath d.1 d.2 | q.exit = (0, l)} := fun hm =>
          hne (congrArg Prod.snd hm).symm
        simp [Set.indicator_of_notMem hnot]
      · intro hnot; exact absurd (Finset.mem_range.mpr h2) hnot
    · have hzero : (∑ l ∈ Finset.range (d.2 + 1),
          (({q : UpRightPath d.1 d.2 | q.exit = (0, l)}).indicator
            (fun _ : UpRightPath d.1 d.2 => (1 : ℝ)) π) * (l : ℝ) ^ 4) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        have hnot : π ∉ {q : UpRightPath d.1 d.2 | q.exit = (0, l)} := fun hm =>
          h1 (congrArg Prod.fst hm)
        simp [Set.indicator_of_notMem hnot]
      rw [hzero]; positivity
  have hqh_mom_bd : (∫ ω, ∑ k ∈ Finset.range (d.1 + 1), q_h k ω * (k : ℝ) ^ 4 ∂uniformInputMeasure) ≤
      C_stat * L ^ (8 / 3 : ℝ) :=
    (integral_mono
      (integrable_finsetSum _ fun k _ => (D.integrable_cutPathMeasure_real hD s z₀ d.1 d.2 _).mul_const _)
      hexit4_int hqh_mom_pt).trans hexit4_bd
  have hqv_mom_bd : (∫ ω, ∑ l ∈ Finset.range (d.2 + 1), q_v l ω * (l : ℝ) ^ 4 ∂uniformInputMeasure) ≤
      C_stat * L ^ (8 / 3 : ℝ) :=
    (integral_mono
      (integrable_finsetSum _ fun l _ => (D.integrable_cutPathMeasure_real hD s z₀ d.1 d.2 _).mul_const _)
      hexit4_int hqv_mom_pt).trans hexit4_bd
  obtain ⟨_, hwalk_h_int, _, hwalk_h_bd⟩ :=
    integral_weighted_partialSum_sq_finset_le (N := d.1 + 1) ξ_h q_h hM4_nn hC_stat_pos.le hL_pos
      hξ_h_ind hξ_h_L4 hξ_h_zero hξ_h_4
      (fun k _ => (D.measurable_cutPathMeasure_real hD s z₀ d.1 d.2 _).aemeasurable)
      (ae_of_all _ fun _ _ _ => measureReal_nonneg) (ae_of_all _ hqh_sum_le) hqh_mom_bd
  obtain ⟨_, hwalk_v_int, _, hwalk_v_bd⟩ :=
    integral_weighted_partialSum_sq_finset_le (N := d.2 + 1) ξ_v q_v hM4_nn hC_stat_pos.le hL_pos
      hξ_v_ind hξ_v_L4 hξ_v_zero hξ_v_4
      (fun l _ => (D.measurable_cutPathMeasure_real hD s z₀ d.1 d.2 _).aemeasurable)
      (ae_of_all _ fun _ _ _ => measureReal_nonneg) (ae_of_all _ hqv_sum_le) hqv_mom_bd
  let Hsum (ω : InputSite → ℝ) : ℝ := ∑ k ∈ Finset.range (d.1 + 1), q_h k ω * |Shat ω k 0|
  let Vsum (ω : InputSite → ℝ) : ℝ := ∑ l ∈ Finset.range (d.2 + 1), q_v l ω * |Shat ω 0 l|
  have hHsum_sq : (fun ω => (Hsum ω) ^ 2) =
      fun ω => (∑ k ∈ Finset.range (d.1 + 1), q_h k ω * |∑ i ∈ Finset.range k, ξ_h i ω|) ^ 2 := by
    funext ω; congr 1; exact Finset.sum_congr rfl fun k _ => by rw [hShat_h_eq]
  have hVsum_sq : (fun ω => (Vsum ω) ^ 2) =
      fun ω => (∑ l ∈ Finset.range (d.2 + 1), q_v l ω * |∑ j ∈ Finset.range l, ξ_v j ω|) ^ 2 := by
    funext ω; congr 1; exact Finset.sum_congr rfl fun l _ => by rw [hShat_v_eq]
  dsimp only at hwalk_h_int hwalk_h_bd hwalk_v_int hwalk_v_bd
  rw [← hHsum_sq] at hwalk_h_int hwalk_h_bd
  rw [← hVsum_sq] at hwalk_v_int hwalk_v_bd
  have herrS_abs_le (ω : InputSite → ℝ) : |errS ω| ≤ |Shat ω d.1 d.2| + (Hsum ω + Vsum ω) := by
    have h1 : |∫ π, Shat ω π.exit.1 π.exit.2 ∂D.cutPathMeasure hD s z₀ ω d.1 d.2| ≤
        ∫ π, |Shat ω π.exit.1 π.exit.2| ∂D.cutPathMeasure hD s z₀ ω d.1 d.2 :=
      abs_integral_le_integral_abs
    have h2 : (∫ π, |Shat ω π.exit.1 π.exit.2| ∂D.cutPathMeasure hD s z₀ ω d.1 d.2) ≤ Hsum ω + Vsum ω := by
      have hrhs : Hsum ω + Vsum ω =
          ∫ π, ((∑ k ∈ Finset.range (d.1 + 1),
              (({q : UpRightPath d.1 d.2 | q.exit = (k, 0)}).indicator
                (fun _ : UpRightPath d.1 d.2 => (1 : ℝ)) π) * |Shat ω k 0|) +
            (∑ l ∈ Finset.range (d.2 + 1),
              (({q : UpRightPath d.1 d.2 | q.exit = (0, l)}).indicator
                (fun _ : UpRightPath d.1 d.2 => (1 : ℝ)) π) * |Shat ω 0 l|))
            ∂D.cutPathMeasure hD s z₀ ω d.1 d.2 := by
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_finsetSum _ fun _ _ => Integrable.of_finite,
          integral_finsetSum _ fun _ _ => Integrable.of_finite]
        congr 1 <;> refine Finset.sum_congr rfl fun m _ => ?_ <;>
          (rw [integral_mul_const]; exact congrArg (· * _) (integral_indicator_one MeasurableSet.of_discrete).symm)
      rw [hrhs]
      refine integral_mono Integrable.of_finite Integrable.of_finite fun π => ?_
      have hnn1 : 0 ≤ ∑ k ∈ Finset.range (d.1 + 1),
          (({q : UpRightPath d.1 d.2 | q.exit = (k, 0)}).indicator
            (fun _ : UpRightPath d.1 d.2 => (1 : ℝ)) π) * |Shat ω k 0| :=
        Finset.sum_nonneg fun k _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (abs_nonneg _)
      have hnn2 : 0 ≤ ∑ l ∈ Finset.range (d.2 + 1),
          (({q : UpRightPath d.1 d.2 | q.exit = (0, l)}).indicator
            (fun _ : UpRightPath d.1 d.2 => (1 : ℝ)) π) * |Shat ω 0 l| :=
        Finset.sum_nonneg fun l _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (abs_nonneg _)
      rcases π.exit_on_axes with ⟨hk, hz⟩ | ⟨hz, hl⟩
      · have hsingle := Finset.single_le_sum
          (f := fun k => (({q : UpRightPath d.1 d.2 | q.exit = (k, 0)}).indicator
            (fun _ : UpRightPath d.1 d.2 => (1 : ℝ)) π) * |Shat ω k 0|)
          (fun k _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (abs_nonneg _))
          (Finset.mem_range.mpr (by omega : π.exit.1 < d.1 + 1))
        have hmem : π ∈ {q : UpRightPath d.1 d.2 | q.exit = (π.exit.1, 0)} := Prod.ext rfl hz
        have hterm : |Shat ω π.exit.1 π.exit.2| ≤ ∑ k ∈ Finset.range (d.1 + 1),
            (({q : UpRightPath d.1 d.2 | q.exit = (k, 0)}).indicator
              (fun _ : UpRightPath d.1 d.2 => (1 : ℝ)) π) * |Shat ω k 0| := by
          simpa [Set.indicator_of_mem hmem, hz] using hsingle
        linarith
      · have hsingle := Finset.single_le_sum
          (f := fun l => (({q : UpRightPath d.1 d.2 | q.exit = (0, l)}).indicator
            (fun _ : UpRightPath d.1 d.2 => (1 : ℝ)) π) * |Shat ω 0 l|)
          (fun l _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (abs_nonneg _))
          (Finset.mem_range.mpr (by omega : π.exit.2 < d.2 + 1))
        have hmem : π ∈ {q : UpRightPath d.1 d.2 | q.exit = (0, π.exit.2)} := Prod.ext hz rfl
        have hterm : |Shat ω π.exit.1 π.exit.2| ≤ ∑ l ∈ Finset.range (d.2 + 1),
            (({q : UpRightPath d.1 d.2 | q.exit = (0, l)}).indicator
              (fun _ : UpRightPath d.1 d.2 => (1 : ℝ)) π) * |Shat ω 0 l| := by
          simpa [Set.indicator_of_mem hmem, hz] using hsingle
        linarith
    have htri := abs_sub (Shat ω d.1 d.2) (∫ π, Shat ω π.exit.1 π.exit.2 ∂D.cutPathMeasure hD s z₀ ω d.1 d.2)
    linarith
  have herrS_sq_le (ω : InputSite → ℝ) :
      (|errS ω|) ^ 2 ≤ (3 * (Shat ω d.1 d.2) ^ 2 + 3 * (Hsum ω) ^ 2) + 3 * (Vsum ω) ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (herrS_abs_le ω) 2
    have h2 : (|Shat ω d.1 d.2| + (Hsum ω + Vsum ω)) ^ 2 ≤
        (3 * (|Shat ω d.1 d.2|) ^ 2 + 3 * (Hsum ω) ^ 2) + 3 * (Vsum ω) ^ 2 := by
      nlinarith [sq_nonneg (|Shat ω d.1 d.2| - Hsum ω), sq_nonneg (|Shat ω d.1 d.2| - Vsum ω),
        sq_nonneg (Hsum ω - Vsum ω)]
    rw [sq_abs] at h2
    exact h1.trans h2
  have herrS_meas : Measurable (fun ω => |errS ω|) := by
    have hq_eq : (fun ω => ∫ π, Shat ω π.exit.1 π.exit.2 ∂D.cutPathMeasure hD s z₀ ω d.1 d.2) =
        fun ω => ∑ π : UpRightPath d.1 d.2,
          (D.cutPathMeasure hD s z₀ ω d.1 d.2).real {π} * Shat ω π.exit.1 π.exit.2 := by
      funext ω
      have hpt (q : UpRightPath d.1 d.2) :
          Shat ω q.exit.1 q.exit.2 =
          ∑ π : UpRightPath d.1 d.2,
            (({π} : Set (UpRightPath d.1 d.2)).indicator
              (fun _ : UpRightPath d.1 d.2 => (1 : ℝ)) q) * Shat ω π.exit.1 π.exit.2 := by
        rw [Finset.sum_eq_single q]
        · simp
        · intro π _ hne
          have hnot : q ∉ ({π} : Set (UpRightPath d.1 d.2)) := by simp [hne.symm]
          simp [Set.indicator_of_notMem hnot]
        · intro h; exact absurd (Finset.mem_univ q) h
      rw [show (fun q : UpRightPath d.1 d.2 => Shat ω q.exit.1 q.exit.2) =
          fun q => ∑ π : UpRightPath d.1 d.2,
            (({π} : Set (UpRightPath d.1 d.2)).indicator
              (fun _ : UpRightPath d.1 d.2 => (1 : ℝ)) q) * Shat ω π.exit.1 π.exit.2 from funext hpt]
      rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [integral_mul_const]
      exact congrArg (· * _) (integral_indicator_one MeasurableSet.of_discrete)
    have hShat_meas : ∀ a b : ℕ, Measurable (fun ω => Shat ω a b) := fun a b =>
      ((D.measurable_coupledHeight s (-s) a b).comp (measurable_cutUniformEnv z₀)).sub measurable_const
    have hq_meas : Measurable (fun ω => ∫ π, Shat ω π.exit.1 π.exit.2 ∂D.cutPathMeasure hD s z₀ ω d.1 d.2) := by
      rw [hq_eq]
      exact Finset.measurable_sum _ fun π _ =>
        (D.measurable_cutPathMeasure_real hD s z₀ d.1 d.2 _).mul (hShat_meas π.exit.1 π.exit.2)
    exact continuous_abs.measurable.comp ((hShat_meas d.1 d.2).sub hq_meas)
  have h12_int : Integrable (fun ω => 3 * (Shat ω d.1 d.2) ^ 2 + 3 * (Hsum ω) ^ 2) uniformInputMeasure :=
    (hShat_d_mem2.integrable_sq.const_mul 3).add (hwalk_h_int.const_mul 3)
  have herrS_rhs_int : Integrable (fun ω => (3 * (Shat ω d.1 d.2) ^ 2 + 3 * (Hsum ω) ^ 2) + 3 * (Vsum ω) ^ 2)
      uniformInputMeasure :=
    h12_int.add (hwalk_v_int.const_mul 3)
  have herrS_sq_int : Integrable (fun ω => (|errS ω|) ^ 2) uniformInputMeasure :=
    herrS_rhs_int.mono' (herrS_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact herrS_sq_le ω)
  have herrS_mem2 : MemLp (fun ω => |errS ω|) 2 uniformInputMeasure :=
    (memLp_two_iff_integrable_sq herrS_meas.aestronglyMeasurable).mpr herrS_sq_int
  let C_walk : ℝ := 2 * Real.sqrt M4 + 16 * Real.sqrt (C_stat * M4)
  let C_S : ℝ := 3 * (C_stat + 2 * C_walk)
  have hC_S_nn : 0 ≤ C_S := by dsimp [C_S, C_walk]; positivity
  have herrS_sq_bd : (∫ ω, (|errS ω|) ^ 2 ∂uniformInputMeasure) ≤ C_S * L ^ (2 / 3 : ℝ) := by
    calc
      (∫ ω, (|errS ω|) ^ 2 ∂uniformInputMeasure)
          ≤ ∫ ω, ((3 * (Shat ω d.1 d.2) ^ 2 + 3 * (Hsum ω) ^ 2) + 3 * (Vsum ω) ^ 2) ∂uniformInputMeasure :=
            integral_mono herrS_sq_int herrS_rhs_int herrS_sq_le
      _ = 3 * (∫ ω, (Shat ω d.1 d.2) ^ 2 ∂uniformInputMeasure) +
            3 * (∫ ω, (Hsum ω) ^ 2 ∂uniformInputMeasure) +
            3 * (∫ ω, (Vsum ω) ^ 2 ∂uniformInputMeasure) := by
            rw [integral_add h12_int (hwalk_v_int.const_mul 3),
              integral_add (hShat_d_mem2.integrable_sq.const_mul 3) (hwalk_h_int.const_mul 3),
              integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ 3 * (C_stat * L ^ (2 / 3 : ℝ)) + 3 * (C_walk * L ^ (2 / 3 : ℝ)) +
            3 * (C_walk * L ^ (2 / 3 : ℝ)) := by linarith
      _ = C_S * L ^ (2 / 3 : ℝ) := by dsimp [C_S]; ring
  have hL13_sq : (L ^ (1 / 3 : ℝ)) ^ 2 = L ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  refine ⟨herrS_mem2, (Real.sqrt_le_sqrt herrS_sq_bd).trans_eq ?_⟩
  rw [Real.sqrt_mul hC_S_nn, ← hL13_sq, Real.sqrt_sq (Real.rpow_nonneg hL_pos.le _)]

/-! ### 5. Deficit recursion decomposition via `bf:lem:cut` and joint independence -/

private theorem cut_deficit_decomposition
    (hC : D.ConvexOnGaps) (hBI : D.BoundaryIntegrable)
    (z : ℕ × ℕ) (hs : cutTilt (μ := μ) (ν := ν) z ∈ stationaryTiltDomain μ ν)
    (hps_mem_all : ∀ a b : ℕ, MemLp (fun ω => D.pointSourceHeight ω a b) 2 uniformInputMeasure)
    (herrS_mem2 : MemLp (fun ω =>
      |(D.cutHeight (cutTilt (μ := μ) (ν := ν) z) (halfFloor z) ω (halfCeil z).1 (halfCeil z).2 -
          shapeLinear μ ν (cutTilt (μ := μ) (ν := ν) z) (((halfCeil z).1 : ℝ), ((halfCeil z).2 : ℝ))) -
        ∫ π, (D.cutHeight (cutTilt (μ := μ) (ν := ν) z) (halfFloor z) ω π.exit.1 π.exit.2 -
          shapeLinear μ ν (cutTilt (μ := μ) (ν := ν) z) ((π.exit.1 : ℝ), (π.exit.2 : ℝ)))
          ∂D.cutPathMeasure hC.monotoneOnGaps (cutTilt (μ := μ) (ν := ν) z) (halfFloor z) ω
            (halfCeil z).1 (halfCeil z).2|) 2 uniformInputMeasure) :
    let hD := hC.monotoneOnGaps
    let s := cutTilt (μ := μ) (ν := ν) z
    let z₀ := halfFloor z
    let d := halfCeil z
    let errS := fun (ω : InputSite → ℝ) =>
      (D.cutHeight s z₀ ω d.1 d.2 - shapeLinear μ ν s ((d.1 : ℝ), (d.2 : ℝ))) -
        ∫ π, (D.cutHeight s z₀ ω π.exit.1 π.exit.2 -
          shapeLinear μ ν s ((π.exit.1 : ℝ), (π.exit.2 : ℝ)))
          ∂D.cutPathMeasure hD s z₀ ω d.1 d.2
    D.pointSourceDeficit z ≤
      Real.sqrt (∑ w ∈ exitTargets z, D.cutKernel hD z w * (D.pointSourceDeficit w) ^ 2) +
        Real.sqrt (∑ w ∈ exitTargets z, D.cutKernel hD z w *
          (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - shapeFunction μ ν ((w.1 : ℝ), (w.2 : ℝ))) ^ 2) +
        Real.sqrt (∫ ω, (|errS ω|) ^ 2 ∂uniformInputMeasure) := by
  intro hD s z₀ d errS
  have hz0_add_d1 : z₀.1 + d.1 = z.1 := Nat.add_sub_of_le (Nat.div_le_self z.1 2)
  have hz0_add_d2 : z₀.2 + d.2 = z.2 := Nat.add_sub_of_le (Nat.div_le_self z.2 2)
  let Afun (ω : InputSite → ℝ) : ℝ :=
    ∫ π, max (shapeLinear μ ν s (((z₀.1 + π.exit.1 : ℕ) : ℝ), ((z₀.2 + π.exit.2 : ℕ) : ℝ)) -
      D.pointSourceHeight ω (z₀.1 + π.exit.1) (z₀.2 + π.exit.2)) 0
      ∂D.cutPathMeasure hD s z₀ ω d.1 d.2
  have hAfun_eq (ω : InputSite → ℝ) :
      Afun ω = ∑ w ∈ exitTargets z,
        (D.cutPathMeasure hD s z₀ ω d.1 d.2).real {π | (z₀.1 + π.exit.1, z₀.2 + π.exit.2) = w} *
          max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) 0 :=
    D.quenched_integral_eq_sum_exitTargets hD s z ω
      (fun w => max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) 0)
  have hAfun_mem2 : MemLp Afun 2 uniformInputMeasure := by
    have heq : Afun = fun ω => ∑ w ∈ exitTargets z,
        (D.cutPathMeasure hD s z₀ ω d.1 d.2).real {π | (z₀.1 + π.exit.1, z₀.2 + π.exit.2) = w} *
          max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) 0 :=
      funext hAfun_eq
    rw [heq]
    refine memLp_finsetSum _ fun w _ => ?_
    have hmax_mem : MemLp (fun ω => max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) -
        D.pointSourceHeight ω w.1 w.2) 0) 2 uniformInputMeasure :=
      ((memLp_const (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)))).sub (hps_mem_all w.1 w.2)).pos_part
    refine hmax_mem.mono' ((D.measurable_cutPathMeasure_real hD s z₀ d.1 d.2 _).aestronglyMeasurable.mul
      hmax_mem.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
      Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact mul_le_of_le_one_left (le_max_right _ _)
      (probMeasureReal_le_one (D.cutPathMeasure hD s z₀ ω d.1 d.2) _)
  have hcut_pt : ∀ᵐ ω ∂uniformInputMeasure,
      max (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) - D.pointSourceHeight ω z.1 z.2) 0 ≤
        Afun ω + |errS ω| := by
    filter_upwards [D.ae_pointSource_cut_inequality hC hBI hs] with ω hcut_all
    have hcut := hcut_all z₀ d.1 d.2
    rw [hz0_add_d1, hz0_add_d2] at hcut
    have hshape_le : shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) ≤
        shapeLinear μ ν s ((z.1 : ℝ), (z.2 : ℝ)) :=
      D.shapeFunction_le_shapeLinear hD hBI hs (Nat.cast_nonneg z.1) (Nat.cast_nonneg z.2)
    have hlin_id (π : UpRightPath d.1 d.2) :
        shapeLinear μ ν s ((z.1 : ℝ), (z.2 : ℝ)) -
          shapeLinear μ ν s (((z₀.1 + π.exit.1 : ℕ) : ℝ), ((z₀.2 + π.exit.2 : ℕ) : ℝ)) =
        shapeLinear μ ν s ((d.1 : ℝ), (d.2 : ℝ)) -
          shapeLinear μ ν s ((π.exit.1 : ℝ), (π.exit.2 : ℝ)) := by
      have hz1_r : (z.1 : ℝ) = (z₀.1 : ℝ) + (d.1 : ℝ) := by exact_mod_cast hz0_add_d1.symm
      have hz2_r : (z.2 : ℝ) = (z₀.2 : ℝ) + (d.2 : ℝ) := by exact_mod_cast hz0_add_d2.symm
      unfold shapeLinear; push_cast; rw [hz1_r, hz2_r]; ring
    have hid_int :
        (∫ π, (shapeLinear μ ν s (((z₀.1 + π.exit.1 : ℕ) : ℝ), ((z₀.2 + π.exit.2 : ℕ) : ℝ)) -
            D.pointSourceHeight ω (z₀.1 + π.exit.1) (z₀.2 + π.exit.2))
          ∂D.cutPathMeasure hD s z₀ ω d.1 d.2) - errS ω =
        shapeLinear μ ν s ((z.1 : ℝ), (z.2 : ℝ)) - D.cutHeight s z₀ ω d.1 d.2 -
          ∫ π, (D.pointSourceHeight ω (z₀.1 + π.exit.1) (z₀.2 + π.exit.2) -
            D.cutHeight s z₀ ω π.exit.1 π.exit.2) ∂D.cutPathMeasure hD s z₀ ω d.1 d.2 := by
      dsimp only [errS]
      have hconst : shapeLinear μ ν s ((z.1 : ℝ), (z.2 : ℝ)) - shapeLinear μ ν s ((d.1 : ℝ), (d.2 : ℝ)) =
          ∫ _π, (shapeLinear μ ν s ((z.1 : ℝ), (z.2 : ℝ)) - shapeLinear μ ν s ((d.1 : ℝ), (d.2 : ℝ)))
            ∂D.cutPathMeasure hD s z₀ ω d.1 d.2 := by
        rw [integral_const, probReal_univ, one_smul]
      have hcomb :
          (∫ π, (shapeLinear μ ν s (((z₀.1 + π.exit.1 : ℕ) : ℝ), ((z₀.2 + π.exit.2 : ℕ) : ℝ)) -
              D.pointSourceHeight ω (z₀.1 + π.exit.1) (z₀.2 + π.exit.2))
            ∂D.cutPathMeasure hD s z₀ ω d.1 d.2) +
          (∫ π, (D.cutHeight s z₀ ω π.exit.1 π.exit.2 -
              shapeLinear μ ν s ((π.exit.1 : ℝ), (π.exit.2 : ℝ)))
            ∂D.cutPathMeasure hD s z₀ ω d.1 d.2) =
          (∫ _π, (shapeLinear μ ν s ((z.1 : ℝ), (z.2 : ℝ)) - shapeLinear μ ν s ((d.1 : ℝ), (d.2 : ℝ)))
            ∂D.cutPathMeasure hD s z₀ ω d.1 d.2) -
          (∫ π, (D.pointSourceHeight ω (z₀.1 + π.exit.1) (z₀.2 + π.exit.2) -
              D.cutHeight s z₀ ω π.exit.1 π.exit.2)
            ∂D.cutPathMeasure hD s z₀ ω d.1 d.2) := by
        rw [← integral_add Integrable.of_finite Integrable.of_finite,
          ← integral_sub Integrable.of_finite Integrable.of_finite]
        refine integral_congr_ae (ae_of_all _ fun π => ?_)
        linarith [hlin_id π]
      linarith [hconst, hcomb]
    have hint_le_A :
        (∫ π, (shapeLinear μ ν s (((z₀.1 + π.exit.1 : ℕ) : ℝ), ((z₀.2 + π.exit.2 : ℕ) : ℝ)) -
            D.pointSourceHeight ω (z₀.1 + π.exit.1) (z₀.2 + π.exit.2))
          ∂D.cutPathMeasure hD s z₀ ω d.1 d.2) ≤ Afun ω :=
      integral_mono Integrable.of_finite Integrable.of_finite fun π => le_max_left _ _
    have hA_nn : 0 ≤ Afun ω := integral_nonneg fun _ => le_max_right _ _
    exact max_le (by linarith [hcut, hshape_le, hid_int, hint_le_A, neg_le_abs (errS ω)])
      (add_nonneg hA_nn (abs_nonneg _))
  have hdef_z_le : D.pointSourceDeficit z ≤
      Real.sqrt (∫ ω, (Afun ω) ^ 2 ∂uniformInputMeasure) +
        Real.sqrt (∫ ω, (|errS ω|) ^ 2 ∂uniformInputMeasure) := by
    have hdef_mem : MemLp (fun ω => max (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) -
        D.pointSourceHeight ω z.1 z.2) 0) 2 uniformInputMeasure :=
      ((memLp_const _).sub (hps_mem_all z.1 z.2)).pos_part
    have hsq_le : (∫ ω, (max (shapeFunction μ ν ((z.1 : ℝ), (z.2 : ℝ)) -
          D.pointSourceHeight ω z.1 z.2) 0) ^ 2 ∂uniformInputMeasure) ≤
        ∫ ω, (Afun ω + |errS ω|) ^ 2 ∂uniformInputMeasure := by
      refine integral_mono_ae hdef_mem.integrable_sq (hAfun_mem2.add herrS_mem2).integrable_sq ?_
      filter_upwards [hcut_pt] with ω hω
      exact pow_le_pow_left₀ (le_max_right _ _) hω 2
    exact (Real.sqrt_le_sqrt hsq_le).trans (sqrt_integral_add_sq_le hAfun_mem2 herrS_mem2)
  have hAfun_sq_pt (ω : InputSite → ℝ) :
      (Afun ω) ^ 2 ≤ ∑ w ∈ exitTargets z,
        (D.cutPathMeasure hD s z₀ ω d.1 d.2).real {π | (z₀.1 + π.exit.1, z₀.2 + π.exit.2) = w} *
          (max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) 0) ^ 2 := by
    rw [hAfun_eq ω]
    let p : ℕ × ℕ → ℝ := fun w =>
      (D.cutPathMeasure hD s z₀ ω d.1 d.2).real {π | (z₀.1 + π.exit.1, z₀.2 + π.exit.2) = w}
    let g : ℕ × ℕ → ℝ := fun w =>
      max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) 0
    have hp_nn : ∀ w ∈ exitTargets z, 0 ≤ p w := fun _ _ => measureReal_nonneg
    have hp_sum : (∑ w ∈ exitTargets z, p w) = 1 :=
      D.sum_cutPathMeasure_exitTargets_eq_one hD s z ω
    have hrew : (∑ w ∈ exitTargets z, p w * g w) =
        ∑ w ∈ exitTargets z, Real.sqrt (p w) * (Real.sqrt (p w) * g w) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hp_nn w hw)]
    change (∑ w ∈ exitTargets z, p w * g w) ^ 2 ≤ ∑ w ∈ exitTargets z, p w * (g w) ^ 2
    rw [hrew]
    calc
      (∑ w ∈ exitTargets z, Real.sqrt (p w) * (Real.sqrt (p w) * g w)) ^ 2
          ≤ (∑ w ∈ exitTargets z, (Real.sqrt (p w)) ^ 2) *
              (∑ w ∈ exitTargets z, (Real.sqrt (p w) * g w) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ w ∈ exitTargets z, p w) * (∑ w ∈ exitTargets z, p w * (g w) ^ 2) := by
            congr 1
            · exact Finset.sum_congr rfl fun w hw => Real.sq_sqrt (hp_nn w hw)
            · exact Finset.sum_congr rfl fun w hw => by rw [mul_pow, Real.sq_sqrt (hp_nn w hw)]
      _ = ∑ w ∈ exitTargets z, p w * (g w) ^ 2 := by rw [hp_sum, one_mul]
  have hterm_int (w : ℕ × ℕ) :
      Integrable (fun ω =>
        (D.cutPathMeasure hD s z₀ ω d.1 d.2).real {π | (z₀.1 + π.exit.1, z₀.2 + π.exit.2) = w} *
          (max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) 0) ^ 2)
        uniformInputMeasure := by
    have hmax_mem : MemLp (fun ω => max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) -
        D.pointSourceHeight ω w.1 w.2) 0) 2 uniformInputMeasure :=
      ((memLp_const _).sub (hps_mem_all w.1 w.2)).pos_part
    refine hmax_mem.integrable_sq.bdd_mul
      (D.measurable_cutPathMeasure_real hD s z₀ d.1 d.2 _).aestronglyMeasurable (c := 1)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact probMeasureReal_le_one _ _
  have hterm_factor : ∀ w ∈ exitTargets z,
      (∫ ω, (D.cutPathMeasure hD s z₀ ω d.1 d.2).real {π | (z₀.1 + π.exit.1, z₀.2 + π.exit.2) = w} *
          (max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) 0) ^ 2
          ∂uniformInputMeasure) =
        D.cutKernel hD z w *
          (∫ ω, (max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) 0) ^ 2
            ∂uniformInputMeasure) := by
    intro w hw
    have hw_axes : (w.1 = z₀.1 ∧ z₀.2 ≤ w.2) ∨ (w.2 = z₀.2 ∧ z₀.1 ≤ w.1) := by
      unfold exitTargets at hw; rw [Finset.mem_union] at hw
      rcases hw with hw1 | hw2
      · rw [Finset.mem_image] at hw1; rcases hw1 with ⟨k, _, rfl⟩; exact Or.inr ⟨rfl, by dsimp [z₀]; omega⟩
      · rw [Finset.mem_image] at hw2; rcases hw2 with ⟨l, _, rfl⟩; exact Or.inl ⟨rfl, by dsimp [z₀]; omega⟩
    let e : ℕ × ℕ := (w.1 - z₀.1, w.2 - z₀.2)
    have he_add : (z₀.1 + e.1, z₀.2 + e.2) = w := by
      rcases hw_axes with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> exact Prod.ext (by dsimp [e]; omega) (by dsimp [e]; omega)
    have he_axes : e.1 = 0 ∨ e.2 = 0 := by
      rcases hw_axes with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl (by dsimp [e]; omega)
      · exact Or.inr (by dsimp [e]; omega)
    have hset_eq : {π : UpRightPath d.1 d.2 | (z₀.1 + π.exit.1, z₀.2 + π.exit.2) = w} =
        {π : UpRightPath d.1 d.2 | π.exit = e} := by
      ext π; simp only [Set.mem_ofPred_eq]; constructor
      · intro h
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        exact Prod.ext (by dsimp [e]; omega) (by dsimp [e]; omega)
      · intro h; rw [h]; exact he_add
    have hind_sq : IndepFun
        (fun ω => (D.cutPathMeasure hD s z₀ ω d.1 d.2).real {π | π.exit = e})
        (fun ω => (max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) -
          D.pointSourceHeight ω (z₀.1 + e.1) (z₀.2 + e.2)) 0) ^ 2)
        uniformInputMeasure :=
      (D.indepFun_cutPathMeasure_exit_pointSourceHeight hD s z₀ d.1 d.2 he_axes).comp measurable_id
        (((continuous_const.sub continuous_id).max continuous_const).pow 2).measurable
    have hmeas1 : AEStronglyMeasurable
        (fun ω => (D.cutPathMeasure hD s z₀ ω d.1 d.2).real {π | π.exit = e}) uniformInputMeasure :=
      (D.measurable_cutPathMeasure_real hD s z₀ d.1 d.2 _).aestronglyMeasurable
    have hmeas2 : AEStronglyMeasurable
        (fun ω => (max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) -
          D.pointSourceHeight ω (z₀.1 + e.1) (z₀.2 + e.2)) 0) ^ 2) uniformInputMeasure :=
      ((((continuous_const.sub continuous_id).max continuous_const).pow 2).measurable.comp
        (D.measurable_pointSourceHeight hD _ _)).aestronglyMeasurable
    have hfac := hind_sq.integral_fun_mul_eq_mul_integral hmeas1 hmeas2
    have hw1 : z₀.1 + e.1 = w.1 := congrArg Prod.fst he_add
    have hw2 : z₀.2 + e.2 = w.2 := congrArg Prod.snd he_add
    have hfac' :
        (∫ ω, (D.cutPathMeasure hD s z₀ ω d.1 d.2).real {π | (z₀.1 + π.exit.1, z₀.2 + π.exit.2) = w} *
            (max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) 0) ^ 2
            ∂uniformInputMeasure) =
          (∫ ω, (D.cutPathMeasure hD s z₀ ω d.1 d.2).real {π | (z₀.1 + π.exit.1, z₀.2 + π.exit.2) = w}
            ∂uniformInputMeasure) *
          (∫ ω, (max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) 0) ^ 2
            ∂uniformInputMeasure) := by
      simpa only [hset_eq, hw1, hw2] using hfac
    exact hfac'
  have hterm_split : ∀ w ∈ exitTargets z,
      (∫ ω, (max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) 0) ^ 2
          ∂uniformInputMeasure) ≤
        (D.pointSourceDeficit w +
          (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - shapeFunction μ ν ((w.1 : ℝ), (w.2 : ℝ)))) ^ 2 := by
    intro w _
    let f1 := fun ω => max (shapeFunction μ ν ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) 0
    let c_w : ℝ := shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - shapeFunction μ ν ((w.1 : ℝ), (w.2 : ℝ))
    have hc_nn : 0 ≤ c_w := sub_nonneg.mpr (D.shapeFunction_le_shapeLinear hD hBI hs
      (Nat.cast_nonneg w.1) (Nat.cast_nonneg w.2))
    have hf1_mem : MemLp f1 2 uniformInputMeasure :=
      ((memLp_const _).sub (hps_mem_all w.1 w.2)).pos_part
    have hpt (ω : InputSite → ℝ) :
        max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) 0 ≤ f1 ω + c_w := by
      have h1 : shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2 =
          (shapeFunction μ ν ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) + c_w := by
        dsimp [c_w]; ring
      rw [h1]
      exact max_le (by linarith [le_max_left (shapeFunction μ ν ((w.1 : ℝ), (w.2 : ℝ)) -
        D.pointSourceHeight ω w.1 w.2) 0]) (add_nonneg (le_max_right _ _) hc_nn)
    have hmax_mem : MemLp (fun ω => max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) -
        D.pointSourceHeight ω w.1 w.2) 0) 2 uniformInputMeasure :=
      ((memLp_const _).sub (hps_mem_all w.1 w.2)).pos_part
    have hsq_le : (∫ ω, (max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) -
          D.pointSourceHeight ω w.1 w.2) 0) ^ 2 ∂uniformInputMeasure) ≤
        ∫ ω, (f1 ω + c_w) ^ 2 ∂uniformInputMeasure :=
      integral_mono hmax_mem.integrable_sq (hf1_mem.add (memLp_const c_w)).integrable_sq
        fun ω => pow_le_pow_left₀ (le_max_right _ _) (hpt ω) 2
    have hmink := sqrt_integral_add_sq_le hf1_mem (memLp_const c_w)
    have hconst_sqrt : Real.sqrt (∫ _ω, c_w ^ 2 ∂uniformInputMeasure) = c_w := by
      rw [integral_const, probReal_univ, one_smul, Real.sqrt_sq hc_nn]
    rw [hconst_sqrt] at hmink
    have hsqrt_le : Real.sqrt (∫ ω, (max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) -
          D.pointSourceHeight ω w.1 w.2) 0) ^ 2 ∂uniformInputMeasure) ≤
        D.pointSourceDeficit w + c_w :=
      (Real.sqrt_le_sqrt hsq_le).trans hmink
    have hnn_int : 0 ≤ ∫ ω, (max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) -
        D.pointSourceHeight ω w.1 w.2) 0) ^ 2 ∂uniformInputMeasure := integral_nonneg fun _ => sq_nonneg _
    rw [← Real.sq_sqrt hnn_int]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have hAfun_sqrt_le :
      Real.sqrt (∫ ω, (Afun ω) ^ 2 ∂uniformInputMeasure) ≤
        Real.sqrt (∑ w ∈ exitTargets z, D.cutKernel hD z w * (D.pointSourceDeficit w) ^ 2) +
          Real.sqrt (∑ w ∈ exitTargets z, D.cutKernel hD z w *
            (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - shapeFunction μ ν ((w.1 : ℝ), (w.2 : ℝ))) ^ 2) := by
    have h1 : (∫ ω, (Afun ω) ^ 2 ∂uniformInputMeasure) ≤
        ∑ w ∈ exitTargets z, D.cutKernel hD z w *
          (D.pointSourceDeficit w +
            (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - shapeFunction μ ν ((w.1 : ℝ), (w.2 : ℝ)))) ^ 2 := by
      calc
        (∫ ω, (Afun ω) ^ 2 ∂uniformInputMeasure)
            ≤ ∫ ω, ∑ w ∈ exitTargets z,
                (D.cutPathMeasure hD s z₀ ω d.1 d.2).real {π | (z₀.1 + π.exit.1, z₀.2 + π.exit.2) = w} *
                  (max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) 0) ^ 2
                ∂uniformInputMeasure :=
              integral_mono hAfun_mem2.integrable_sq (integrable_finsetSum _ fun w _ => hterm_int w) hAfun_sq_pt
        _ = ∑ w ∈ exitTargets z,
              ∫ ω, (D.cutPathMeasure hD s z₀ ω d.1 d.2).real {π | (z₀.1 + π.exit.1, z₀.2 + π.exit.2) = w} *
                (max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) 0) ^ 2
                ∂uniformInputMeasure :=
              integral_finsetSum _ fun w _ => hterm_int w
        _ = ∑ w ∈ exitTargets z, D.cutKernel hD z w *
              (∫ ω, (max (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - D.pointSourceHeight ω w.1 w.2) 0) ^ 2
                ∂uniformInputMeasure) :=
              Finset.sum_congr rfl fun w hw => hterm_factor w hw
        _ ≤ ∑ w ∈ exitTargets z, D.cutKernel hD z w *
              (D.pointSourceDeficit w +
                (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - shapeFunction μ ν ((w.1 : ℝ), (w.2 : ℝ)))) ^ 2 :=
              Finset.sum_le_sum fun w hw =>
                mul_le_mul_of_nonneg_left (hterm_split w hw) (D.cutKernel_nonneg hD z w)
    exact (Real.sqrt_le_sqrt h1).trans
      (sqrt_finset_sum_weighted_add_sq_le _ _ _ _ fun w _ => D.cutKernel_nonneg hD z w)
  linarith

private theorem cut_kernel_moment_bound (hD : D.MonotoneOnGaps) (z : ℕ × ℕ)
    (φ : ℕ × ℕ → ℝ) {c r B : ℝ} (hc : 0 ≤ c)
    (hpt : ∀ π : UpRightPath (halfCeil z).1 (halfCeil z).2,
      φ ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2) ≤
        c * ((((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4) + r))
    (hexit4_int : Integrable (fun ω => ∫ π, (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4)
        ∂D.cutPathMeasure hD (cutTilt (μ := μ) (ν := ν) z) (halfFloor z) ω (halfCeil z).1 (halfCeil z).2)
      uniformInputMeasure)
    (hexit4_bd : (∫ ω, ∫ π, (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4)
        ∂D.cutPathMeasure hD (cutTilt (μ := μ) (ν := ν) z) (halfFloor z) ω (halfCeil z).1 (halfCeil z).2
        ∂uniformInputMeasure) ≤ B) :
    (∑ w ∈ exitTargets z, D.cutKernel hD z w * φ w) ≤ c * (B + r) := by
  let s := cutTilt (μ := μ) (ν := ν) z
  have hkernel_eq : (∑ w ∈ exitTargets z, D.cutKernel hD z w * φ w) =
      ∫ ω, (∫ π, φ ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2)
        ∂D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2) ∂uniformInputMeasure := by
    have hmul : (∑ w ∈ exitTargets z, D.cutKernel hD z w * φ w) =
        ∑ w ∈ exitTargets z,
          ∫ ω, (D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2).real
              {π | ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2) = w} * φ w
            ∂uniformInputMeasure :=
      Finset.sum_congr rfl fun w _ => (integral_mul_const _ _).symm
    rw [hmul, ← integral_finsetSum _ fun w _ =>
      (D.integrable_cutPathMeasure_real hD s (halfFloor z) (halfCeil z).1 (halfCeil z).2 _).mul_const _]
    exact integral_congr_ae (ae_of_all _ fun ω => (D.quenched_integral_eq_sum_exitTargets hD s z ω φ).symm)
  rw [hkernel_eq]
  have hpt_ω (ω : InputSite → ℝ) :
      (∫ π, φ ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2)
        ∂D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2) ≤
      c * ((∫ π, (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4)
        ∂D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2) + r) := by
    calc
      (∫ π, φ ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2)
          ∂D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2)
          ≤ ∫ π, c * ((((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4) + r)
              ∂D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2 :=
            integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = c * ((∫ π, (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4)
            ∂D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2) + r) := by
            rw [integral_const_mul, integral_add Integrable.of_finite (integrable_const _),
              integral_const, probReal_univ, one_smul]
  have hlhs_int : Integrable (fun ω =>
      ∫ π, φ ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2)
        ∂D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2) uniformInputMeasure := by
    rw [funext fun ω => D.quenched_integral_eq_sum_exitTargets hD s z ω φ]
    exact integrable_finsetSum _ fun w _ =>
      (D.integrable_cutPathMeasure_real hD s (halfFloor z) (halfCeil z).1 (halfCeil z).2 _).mul_const _
  calc
    (∫ ω, (∫ π, φ ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2)
        ∂D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2) ∂uniformInputMeasure)
        ≤ ∫ ω, c * ((∫ π, (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4)
            ∂D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2) + r)
            ∂uniformInputMeasure :=
          integral_mono hlhs_int ((hexit4_int.add (integrable_const _)).const_mul _) hpt_ω
    _ = c * ((∫ ω, ∫ π, (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4)
          ∂D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2 ∂uniformInputMeasure) + r) := by
          rw [integral_const_mul, integral_add hexit4_int (integrable_const _),
            integral_const, probReal_univ, one_smul]
    _ ≤ c * (B + r) := mul_le_mul_of_nonneg_left (by linarith only [hexit4_bd]) hc

/-! ### 6. Main recursion lemma (`bf:lem:recursion`) -/

/-- Lemma `bf:lem:recursion` (`bf:eq:chain-size`, `bf:eq:recursion`, `bf:eq:angle-moment`):
under nondegenerate laws, `(PC)`, `(BI)`, a compact subset `J₁ ⊂ 𝒥`, and a compact normalized
direction interval `K = [k_lo, k_hi] ⊆ (0, 1)` with `K ⊆ υ(int J₁)`, there exist `C > 0`,
`L_* : ℕ`, and `q₀ ∈ (0, 1)` such that for every `z ∈ ℕ × ℕ` with `0 < z.1`, `0 < z.2`,
`α(z) ∈ K`, and `L_* < z.1 + z.2`:
1. Every `w ∈ exitTargets z` (and hence every `w` with `P(z, w) > 0`) satisfies `0 < w.1`, `0 < w.2`,
   and `(z.1 + z.2 : ℝ) / 3 ≤ (w.1 + w.2 : ℝ) ≤ q₀ * (z.1 + z.2 : ℝ)`.
2. `F(z) ≤ (∑ w ∈ exitTargets z, P(z, w) * F(w)^2)^{1/2} + C * (z.1 + z.2)^{1/3}`.
3. `∑ w ∈ exitTargets z, P(z, w) * |α(w) - α(z)|^4 ≤ C * (z.1 + z.2)^{-4/3}`. -/
theorem exists_pointSource_deficit_recursion
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x)
    (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hPC : D.PolymerConvexOnGaps)
    (hBI : D.BoundaryIntegrable)
    {J₁ : Set ℝ} (hJ₁_comp : IsCompact J₁) (hJ₁_sub : J₁ ⊆ stationaryTiltDomain μ ν)
    {k_lo k_hi : ℝ} (hk_le : k_lo ≤ k_hi)
    (hk_01 : Icc k_lo k_hi ⊆ Ioo (0 : ℝ) 1)
    (hk_in : Icc k_lo k_hi ⊆ normalizedCharacteristicAngle μ ν '' interior J₁) :
    ∃ C > 0, ∃ L_star : ℕ, ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧
      ∀ z : ℕ × ℕ, 0 < z.1 → 0 < z.2 →
        normalizedAngle ((z.1 : ℝ), (z.2 : ℝ)) ∈ Icc k_lo k_hi →
        L_star < z.1 + z.2 →
        (∀ w ∈ exitTargets z, 0 < w.1 ∧ 0 < w.2 ∧
          ((z.1 + z.2 : ℕ) : ℝ) / 3 ≤ ((w.1 + w.2 : ℕ) : ℝ) ∧
          ((w.1 + w.2 : ℕ) : ℝ) ≤ q₀ * ((z.1 + z.2 : ℕ) : ℝ)) ∧
        D.pointSourceDeficit z ≤
          Real.sqrt (∑ w ∈ exitTargets z, D.cutKernel hPC.monotoneOnGaps z w *
            (D.pointSourceDeficit w) ^ 2) + C * ((z.1 + z.2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ∧
        (∑ w ∈ exitTargets z, D.cutKernel hPC.monotoneOnGaps z w *
          |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) -
            normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4) ≤
          C * ((z.1 + z.2 : ℕ) : ℝ) ^ (-4 / 3 : ℝ) := by
  let _ := hJ₁_comp
  have hAPC : D.ApproxPolymerConvexOnGaps := hPC.approxPolymerConvexOnGaps
  have hC : D.ConvexOnGaps := hPC.convexOnGaps
  have hD : D.MonotoneOnGaps := hPC.monotoneOnGaps
  -- Extract strict interior tilts `t_lo', t_hi' ∈ J₁` bracketing `K = [k_lo, k_hi]`.
  obtain ⟨t_hi, ht_hi_int, ht_hi_eq⟩ := hk_in ⟨le_rfl, hk_le⟩
  obtain ⟨t_lo, ht_lo_int, ht_lo_eq⟩ := hk_in ⟨hk_le, le_rfl⟩
  have hanti_χ := D.strictAntiOn_characteristicRatio hnμ hnν hAPC
  have hυ_anti : StrictAntiOn (normalizedCharacteristicAngle μ ν) (stationaryTiltDomain μ ν) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    have hχ1 := characteristicRatio_pos hnμ hnν hr₁
    have hχ2 := characteristicRatio_pos hnμ hnν hr₂
    have hχlt := hanti_χ hr₁ hr₂ hlt
    unfold normalizedCharacteristicAngle
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_interior t_lo ht_lo_int
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp isOpen_interior t_hi ht_hi_int
  let t_lo' : ℝ := t_lo - δ₁ / 2
  let t_hi' : ℝ := t_hi + δ₂ / 2
  have ht_lo'_mem : t_lo' ∈ J₁ := interior_subset (hball₁ (by
    rw [Metric.mem_ball, Real.dist_eq, show t_lo' - t_lo = -(δ₁ / 2) by dsimp [t_lo']; ring,
      abs_neg, abs_of_pos (by positivity)]; linarith))
  have ht_hi'_mem : t_hi' ∈ J₁ := interior_subset (hball₂ (by
    rw [Metric.mem_ball, Real.dist_eq, show t_hi' - t_hi = δ₂ / 2 by dsimp [t_hi']; ring,
      abs_of_pos (by positivity)]; linarith))
  have hυ_hi'_lt : normalizedCharacteristicAngle μ ν t_hi' < k_lo := by
    rw [← ht_hi_eq]
    exact hυ_anti (hJ₁_sub (interior_subset ht_hi_int)) (hJ₁_sub ht_hi'_mem) (by dsimp [t_hi']; linarith)
  have hυ_lo'_gt : k_hi < normalizedCharacteristicAngle μ ν t_lo' := by
    rw [← ht_lo_eq]
    exact hυ_anti (hJ₁_sub ht_lo'_mem) (hJ₁_sub (interior_subset ht_lo_int)) (by dsimp [t_lo']; linarith)
  let η_ang : ℝ := min (k_lo - normalizedCharacteristicAngle μ ν t_hi')
    (normalizedCharacteristicAngle μ ν t_lo' - k_hi)
  have hη_ang_pos : 0 < η_ang := lt_min (sub_pos.mpr hυ_hi'_lt) (sub_pos.mpr hυ_lo'_gt)
  have htle : t_lo' ≤ t_hi' := by
    by_contra h
    have hlt' := hυ_anti (hJ₁_sub ht_hi'_mem) (hJ₁_sub ht_lo'_mem) (not_le.mp h)
    linarith [hυ_hi'_lt, hυ_lo'_gt, hk_le]
  let J_eff : Set ℝ := Icc t_lo' t_hi'
  have hJ_eff_comp : IsCompact J_eff := isCompact_Icc
  have hJ_eff_sub : J_eff ⊆ stationaryTiltDomain μ ν :=
    (convex_stationaryTiltDomain μ ν).ordConnected.out (hJ₁_sub ht_lo'_mem) (hJ₁_sub ht_hi'_mem)
  -- Direction margin `a_K = min k_lo (1 - k_hi)` and contraction `q₀ = 1 - a_K / 2`.
  have hk_lo_pos : 0 < k_lo := (hk_01 ⟨le_rfl, hk_le⟩).1
  have hk_hi_lt1 : k_hi < 1 := (hk_01 ⟨hk_le, le_rfl⟩).2
  let a_K : ℝ := min k_lo (1 - k_hi)
  have ha_K_pos : 0 < a_K := lt_min hk_lo_pos (sub_pos.mpr hk_hi_lt1)
  have ha_K_le_half : a_K ≤ 1 / 2 := by
    have h1 : a_K ≤ k_lo := min_le_left _ _
    have h2 : a_K ≤ 1 - k_hi := min_le_right _ _
    linarith
  let q₀ : ℝ := 1 - a_K / 2
  have hq₀_pos : 0 < q₀ := by dsimp [q₀]; linarith
  have hq₀_lt1 : q₀ < 1 := by dsimp [q₀]; linarith
  -- Collect compact-uniform constants over `J_eff`.
  obtain ⟨C_stat, hC_stat_pos, hstat_in⟩ :=
    D.exists_uniform_stationary_input hnμ hnν hPC hJ_eff_comp hJ_eff_sub (A := 0) le_rfl
  obtain ⟨M4, hM4_nn, hM4⟩ :=
    exists_uniform_centered_fourthMoment_opposite_tilts (μ := μ) (ν := ν) hJ_eff_comp hJ_eff_sub
  obtain ⟨C_plane, hC_plane_pos, hplane⟩ :=
    D.exists_shape_tangent_plane_bound hnμ hnν hAPC hBI hJ_eff_comp hJ_eff_sub
      (a := 1 / 3) (b := 1) (by norm_num) (by norm_num)
  have hps_mem_all : ∀ a b : ℕ, MemLp (fun ω => D.pointSourceHeight ω a b) 2 uniformInputMeasure :=
    (D.pointSource_memLp_two_and_coarse_bound hD hBI ⟨t_lo, hJ₁_sub (interior_subset ht_lo_int)⟩).1
  let C_S : ℝ := 3 * (C_stat + 2 * (2 * Real.sqrt M4 + 16 * Real.sqrt (C_stat * M4)))
  let C_sh : ℝ := C_plane ^ 2 * 8 * (C_stat + 16)
  let C_ang : ℝ := 648 * (C_stat + 1)
  let C_out : ℝ := max (Real.sqrt C_sh + Real.sqrt C_S) C_ang
  have hC_out_pos : 0 < C_out := lt_of_lt_of_le (by dsimp [C_ang]; positivity) (le_max_right _ _)
  let L_star : ℕ := max 6 (max (Nat.ceil (4 / a_K) + 1) (Nat.ceil (2 / η_ang) + 1))
  refine ⟨C_out, hC_out_pos, L_star, q₀, hq₀_pos, hq₀_lt1, ?_⟩
  intro z _ _ hαz hL_gt
  let L : ℝ := ((z.1 + z.2 : ℕ) : ℝ)
  have hL6 : 6 ≤ z.1 + z.2 := le_trans (le_max_left 6 _) hL_gt.le
  have hL_aK : Nat.ceil (4 / a_K) + 1 < z.1 + z.2 :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right 6 _)) hL_gt
  have hL_ge6 : (6 : ℝ) ≤ L := by dsimp [L]; exact_mod_cast hL6
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : (1 : ℝ) ≤ L := by linarith
  obtain ⟨hd1_pos, hd2_pos, hd_sum_lo, hd_sum_hi, hchain, hd_α_diff, hl1_bd, hang_bd⟩ :=
    cut_geometry_bounds hk_le hk_01 hαz hL6 hL_aK
  -- Locate `s = cutTilt z ∈ J_eff` with `Δ_s(d) = 0`.
  have h2L_lt : 2 / L < η_ang := by
    have h1 : Nat.ceil (2 / η_ang) + 1 < z.1 + z.2 :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right 6 _)) hL_gt
    have hlt : (Nat.ceil (2 / η_ang) : ℝ) < L := by
      dsimp [L]; exact_mod_cast (by omega : Nat.ceil (2 / η_ang) < z.1 + z.2)
    have h2 : 2 / η_ang < L := lt_of_le_of_lt (Nat.le_ceil (2 / η_ang)) hlt
    exact (div_lt_iff₀ hL_pos).mpr (((div_lt_iff₀ hη_ang_pos).mp h2).trans_eq (mul_comm L η_ang))
  have hd_in_υJ_eff : normalizedAngle (((halfCeil z).1 : ℝ), ((halfCeil z).2 : ℝ)) ∈
      normalizedCharacteristicAngle μ ν '' J_eff := by
    have hlo : normalizedCharacteristicAngle μ ν t_hi' ≤
        normalizedAngle (((halfCeil z).1 : ℝ), ((halfCeil z).2 : ℝ)) := by
      have h1 : η_ang ≤ k_lo - normalizedCharacteristicAngle μ ν t_hi' := min_le_left _ _
      linarith [(abs_le.mp hd_α_diff).1, hαz.1, h2L_lt]
    have hhi : normalizedAngle (((halfCeil z).1 : ℝ), ((halfCeil z).2 : ℝ)) ≤
        normalizedCharacteristicAngle μ ν t_lo' := by
      have h1 : η_ang ≤ normalizedCharacteristicAngle μ ν t_lo' - k_hi := min_le_right _ _
      linarith [(abs_le.mp hd_α_diff).2, hαz.2, h2L_lt]
    have hcont_υ : ContinuousOn (normalizedCharacteristicAngle μ ν) J_eff := fun r hr => by
      have hc := (hasDerivAt_characteristicRatio hnμ hnν (hJ_eff_sub hr)).1.continuousAt
      have hpos : 0 < 1 + characteristicRatio μ ν r :=
        add_pos zero_lt_one (characteristicRatio_pos hnμ hnν (hJ_eff_sub hr))
      exact (hc.div (continuousAt_const.add hc) hpos.ne').continuousWithinAt
    exact intermediate_value_Icc' htle hcont_υ ⟨hlo, hhi⟩
  obtain ⟨s', hs'_eff, hs'_υ⟩ := hd_in_υJ_eff
  have hd1_rpos : (0 : ℝ) < ((halfCeil z).1 : ℝ) := by exact_mod_cast hd1_pos
  have hd2_rpos : (0 : ℝ) < ((halfCeil z).2 : ℝ) := by exact_mod_cast hd2_pos
  have hs'_ratio : characteristicRatio μ ν s' = ((halfCeil z).1 : ℝ) / ((halfCeil z).2 : ℝ) := by
    have hχ_pos : 0 < characteristicRatio μ ν s' := characteristicRatio_pos hnμ hnν (hJ_eff_sub hs'_eff)
    have hsum_pos : 0 < ((halfCeil z).1 : ℝ) + ((halfCeil z).2 : ℝ) := add_pos hd1_rpos hd2_rpos
    unfold normalizedCharacteristicAngle normalizedAngle at hs'_υ
    have h1 := (div_eq_div_iff (by positivity : (1 + characteristicRatio μ ν s') ≠ 0) hsum_pos.ne').mp hs'_υ
    exact (eq_div_iff hd2_rpos.ne').mpr (by linarith)
  have hd_sec : (((halfCeil z).1 : ℝ), ((halfCeil z).2 : ℝ)) ∈ characteristicSector μ ν :=
    ⟨hd1_rpos, hd2_rpos, s', hJ_eff_sub hs'_eff, hs'_ratio⟩
  let s : ℝ := cutTilt (μ := μ) (ν := ν) z
  obtain ⟨hs_dom, hs_ratio, hs_imbal, _⟩ := D.characteristicTilt_spec hnμ hnν hAPC hd_sec
  have hs_eq : s = s' := hanti_χ.injOn hs_dom (hJ_eff_sub hs'_eff) (hs_ratio.trans hs'_ratio.symm)
  have hs_eff : s ∈ J_eff := hs_eq ▸ hs'_eff
  -- Extract stationary variance and fourth exit-moment inputs at `(s, d)`.
  have hΔ_le : |cgfImbalance μ ν s (halfCeil z).1 (halfCeil z).2| ≤
      0 * (((halfCeil z).1 : ℝ) + ((halfCeil z).2 : ℝ)) ^ (2 / 3 : ℝ) := by
    have h0 : cgfImbalance μ ν s (halfCeil z).1 (halfCeil z).2 = 0 := by
      simpa only [cgfImbalance, realImbalance, s, cutTilt] using hs_imbal
    rw [h0, abs_zero, zero_mul]
  obtain ⟨hvar_d, hexit4_int_raw, hexit4_d⟩ := hstat_in hs_eff (halfCeil z).1 (halfCeil z).2 hΔ_le
  have hLd_pos : 0 < ((halfCeil z).1 : ℝ) + ((halfCeil z).2 : ℝ) := add_pos hd1_rpos hd2_rpos
  have hvar_L : D.coupledHeightVariance s (-s) (halfCeil z).1 (halfCeil z).2 ≤ C_stat * L ^ (2 / 3 : ℝ) :=
    hvar_d.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLd_pos.le hd_sum_hi (by norm_num))
      hC_stat_pos.le)
  have hmp_cut := measurePreserving_cutUniformEnv (halfFloor z)
  have hexit4_cut_int : Integrable (fun ω => ∫ π, (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4)
      ∂D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2) uniformInputMeasure :=
    hmp_cut.integrable_comp_of_integrable hexit4_int_raw
  have hexit4_cut_bd : (∫ ω, ∫ π, (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4)
      ∂D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2 ∂uniformInputMeasure) ≤
      C_stat * L ^ (8 / 3 : ℝ) := by
    have heq : (∫ ω, ∫ π, (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4)
        ∂D.cutPathMeasure hD s (halfFloor z) ω (halfCeil z).1 (halfCeil z).2 ∂uniformInputMeasure) =
      ∫ ω, ∫ π, (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4)
        ∂D.diniPathMeasure hD s (-s) ω (halfCeil z).1 (halfCeil z).2 ∂uniformInputMeasure :=
      hmp_cut.hasLaw.integral_comp hexit4_int_raw.aestronglyMeasurable
    rw [heq]
    exact hexit4_d.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hLd_pos.le hd_sum_hi (by norm_num)) hC_stat_pos.le)
  -- Apply `cut_stationary_error_bound` and `cut_deficit_decomposition`.
  obtain ⟨herrS_mem2, herrS_bd⟩ := D.cut_stationary_error_bound hD hs_dom (halfFloor z) (halfCeil z)
    hC_stat_pos hM4_nn hL_pos hvar_L hexit4_cut_int hexit4_cut_bd (hM4 s hs_eff).1 (hM4 s hs_eff).2
  have hdecomp := D.cut_deficit_decomposition hC hBI z hs_dom hps_mem_all herrS_mem2
  have h1_le_L83 : (1 : ℝ) ≤ L ^ (8 / 3 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
  -- Bound the shape tangent-plane error `∑ P(z, w) (ℓ_s(w) - f(w))^2 ≤ C_sh L^{2/3}`.
  have hshape_pt : ∀ π : UpRightPath (halfCeil z).1 (halfCeil z).2,
      (shapeLinear μ ν s ((((halfFloor z).1 + π.exit.1 : ℕ) : ℝ), (((halfFloor z).2 + π.exit.2 : ℕ) : ℝ)) -
        shapeFunction μ ν ((((halfFloor z).1 + π.exit.1 : ℕ) : ℝ), (((halfFloor z).2 + π.exit.2 : ℕ) : ℝ))) ^ 2 ≤
      (C_plane ^ 2 * 8 / L ^ 2) * ((((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4) + 16) := by
    intro π
    let w : ℕ × ℕ := ((halfFloor z).1 + π.exit.1, (halfFloor z).2 + π.exit.2)
    obtain ⟨hw1, hw2, hw_lo, hw_hi⟩ := hchain w (exit_add_mem_exitTargets z π)
    have hw1_r : (0 : ℝ) < (w.1 : ℝ) := by exact_mod_cast hw1
    have hw2_r : (0 : ℝ) < (w.2 : ℝ) := by exact_mod_cast hw2
    have hw_cast : ((w.1 + w.2 : ℕ) : ℝ) = (w.1 : ℝ) + (w.2 : ℝ) := by push_cast; ring
    have hw_hi_L : (w.1 : ℝ) + (w.2 : ℝ) ≤ 1 * L := by
      have h1 : ((w.1 + w.2 : ℕ) : ℝ) ≤ q₀ * L := hw_hi
      nlinarith only [h1, hw_cast, hq₀_lt1, hL_pos]
    obtain ⟨hdiff_nn, hdiff_le⟩ :=
      hplane (L := L) (s := s) (d := (((halfCeil z).1 : ℝ), ((halfCeil z).2 : ℝ)))
        (w := ((w.1 : ℝ), (w.2 : ℝ))) hL_pos hs_eff hd1_rpos hd2_rpos hw1_r hw2_r hs_imbal
        (by linarith only [hd_sum_lo]) (by linarith only [hd_sum_hi])
        (by linarith only [hw_lo, hw_cast]) hw_hi_L
    have hdiff_le2 : shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - shapeFunction μ ν ((w.1 : ℝ), (w.2 : ℝ)) ≤
        C_plane * (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) + 2) ^ 2 / L :=
      hdiff_le.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (hl1_bd π) 2) hC_plane_pos.le) hL_pos.le)
    have hsq := pow_le_pow_left₀ hdiff_nn hdiff_le2 2
    have hpow4 : (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) + 2) ^ 4 ≤
        8 * ((((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4) + 16) := by
      simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using
        add_pow_four_le ((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) 2
    calc
      (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - shapeFunction μ ν ((w.1 : ℝ), (w.2 : ℝ))) ^ 2
          ≤ C_plane ^ 2 * (((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) + 2) ^ 4 / L ^ 2 := by
            convert hsq using 1; ring
      _ ≤ C_plane ^ 2 * (8 * ((((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4) + 16)) / L ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow4 (sq_nonneg _)) (sq_nonneg L)
      _ = (C_plane ^ 2 * 8 / L ^ 2) * ((((π.exit.1 : ℝ) + (π.exit.2 : ℝ)) ^ 4) + 16) := by ring
  have hshape_err_bd :
      (∑ w ∈ exitTargets z, D.cutKernel hD z w *
        (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - shapeFunction μ ν ((w.1 : ℝ), (w.2 : ℝ))) ^ 2) ≤
      C_sh * L ^ (2 / 3 : ℝ) := by
    have h1 := D.cut_kernel_moment_bound hD z
      (fun w => (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - shapeFunction μ ν ((w.1 : ℝ), (w.2 : ℝ))) ^ 2)
      (by positivity) hshape_pt hexit4_cut_int hexit4_cut_bd
    have hL_ratio : L ^ (8 / 3 : ℝ) / L ^ 2 = L ^ (2 / 3 : ℝ) := by
      rw [show L ^ 2 = L ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hL_pos]; norm_num
    calc
      (∑ w ∈ exitTargets z, D.cutKernel hD z w *
          (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - shapeFunction μ ν ((w.1 : ℝ), (w.2 : ℝ))) ^ 2)
          ≤ (C_plane ^ 2 * 8 / L ^ 2) * (C_stat * L ^ (8 / 3 : ℝ) + 16) := h1
      _ ≤ (C_plane ^ 2 * 8 / L ^ 2) * (C_stat * L ^ (8 / 3 : ℝ) + 16 * L ^ (8 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [h1_le_L83]) (by positivity)
      _ = C_sh * (L ^ (8 / 3 : ℝ) / L ^ 2) := by dsimp [C_sh]; ring
      _ = C_sh * L ^ (2 / 3 : ℝ) := by rw [hL_ratio]
  have hL13_sq : (L ^ (1 / 3 : ℝ)) ^ 2 = L ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
  have hshape_sqrt_bd :
      Real.sqrt (∑ w ∈ exitTargets z, D.cutKernel hD z w *
        (shapeLinear μ ν s ((w.1 : ℝ), (w.2 : ℝ)) - shapeFunction μ ν ((w.1 : ℝ), (w.2 : ℝ))) ^ 2) ≤
      Real.sqrt C_sh * L ^ (1 / 3 : ℝ) := by
    refine (Real.sqrt_le_sqrt hshape_err_bd).trans_eq ?_
    rw [Real.sqrt_mul (by dsimp [C_sh]; positivity), ← hL13_sq, Real.sqrt_sq (Real.rpow_nonneg hL_pos.le _)]
  have hrec_final : D.pointSourceDeficit z ≤
      Real.sqrt (∑ w ∈ exitTargets z, D.cutKernel hD z w * (D.pointSourceDeficit w) ^ 2) +
        C_out * L ^ (1 / 3 : ℝ) := by
    have hC1 : Real.sqrt C_sh + Real.sqrt C_S ≤ C_out := le_max_left _ _
    have hL13_nn : 0 ≤ L ^ (1 / 3 : ℝ) := Real.rpow_nonneg hL_pos.le _
    dsimp only [s, cutTilt, C_S] at hdecomp hshape_sqrt_bd herrS_bd hC1 ⊢
    nlinarith only [hdecomp, hshape_sqrt_bd, herrS_bd, hC1, hL13_nn]
  -- Fourth angular moment bound `bf:eq:angle-moment`.
  have hang_final :
      (∑ w ∈ exitTargets z, D.cutKernel hD z w *
        |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4) ≤
      C_out * L ^ (-4 / 3 : ℝ) := by
    have h1 := D.cut_kernel_moment_bound hD z
      (fun w => |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4)
      (by positivity) hang_bd hexit4_cut_int hexit4_cut_bd
    have hL_ratio : L ^ (8 / 3 : ℝ) / L ^ 4 = L ^ (-4 / 3 : ℝ) := by
      rw [show L ^ 4 = L ^ (4 : ℝ) by norm_cast, ← Real.rpow_sub hL_pos]; norm_num
    calc
      (∑ w ∈ exitTargets z, D.cutKernel hD z w *
          |normalizedAngle ((w.1 : ℝ), (w.2 : ℝ)) - normalizedAngle ((z.1 : ℝ), (z.2 : ℝ))| ^ 4)
          ≤ (648 / L ^ 4) * (C_stat * L ^ (8 / 3 : ℝ) + 1) := h1
      _ ≤ (648 / L ^ 4) * (C_stat * L ^ (8 / 3 : ℝ) + 1 * L ^ (8 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [h1_le_L83]) (by positivity)
      _ = C_ang * (L ^ (8 / 3 : ℝ) / L ^ 4) := by dsimp [C_ang]; ring
      _ = C_ang * L ^ (-4 / 3 : ℝ) := by rw [hL_ratio]
      _ ≤ C_out * L ^ (-4 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hL_pos.le _)
  exact ⟨hchain, hrec_final, hang_final⟩

end LatticeGrowth.ConditionalUpdate
