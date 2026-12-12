module

public import LatticeGrowth.Analysis.ExitCGFExpansion
public import LatticeGrowth.KPZ.Localization
public import LatticeGrowth.Stationary.FiniteBoundaryTilt
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-prefix vertical boundary change of measure

This module extends the finite-rectangle boundary change of measure in
`LatticeGrowth.Stationary.FiniteBoundaryTilt` to the mixed boundary environment used in the proof
of the stationary KPZ variance lower bound (`thm:variance`, `eq:variance-mixed-high`):
- Horizontal boundary increments retain their original law `μ`.
- The first `L` vertical boundary increments (`j < L`, corresponding to `1 ≤ j ≤ L` in 1-based
  manuscript indexing) are tilted to `ν^{(ε)} = ν.tilted (ε * ·)`.
- Vertical boundary increments with `j ≥ L` retain their original law `ν`, and bulk uniforms are
  unchanged.

We establish:
1. Measure preservation from the common-uniform coupling (`mixedEnvironment`, `mixedHeight`) to the
   product law `prefixInputMeasure μ ν ε L`.
2. The exact Radon–Nikodym change-of-measure identity for measurable functions of `H_{m,n}` for all
   `L ≤ n` (covering `L = 0`, `0 < L < n`, and `L = n`), with density
   `G = exp (ε ∑_{j < L} Y_{0,j} - L K_ν(ε))`.
3. Exact first moment `𝔼[G] = 1` and exact second moment
   `𝔼[G^2] = exp (L (K_ν(2ε) - 2 K_ν(ε)))` under admissibility of `ε` and `2ε`.
4. The uniform cubic bound `𝔼[G^2] ≤ exp (C_R ϑ^3)` for `L = ⌈R ϑ N^{2/3}⌉` and `ε = ϑ N^{-1/3}`.
5. The Cauchy–Schwarz event-transfer inequality
   `ℙ_orig(H_{m,n} ∈ B) ≥ ℙ_mixed(H_{m,n} ∈ B)^2 / 𝔼[G^2]`.
-/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace LatticeGrowth

local notation "𝒰" => (volume.restrict (Ioo (0 : ℝ) 1))

local instance : IsProbabilityMeasure 𝒰 := ⟨by simp [Real.volume_Ioo]⟩

/-- Coordinate marginals of the prefix-tilted environment: original `μ` on the bottom axis, tilted
`ν^{(ε)}` on the first `L` left-axis sites (`j < L`), original `ν` on later left-axis sites
(`j ≥ L`), and `Unif(0, 1)` in the bulk. -/
@[expose] noncomputable def prefixInputMarginal (μ ν : Measure ℝ) (ε : ℝ) (L : ℕ) :
    InputSite → Measure ℝ
  | .bottom _ => μ
  | .left j => if j < L then ν.tilted (fun y => ε * y) else ν
  | .bulk _ _ => 𝒰

/-- Infinite-product law on `InputSite → ℝ` for the prefix-tilted boundary environment. -/
@[expose] noncomputable def prefixInputMeasure (μ ν : Measure ℝ) (ε : ℝ) (L : ℕ) :
    Measure (InputSite → ℝ) :=
  Measure.infinitePi (prefixInputMarginal μ ν ε L)

@[simp] theorem prefixInputMarginal_zero (μ ν : Measure ℝ) (ε : ℝ) :
    prefixInputMarginal μ ν ε 0 = inputMarginal μ ν := by
  funext s
  cases s <;> simp [prefixInputMarginal, inputMarginal]

@[simp] theorem prefixInputMeasure_zero (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε : ℝ) :
    prefixInputMeasure μ ν ε 0 = inputMeasure μ ν := by
  simp [prefixInputMeasure, inputMeasure]

/-- Coordinate marginals of `prefixInputMarginal` are probability measures whenever `ε` is an
admissible exponential tilt for `ν`. -/
theorem isProbabilityMeasure_prefixInputMarginal {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (hε : Integrable (fun y => Real.exp (ε * y)) ν) (L : ℕ) (s : InputSite) :
    IsProbabilityMeasure (prefixInputMarginal μ ν ε L s) := by
  cases s with
  | bottom _ => dsimp [prefixInputMarginal]; infer_instance
  | left j =>
    dsimp [prefixInputMarginal]
    split_ifs
    · exact isProbabilityMeasure_tilted hε
    · infer_instance
  | bulk _ _ => dsimp [prefixInputMarginal]; infer_instance

/-- `prefixInputMeasure μ ν ε L` is a probability measure whenever `ε` is an admissible exponential
tilt for `ν`. -/
theorem isProbabilityMeasure_prefixInputMeasure {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (hε : Integrable (fun y => Real.exp (ε * y)) ν) (L : ℕ) :
    IsProbabilityMeasure (prefixInputMeasure μ ν ε L) := by
  let _ : ∀ s, IsProbabilityMeasure (prefixInputMarginal μ ν ε L s) :=
    isProbabilityMeasure_prefixInputMarginal hε L
  unfold prefixInputMeasure
  infer_instance

/-- Coordinate quantile map on common uniforms realizing `prefixInputMeasure μ ν ε L`
(`eq:boundary-quantile-coupling`). -/
@[expose] noncomputable def mixedBoundaryQuantile (μ ν : Measure ℝ) (ε : ℝ) (L : ℕ) :
    InputSite → ℝ → ℝ
  | .bottom _ => lowerQuantile μ
  | .left j =>
      if j < L then lowerQuantile (ν.tilted (fun y => ε * y)) else lowerQuantile ν
  | .bulk _ _ => id

/-- Common-uniform environment coupling for the mixed prefix-tilted field `H^{mix}`. -/
@[expose] noncomputable def mixedEnvironment (μ ν : Measure ℝ) (ε : ℝ) (L : ℕ)
    (ω : InputSite → ℝ) (s : InputSite) : ℝ :=
  mixedBoundaryQuantile μ ν ε L s (ω s)

@[simp] theorem mixedEnvironment_zero (μ ν : Measure ℝ) (ε : ℝ) (ω : InputSite → ℝ) :
    mixedEnvironment μ ν ε 0 ω = boundaryQuantileEnvironment μ ν ω := by
  funext s
  cases s <;> simp [mixedEnvironment, mixedBoundaryQuantile, boundaryQuantileEnvironment,
    boundaryQuantile]

theorem measurable_mixedEnvironment (μ ν : Measure ℝ) (ε : ℝ) (L : ℕ) :
    Measurable (mixedEnvironment μ ν ε L) := by
  refine Measurable.of_eval fun s => ?_
  cases s with
  | bottom i =>
    exact (measurable_lowerQuantile μ).comp (measurable_pi_apply (InputSite.bottom i))
  | left j =>
    dsimp [mixedEnvironment, mixedBoundaryQuantile]
    split_ifs
    · exact (measurable_lowerQuantile _).comp (measurable_pi_apply (InputSite.left j))
    · exact (measurable_lowerQuantile ν).comp (measurable_pi_apply (InputSite.left j))
  | bulk i j =>
    exact measurable_pi_apply (InputSite.bulk i j)

/-- Under `uniformInputMeasure`, `mixedEnvironment μ ν ε L` has exact law
`prefixInputMeasure μ ν ε L`. -/
theorem measurePreserving_mixedEnvironment {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (hε : Integrable (fun y => Real.exp (ε * y)) ν) (L : ℕ) :
    MeasurePreserving (mixedEnvironment μ ν ε L) uniformInputMeasure
      (prefixInputMeasure μ ν ε L) := by
  let _ := isProbabilityMeasure_tilted hε
  have hm (s : InputSite) : Measurable (mixedBoundaryQuantile μ ν ε L s) := by
    cases s with
    | bottom _ => exact measurable_lowerQuantile μ
    | left j =>
      dsimp [mixedBoundaryQuantile]
      split_ifs <;> exact measurable_lowerQuantile _
    | bulk _ _ => exact measurable_id
  refine ⟨measurable_mixedEnvironment μ ν ε L, ?_⟩
  unfold uniformInputMeasure mixedEnvironment prefixInputMeasure
  rw [Measure.infinitePi_map_pi _ hm]
  congr 1
  funext s
  cases s with
  | bottom _ => exact map_lowerQuantile μ
  | left j =>
    dsimp [mixedBoundaryQuantile, prefixInputMarginal]
    split_ifs <;> exact map_lowerQuantile _
  | bulk _ _ => exact Measure.map_id

/-- Finite-prefix Radon–Nikodym density `G = exp (ε ∑_{j < L} Y_{0,j} - L K_ν(ε))` on the original
input space `InputSite → ℝ`. -/
@[expose] noncomputable def prefixTiltDensity (ν : Measure ℝ) (ε : ℝ) (L : ℕ)
    (ω : InputSite → ℝ) : ℝ :=
  Real.exp (ε * (∑ j ∈ Finset.range L, ω (.left j)) - (L : ℝ) * cgf id ν ε)

@[simp] theorem prefixTiltDensity_zero (ν : Measure ℝ) (ε : ℝ) (ω : InputSite → ℝ) :
    prefixTiltDensity ν ε 0 ω = 1 := by
  simp [prefixTiltDensity]

theorem prefixTiltDensity_pos (ν : Measure ℝ) (ε : ℝ) (L : ℕ) (ω : InputSite → ℝ) :
    0 < prefixTiltDensity ν ε L ω :=
  Real.exp_pos _

theorem measurable_prefixTiltDensity (ν : Measure ℝ) (ε : ℝ) (L : ℕ) :
    Measurable (prefixTiltDensity ν ε L) := by
  unfold prefixTiltDensity
  refine Real.measurable_exp.comp ?_
  refine ((Finset.measurable_fun_sum (Finset.range L) fun j _ =>
    measurable_pi_apply (InputSite.left j)).const_mul ε).sub_const _

section FiniteRectangleHelper

private theorem pi_withDensity_exp' {ι : Type*} [Fintype ι] (α β : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (α i)] [∀ i, IsProbabilityMeasure (β i)]
    (w : ι → ℝ → ℝ)
    (hwInt : ∀ i, Integrable (fun x => Real.exp (w i x)) (α i))
    (hβ : ∀ i, β i = (α i).withDensity (fun x => ENNReal.ofReal (Real.exp (w i x)))) :
    Measure.pi β =
      (Measure.pi α).withDensity (fun z => ENNReal.ofReal (Real.exp (∑ i, w i (z i)))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  simp_rw [Real.exp_sum]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (fun i => (hwInt i).restrict))
    (ae_of_all _ (fun _ => Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))),
    integral_fintype_prod_eq_prod (fun i x => Real.exp (w i x)), ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    rw [hβ, withDensity_apply _ (hs i)]
    exact ofReal_integral_eq_lintegral_ofReal (hwInt i).restrict
      (ae_of_all _ (fun _ => (Real.exp_pos _).le))
  · intro _ _; exact integral_nonneg (fun _ => (Real.exp_pos _).le)

private abbrev PRectSite (m n : ℕ) := Fin m ⊕ Fin n ⊕ (Fin m × Fin n)

private def prectSite {m n : ℕ} : PRectSite m n → InputSite
  | .inl i => .bottom i
  | .inr (.inl j) => .left j
  | .inr (.inr (i, j)) => .bulk i j

private theorem prectSite_injective (m n : ℕ) :
    Function.Injective (prectSite (m := m) (n := n)) := by
  rintro (a | b | ⟨i, j⟩) (c | d | ⟨u, v⟩) h <;>
    simp_all [prectSite, Fin.ext_iff, Prod.ext_iff]

private def prectInputs {m n : ℕ} (ω : InputSite → ℝ) : PRectSite m n → ℝ :=
  fun i => ω (prectSite i)

private def extendPRect {m n : ℕ} (z : PRectSite m n → ℝ) : InputSite → ℝ
  | .bottom i => if hi : i < m then z (.inl ⟨i, hi⟩) else 0
  | .left j => if hj : j < n then z (.inr (.inl ⟨j, hj⟩)) else 0
  | .bulk i j =>
      if hi : i < m then
        if hj : j < n then z (.inr (.inr (⟨i, hi⟩, ⟨j, hj⟩))) else 0
      else 0

private theorem measurable_extendPRect (m n : ℕ) :
    Measurable (extendPRect (m := m) (n := n)) := by
  apply Measurable.of_eval
  intro u
  cases u with
  | bottom i => by_cases hi : i < m <;> simp [extendPRect, hi, measurable_pi_apply]
  | left j => by_cases hj : j < n <;> simp [extendPRect, hj, measurable_pi_apply]
  | bulk i j =>
    by_cases hi : i < m <;> by_cases hj : j < n <;>
      simp [extendPRect, hi, hj, measurable_pi_apply]

private theorem prectInputs_hasLaw_infinitePi (η : InputSite → Measure ℝ)
    [∀ s, IsProbabilityMeasure (η s)] (m n : ℕ) :
    HasLaw (prectInputs (m := m) (n := n))
      (Measure.pi (fun i => η (prectSite i))) (Measure.infinitePi η) := by
  have hind : iIndepFun (fun (s : InputSite) (ω : InputSite → ℝ) => ω s) (Measure.infinitePi η) :=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have hcoord (s : InputSite) : HasLaw (fun ω : InputSite → ℝ => ω s) (η s) (Measure.infinitePi η) :=
    (measurePreserving_eval_infinitePi η s).hasLaw
  exact (hind.precomp (prectSite_injective m n)).hasLaw_pi (fun i => hcoord (prectSite i))

private noncomputable def prefixLogWeight {m n : ℕ} (ν : Measure ℝ) (ε : ℝ) (L : ℕ) :
    PRectSite m n → ℝ → ℝ
  | .inl _ => fun _ => 0
  | .inr (.inl j) => if (j : ℕ) < L then fun y => ε * y - cgf id ν ε else fun _ => 0
  | .inr (.inr _) => fun _ => 0

private theorem measurable_prefixLogWeight {m n : ℕ} (ν : Measure ℝ) (ε : ℝ) (L : ℕ)
    (i : PRectSite m n) :
    Measurable (prefixLogWeight ν ε L i) := by
  rcases i with (_ | j | _)
  · dsimp [prefixLogWeight]; fun_prop
  · dsimp [prefixLogWeight]
    split_ifs <;> fun_prop
  · dsimp [prefixLogWeight]; fun_prop

private theorem prect_prefix_density {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {m n L : ℕ} (ε : ℝ) (hε : Integrable (fun y => Real.exp (ε * y)) ν) :
    let _ : ∀ s, IsProbabilityMeasure (prefixInputMarginal μ ν ε L s) :=
      isProbabilityMeasure_prefixInputMarginal hε L
    Measure.pi (fun i : PRectSite m n => prefixInputMarginal μ ν ε L (prectSite i)) =
      (Measure.pi (fun i : PRectSite m n => inputMarginal μ ν (prectSite i))).withDensity
        (fun z => ENNReal.ofReal (Real.exp (∑ i, prefixLogWeight ν ε L i (z i)))) := by
  let _ : ∀ s, IsProbabilityMeasure (prefixInputMarginal μ ν ε L s) :=
    isProbabilityMeasure_prefixInputMarginal hε L
  let _ := isProbabilityMeasure_tilted hε
  apply pi_withDensity_exp'
  · rintro (_ | j | _)
    · simp [prefixLogWeight, prectSite, inputMarginal]
    · dsimp [prefixLogWeight, prectSite, inputMarginal]
      split_ifs with hj
      · simpa only [Real.exp_sub, div_eq_mul_inv] using
          hε.mul_const (Real.exp (cgf id ν ε))⁻¹
      · simp
    · simp [prefixLogWeight, prectSite, inputMarginal]
  · rintro (_ | j | _)
    · simp [prefixLogWeight, prectSite, prefixInputMarginal, inputMarginal]
    · dsimp [prefixLogWeight, prectSite, prefixInputMarginal, inputMarginal]
      split_ifs with hj
      · ext s hs
        exact (tilted_mul_apply_cgf' (X := id) hs hε).trans (withDensity_apply _ hs).symm
      · simp
    · simp [prefixLogWeight, prectSite, prefixInputMarginal, inputMarginal]

private theorem sum_prefixLogWeight {m n L : ℕ} (hL : L ≤ n) (ν : Measure ℝ) (ε : ℝ)
    (ω : InputSite → ℝ) :
    (∑ i : PRectSite m n, prefixLogWeight ν ε L i (prectInputs ω i)) =
      ε * (∑ j ∈ Finset.range L, ω (.left j)) - (L : ℝ) * cgf id ν ε := by
  simp only [Fintype.sum_sum_type, prefixLogWeight, prectInputs, prectSite,
    Finset.sum_const_zero, zero_add, add_zero]
  -- Evaluate the sum over `j : Fin n` of `if (j : ℕ) < L then ε * ω (.left j) - cgf id ν ε else 0`.
  have hsum_fin :
      (∑ j : Fin n,
          (if (j : ℕ) < L then fun y => ε * y - cgf id ν ε else fun _ => 0) (ω (.left j))) =
        ∑ j ∈ Finset.range n,
          (if j < L then ε * ω (.left j) - cgf id ν ε else 0) := by
    have h1 :
        (∑ j : Fin n,
            (if (j : ℕ) < L then fun y => ε * y - cgf id ν ε else fun _ => 0) (ω (.left j))) =
          ∑ j : Fin n, (if (j : ℕ) < L then ε * ω (.left j) - cgf id ν ε else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> rfl
    rw [h1]
    exact Fin.sum_univ_eq_sum_range
      (fun j : ℕ => if j < L then ε * ω (.left j) - cgf id ν ε else 0) n
  rw [hsum_fin, ← Finset.sum_filter]
  have hfilter : (Finset.range n).filter (· < L) = Finset.range L := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum]

end FiniteRectangleHelper

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)

/-- Mixed height field `H^{mix}_{m,n}` evaluated on the common-uniform environment
`mixedEnvironment μ ν ε L ω`. -/
@[expose] noncomputable def mixedHeight (ε : ℝ) (L : ℕ) (ω : InputSite → ℝ) : ℕ → ℕ → ℝ :=
  D.inputHeight (mixedEnvironment μ ν ε L ω)

@[simp] theorem mixedHeight_origin (ε : ℝ) (L : ℕ) (ω : InputSite → ℝ) :
    D.mixedHeight ε L ω 0 0 = 0 := by
  simp [mixedHeight, inputHeight, heightField]

theorem measurable_mixedHeight (ε : ℝ) (L : ℕ) (m n : ℕ) :
    Measurable (fun ω => D.mixedHeight ε L ω m n) :=
  (D.measurable_inputHeight m n).comp (measurable_mixedEnvironment μ ν ε L)

/-- Incoming gap `V^{mix}_{i,j} = H^{mix}(i+1, j) - H^{mix}(i, j+1)` of the mixed field on the
common-uniform space. -/
noncomputable abbrev mixedGap (ε : ℝ) (L : ℕ) (ω : InputSite → ℝ) (i j : ℕ) : ℝ :=
  D.mixedHeight ε L ω (i + 1) j - D.mixedHeight ε L ω i (j + 1)

theorem prefixTiltDensity_eq_inputHeight_left (ε : ℝ) (L : ℕ) (ω : InputSite → ℝ) :
    prefixTiltDensity ν ε L ω =
      Real.exp (ε * D.inputHeight ω 0 L - (L : ℝ) * cgf id ν ε) := by
  rw [D.inputHeight_left L ω]
  rfl

private theorem height_extendPRect (m n : ℕ) (ω : InputSite → ℝ) :
    D.inputHeight (extendPRect (prectInputs (m := m) (n := n) ω)) m n = D.inputHeight ω m n := by
  apply height_eq_of_eq_on_rectangle
  · intro i hi; simp [extendPRect, prectInputs, prectSite, hi]
  · intro j hj; simp [extendPRect, prectInputs, prectSite, hj]
  · intro i hi j hj; simp [extendPRect, prectInputs, prectSite, hi, hj]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Finite-prefix vertical change of measure for measurable functions of the endpoint height
`H_{m,n}`, valid for all `L ≤ n` (including `L = 0`, `0 < L < n`, and `L = n`). -/
theorem integral_height_prefix_tilt {m n L : ℕ} (hL : L ≤ n) (ε : ℝ)
    (hε : Integrable (fun y => Real.exp (ε * y)) ν) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ ω, f (D.inputHeight ω m n) ∂prefixInputMeasure μ ν ε L) =
      ∫ ω, prefixTiltDensity ν ε L ω * f (D.inputHeight ω m n) ∂inputMeasure μ ν := by
  let _ : ∀ s, IsProbabilityMeasure (prefixInputMarginal μ ν ε L s) :=
    isProbabilityMeasure_prefixInputMarginal hε L
  let F : (PRectSite m n → ℝ) → ℝ := fun z => f (D.inputHeight (extendPRect z) m n)
  let W : (PRectSite m n → ℝ) → ℝ :=
    fun z => Real.exp (∑ i, prefixLogWeight ν ε L i (z i))
  have hF : Measurable F :=
    hf.comp ((D.measurable_inputHeight m n).comp (measurable_extendPRect m n))
  have hW : Measurable W := Real.measurable_exp.comp <|
    Finset.measurable_fun_sum _ (fun i _ =>
      (measurable_prefixLogWeight ν ε L i).comp (measurable_pi_apply i))
  have hleft := (prectInputs_hasLaw_infinitePi (prefixInputMarginal μ ν ε L) m n).integral_comp
    hF.aestronglyMeasurable
  have hright := (prectInputs_hasLaw_infinitePi (inputMarginal μ ν) m n).integral_comp
    (hW.mul hF).aestronglyMeasurable
  change (∫ ω, f (D.inputHeight ω m n) ∂Measure.infinitePi (prefixInputMarginal μ ν ε L)) =
    ∫ ω, prefixTiltDensity ν ε L ω * f (D.inputHeight ω m n)
      ∂Measure.infinitePi (inputMarginal μ ν)
  simp only [Function.comp_def, F, D.height_extendPRect] at hleft hright
  rw [hleft, prect_prefix_density (μ := μ) (m := m) (n := n) (L := L) ε hε,
    integral_withDensity_eq_integral_toReal_smul hW.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [W, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, Pi.mul_apply,
    sum_prefixLogWeight hL ν ε, prefixTiltDensity, F, D.height_extendPRect] using hright.symm

/-- Common-uniform version of `integral_height_prefix_tilt`: any measurable test of the mixed
coupled height `D.mixedHeight ε L ω m n` under `uniformInputMeasure` equals its `prefixTiltDensity`
weighted expectation on `inputMeasure μ ν`. -/
theorem integral_mixedHeight_eq_prefix_tilt {m n L : ℕ} (hL : L ≤ n) (ε : ℝ)
    (hε : Integrable (fun y => Real.exp (ε * y)) ν) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ ω, f (D.mixedHeight ε L ω m n) ∂uniformInputMeasure) =
      ∫ ω, prefixTiltDensity ν ε L ω * f (D.inputHeight ω m n) ∂inputMeasure μ ν := by
  let _ := isProbabilityMeasure_prefixInputMeasure (μ := μ) hε L
  have hmp := measurePreserving_mixedEnvironment (μ := μ) hε L
  have hcomp := hmp.hasLaw.integral_comp (hf.comp (D.measurable_inputHeight m n)).aestronglyMeasurable
  simpa only [Function.comp_def, mixedHeight,
    D.integral_height_prefix_tilt hL ε hε f hf] using hcomp

end ConditionalUpdate

section DensityMomentsAndTransfer

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The finite-prefix likelihood ratio `prefixTiltDensity ν ε L` is integrable under
`inputMeasure μ ν` and has first moment equal to `1`, for every `L : ℕ`. -/
theorem integrable_and_integral_prefixTiltDensity (ε : ℝ)
    (hε : Integrable (fun y => Real.exp (ε * y)) ν) (L : ℕ) :
    Integrable (prefixTiltDensity ν ε L) (inputMeasure μ ν) ∧
      (∫ ω, prefixTiltDensity ν ε L ω ∂inputMeasure μ ν = 1) := by
  let _ := isProbabilityMeasure_prefixInputMeasure (μ := μ) hε L
  obtain ⟨D⟩ := ConditionalUpdate.nonempty μ ν
  have h1 := D.integral_height_prefix_tilt (m := 0) (n := L) (L := L) le_rfl ε hε
    (fun _ => (1 : ℝ)) measurable_const
  simp only [mul_one, integral_const, probReal_univ, one_smul] at h1
  have hint_val : ∫ ω, prefixTiltDensity ν ε L ω ∂inputMeasure μ ν = 1 := h1.symm
  have hint : Integrable (prefixTiltDensity ν ε L) (inputMeasure μ ν) := by
    by_contra hnot
    have := integral_undef hnot
    linarith
  exact ⟨hint, hint_val⟩

theorem integrable_prefixTiltDensity (ε : ℝ)
    (hε : Integrable (fun y => Real.exp (ε * y)) ν) (L : ℕ) :
    Integrable (prefixTiltDensity ν ε L) (inputMeasure μ ν) :=
  (integrable_and_integral_prefixTiltDensity (μ := μ) ε hε L).1

theorem integral_prefixTiltDensity_eq_one (ε : ℝ)
    (hε : Integrable (fun y => Real.exp (ε * y)) ν) (L : ℕ) :
    ∫ ω, prefixTiltDensity ν ε L ω ∂inputMeasure μ ν = 1 :=
  (integrable_and_integral_prefixTiltDensity (μ := μ) ε hε L).2

/-- Pointwise algebraic reduction of `(prefixTiltDensity ν ε L ω)^2` to the `2ε` prefix density
times `exp (L (K_ν(2ε) - 2 K_ν(ε)))`. -/
theorem sq_prefixTiltDensity_eq (ν : Measure ℝ) (ε : ℝ) (L : ℕ) (ω : InputSite → ℝ) :
    (prefixTiltDensity ν ε L ω) ^ 2 =
      prefixTiltDensity ν (2 * ε) L ω *
        Real.exp ((L : ℝ) * (cgf id ν (2 * ε) - 2 * cgf id ν ε)) := by
  unfold prefixTiltDensity
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Admissibility check for `ε` and `2ε`: if `[-2 s₀, 2 s₀] ⊆ interior (integrableExpSet id ν)`
and `|ε| ≤ s₀`, then both `exp (ε y)` and `exp ((2ε) y)` are `ν`-integrable. -/
theorem integrable_exp_and_two_mul_of_mem_Icc {s₀ ε : ℝ}
    (hdom : Icc (-2 * s₀) (2 * s₀) ⊆ interior (integrableExpSet id ν))
    (hε : |ε| ≤ s₀) :
    Integrable (fun y => Real.exp (ε * y)) ν ∧
      Integrable (fun y => Real.exp ((2 * ε) * y)) ν := by
  have hs_nn : 0 ≤ s₀ := (abs_nonneg ε).trans hε
  have h1 : ε ∈ Icc (-2 * s₀) (2 * s₀) := by
    rcases abs_le.mp hε with ⟨hl, hr⟩
    exact ⟨by linarith, by linarith⟩
  have h2 : 2 * ε ∈ Icc (-2 * s₀) (2 * s₀) := by
    rcases abs_le.mp hε with ⟨hl, hr⟩
    exact ⟨by linarith, by linarith⟩
  exact ⟨interior_subset (s := integrableExpSet id ν) (hdom h1),
    interior_subset (s := integrableExpSet id ν) (hdom h2)⟩

/-- Square integrability and exact second moment
`𝔼[G^2] = exp (L (K_ν(2ε) - 2 K_ν(ε)))` whenever `2ε` is an admissible exponential tilt for `ν`. -/
theorem integrable_and_integral_sq_prefixTiltDensity (ε : ℝ)
    (h2ε : Integrable (fun y => Real.exp ((2 * ε) * y)) ν) (L : ℕ) :
    Integrable (fun ω => (prefixTiltDensity ν ε L ω) ^ 2) (inputMeasure μ ν) ∧
      (∫ ω, (prefixTiltDensity ν ε L ω) ^ 2 ∂inputMeasure μ ν =
        Real.exp ((L : ℝ) * (cgf id ν (2 * ε) - 2 * cgf id ν ε))) := by
  obtain ⟨hint2, hval2⟩ := integrable_and_integral_prefixTiltDensity (μ := μ) (2 * ε) h2ε L
  let c : ℝ := Real.exp ((L : ℝ) * (cgf id ν (2 * ε) - 2 * cgf id ν ε))
  have heq : (fun ω => (prefixTiltDensity ν ε L ω) ^ 2) =
      fun ω => prefixTiltDensity ν (2 * ε) L ω * c := by
    funext ω; exact sq_prefixTiltDensity_eq ν ε L ω
  rw [heq]
  refine ⟨hint2.mul_const c, ?_⟩
  rw [integral_mul_const, hval2, one_mul]

theorem integral_sq_prefixTiltDensity (ε : ℝ)
    (h2ε : Integrable (fun y => Real.exp ((2 * ε) * y)) ν) (L : ℕ) :
    ∫ ω, (prefixTiltDensity ν ε L ω) ^ 2 ∂inputMeasure μ ν =
      Real.exp ((L : ℝ) * (cgf id ν (2 * ε) - 2 * cgf id ν ε)) :=
  (integrable_and_integral_sq_prefixTiltDensity (μ := μ) ε h2ε L).2

/-- Uniform second-moment estimate `𝔼[G^2] ≤ exp (C_R ϑ^3)` for
`L = ⌈R ϑ N^{2/3}⌉` and `ε = ϑ N^{-1/3}` when `[0, 2 s₀] ⊆ interior (integrableExpSet id ν)`. -/
theorem exists_prefixTiltDensity_sq_bound {s₀ R : ℝ} (hs : 0 < s₀) (hR : 0 ≤ R)
    (hdom : Icc 0 (2 * s₀) ⊆ interior (integrableExpSet id ν)) :
    ∃ C_R > 0, ∀ {ϑ N : ℝ}, 1 ≤ ϑ → 1 ≤ N →
      let ε := ϑ * N ^ (-1 / 3 : ℝ)
      let L := Nat.ceil (R * ϑ * N ^ (2 / 3 : ℝ))
      ε ≤ s₀ →
      Integrable (fun y => Real.exp (ε * y)) ν ∧
        Integrable (fun y => Real.exp ((2 * ε) * y)) ν ∧
        ∫ ω, (prefixTiltDensity ν ε L ω) ^ 2 ∂inputMeasure μ ν ≤
          Real.exp (C_R * ϑ ^ 3) := by
  obtain ⟨M₂, _hM₂_nn, hM₂_bd⟩ := exists_iteratedDeriv_cgf_bound_of_isCompact (X := id) (η := ν)
    isCompact_Icc hdom 2
  let K : ℝ := max M₂ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C_R : ℝ := 2 * K * (R + 1)
  have hCR_pos : 0 < C_R := by dsimp [C_R]; positivity
  refine ⟨C_R, hCR_pos, ?_⟩
  intro ϑ N hϑ hN ε L hε_le
  have hN_pos : 0 < N := zero_lt_one.trans_le hN
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_mem : ε ∈ Icc 0 (2 * s₀) := ⟨hε_pos.le, by linarith⟩
  have h2ε_mem : 2 * ε ∈ Icc 0 (2 * s₀) := ⟨by positivity, by linarith⟩
  have hint1 : Integrable (fun y => Real.exp (ε * y)) ν :=
    interior_subset (s := integrableExpSet id ν) (hdom hε_mem)
  have hint2 : Integrable (fun y => Real.exp ((2 * ε) * y)) ν :=
    interior_subset (s := integrableExpSet id ν) (hdom h2ε_mem)
  refine ⟨hint1, hint2, ?_⟩
  rw [integral_sq_prefixTiltDensity (μ := μ) ε hint2 L]
  apply Real.exp_le_exp.mpr
  -- Bound `K_ν(2ε) - 2 K_ν(ε) ≤ 2 K ε^2` by integrating `g''(t) = 4 K_ν''(2t) - 2 K_ν''(t) ≤ 4 K`.
  have hcgf_diff : cgf id ν (2 * ε) - 2 * cgf id ν ε ≤ 2 * K * ε ^ 2 := by
    have hana : ∀ z ∈ Icc 0 (2 * s₀),
        ∀ k : ℕ, DifferentiableAt ℝ (iteratedDeriv k (cgf id ν)) z := fun z hz k =>
      (analyticOnNhd_iteratedDeriv_cgf id ν k z (hdom hz)).differentiableAt
    let g : ℝ → ℝ := fun t => 2 * K * t ^ 2 - (cgf id ν (2 * t) - 2 * cgf id ν t)
    let g' : ℝ → ℝ := fun t => 4 * K * t - (2 * deriv (cgf id ν) (2 * t) - 2 * deriv (cgf id ν) t)
    have hmem2 : ∀ t ∈ Icc 0 ε, 2 * t ∈ Icc 0 (2 * s₀) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmem1 : ∀ t ∈ Icc 0 ε, t ∈ Icc 0 (2 * s₀) := fun t ht =>
      ⟨ht.1, by linarith [ht.2]⟩
    have hdg : ∀ t ∈ Icc 0 ε, HasDerivAt g (g' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => 2 * K * s ^ 2) (4 * K * t) t := by
        have hsq : HasDerivAt (fun s : ℝ => s * s) (1 * t + t * 1) t :=
          (hasDerivAt_id t).mul (hasDerivAt_id t)
        have hsq' : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          convert hsq using 1
          · funext s; ring
          · ring
        have := hsq'.const_mul (2 * K)
        convert this using 1; ring
      have hc2 : HasDerivAt (fun s => cgf id ν (2 * s)) (2 * deriv (cgf id ν) (2 * t)) t := by
        have hd := hana (2 * t) (hmem2 t ht) 0
        simp only [iteratedDeriv_zero] at hd
        have hcomp : HasDerivAt (fun s => cgf id ν (2 * s))
            (deriv (cgf id ν) (2 * t) * (2 * 1)) t :=
          hd.hasDerivAt.comp t ((hasDerivAt_id t).const_mul 2)
        convert hcomp using 1
        ring
      have hc1 : HasDerivAt (fun s => 2 * cgf id ν s) (2 * deriv (cgf id ν) t) t := by
        have hd := (hana t (hmem1 t ht) 0)
        simp only [iteratedDeriv_zero] at hd
        exact hd.hasDerivAt.const_mul 2
      exact h1.sub (hc2.sub hc1)
    have hdg' : ∀ t ∈ Icc 0 ε,
        HasDerivAt g' (4 * K - (4 * iteratedDeriv 2 (cgf id ν) (2 * t) -
          2 * iteratedDeriv 2 (cgf id ν) t)) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => 4 * K * s) (4 * K) t := by
        simpa using (hasDerivAt_id t).const_mul (4 * K)
      have hc2 : HasDerivAt (fun s => 2 * deriv (cgf id ν) (2 * s))
          (4 * iteratedDeriv 2 (cgf id ν) (2 * t)) t := by
        have hd : DifferentiableAt ℝ (deriv (cgf id ν)) (2 * t) := by
          simpa [iteratedDeriv_one] using hana (2 * t) (hmem2 t ht) 1
        have hstep : HasDerivAt (deriv (cgf id ν)) (iteratedDeriv 2 (cgf id ν) (2 * t)) (2 * t) := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
          exact hd.hasDerivAt
        have hcomp : HasDerivAt (fun s => deriv (cgf id ν) (2 * s))
            (iteratedDeriv 2 (cgf id ν) (2 * t) * (2 * 1)) t :=
          hstep.comp t ((hasDerivAt_id t).const_mul 2)
        have hmul := hcomp.const_mul 2
        convert hmul using 1
        ring
      have hc1 : HasDerivAt (fun s => 2 * deriv (cgf id ν) s)
          (2 * iteratedDeriv 2 (cgf id ν) t) t := by
        have hd : DifferentiableAt ℝ (deriv (cgf id ν)) t := by
          simpa [iteratedDeriv_one] using hana t (hmem1 t ht) 1
        have hstep : HasDerivAt (deriv (cgf id ν)) (iteratedDeriv 2 (cgf id ν) t) t := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
          exact hd.hasDerivAt
        exact hstep.const_mul 2
      exact h1.sub (hc2.sub hc1)
    have hg''_nn : ∀ t ∈ Icc 0 ε,
        0 ≤ 4 * K - (4 * iteratedDeriv 2 (cgf id ν) (2 * t) -
          2 * iteratedDeriv 2 (cgf id ν) t) := by
      intro t ht
      have hbd2 : iteratedDeriv 2 (cgf id ν) (2 * t) ≤ K :=
        ((le_abs_self _).trans (hM₂_bd _ (hmem2 t ht))).trans (le_max_left _ _)
      have hnn1 : 0 ≤ iteratedDeriv 2 (cgf id ν) t := by
        rw [← variance_tilted_mul (hdom (hmem1 t ht))]
        exact variance_nonneg _ _
      linarith
    have hg'_mono : MonotoneOn g' (Icc 0 ε) := monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
      (fun t ht => (hdg' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdg' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hdg' t (interior_subset ht)).deriv]
        exact hg''_nn t (interior_subset ht))
    have hg'0 : g' 0 = 0 := by simp [g']
    have hg'_nn : ∀ t ∈ Icc 0 ε, 0 ≤ g' t := fun t ht => by
      simpa [hg'0] using hg'_mono ⟨le_rfl, hε_pos.le⟩ ht ht.1
    have hg_mono : MonotoneOn g (Icc 0 ε) := monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
      (fun t ht => (hdg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hdg t (interior_subset ht)).deriv]
        exact hg'_nn t (interior_subset ht))
    have hg0 : g 0 = 0 := by simp [g]
    have hgε : 0 ≤ g ε := by
      simpa [hg0] using hg_mono ⟨le_rfl, hε_pos.le⟩ ⟨hε_pos.le, le_rfl⟩ hε_pos.le
    dsimp [g] at hgε
    linarith
  -- Bound `(L : ℝ) ≤ (R + 1) * ϑ * N ^ (2 / 3)`.
  have hN23_ge : (1 : ℝ) ≤ N ^ (2 / 3 : ℝ) :=
    Real.one_le_rpow hN (by norm_num)
  have h1_le : (1 : ℝ) ≤ ϑ * N ^ (2 / 3 : ℝ) := one_le_mul_of_one_le_of_one_le hϑ hN23_ge
  have hL_le : (L : ℝ) ≤ (R + 1) * ϑ * N ^ (2 / 3 : ℝ) := by
    have hceil : (L : ℝ) ≤ R * ϑ * N ^ (2 / 3 : ℝ) + 1 := by
      dsimp [L]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    nlinarith
  -- Combine `(L : ℝ) * (cgf (2ε) - 2 cgf ε) ≤ C_R * ϑ ^ 3`.
  have hrpow_cancel : N ^ (2 / 3 : ℝ) * (N ^ (-1 / 3 : ℝ)) ^ 2 = 1 := by
    rw [sq, ← mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    norm_num
  calc
    (L : ℝ) * (cgf id ν (2 * ε) - 2 * cgf id ν ε)
      ≤ (L : ℝ) * (2 * K * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hcgf_diff (Nat.cast_nonneg L)
    _ ≤ ((R + 1) * ϑ * N ^ (2 / 3 : ℝ)) * (2 * K * ε ^ 2) :=
        mul_le_mul_of_nonneg_right hL_le (by positivity)
    _ = C_R * ϑ ^ 3 * (N ^ (2 / 3 : ℝ) * (N ^ (-1 / 3 : ℝ)) ^ 2) := by
        dsimp [C_R, ε]; ring
    _ = C_R * ϑ ^ 3 := by rw [hrpow_cancel, mul_one]

/-- Generic Cauchy–Schwarz probability lower bound: for any probability measure `P`, any measurable
event `E`, and any square-integrable density `G` with `0 < ∫ G^2 ∂P`,
`(∫ G · 1_E ∂P)^2 / (∫ G^2 ∂P) ≤ P.real E`. -/
theorem measureReal_ge_sq_div_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → ℝ} (hG : Integrable G P) (hG2 : Integrable (fun ω => (G ω) ^ 2) P)
    (hG2_pos : 0 < ∫ ω, (G ω) ^ 2 ∂P)
    {E : Set Ω} (hE : MeasurableSet E) :
    (∫ ω, G ω * E.indicator (1 : Ω → ℝ) ω ∂P) ^ 2 / (∫ ω, (G ω) ^ 2 ∂P) ≤ P.real E := by
  let ind : Ω → ℝ := E.indicator 1
  let I : ℝ := ∫ ω, G ω * ind ω ∂P
  let M₂ : ℝ := ∫ ω, (G ω) ^ 2 ∂P
  let t : ℝ := I / M₂
  have hind_int : Integrable ind P := (integrable_const (1 : ℝ)).indicator hE
  have hGind_int : Integrable (fun ω => G ω * ind ω) P := by
    refine hG.abs.mono' (hG.aestronglyMeasurable.mul hind_int.aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hω : ω ∈ E <;> simp [ind, hω, abs_nonneg]
  have hind_sq : ∀ ω, (ind ω) ^ 2 = ind ω := fun ω => by
    by_cases hω : ω ∈ E <;> simp [ind, hω]
  have hind_integral : ∫ ω, ind ω ∂P = P.real E := by
    simp [ind, integral_indicator_one hE]
  have hquad_eq : ∀ ω, (t * G ω - ind ω) ^ 2 =
      (t ^ 2 * (G ω) ^ 2 - (2 * t) * (G ω * ind ω)) + ind ω := by
    intro ω
    have hexp : (t * G ω - ind ω) ^ 2 = (t ^ 2 * (G ω) ^ 2 - (2 * t) * (G ω * ind ω)) + (ind ω) ^ 2 := by
      ring
    rw [hexp, hind_sq ω]
  have hdiff_int : Integrable (fun ω => t ^ 2 * (G ω) ^ 2 - (2 * t) * (G ω * ind ω)) P :=
    (hG2.const_mul (t ^ 2)).sub (hGind_int.const_mul (2 * t))
  have hquad_nn : 0 ≤ ∫ ω, (t * G ω - ind ω) ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  simp_rw [hquad_eq] at hquad_nn
  rw [integral_add hdiff_int hind_int,
    integral_sub (hG2.const_mul (t ^ 2)) (hGind_int.const_mul (2 * t)),
    integral_const_mul, integral_const_mul, hind_integral] at hquad_nn
  change 0 ≤ t ^ 2 * M₂ - 2 * t * I + P.real E at hquad_nn
  have hM₂_ne : M₂ ≠ 0 := hG2_pos.ne'
  have hval : t ^ 2 * M₂ - 2 * t * I = -(I ^ 2 / M₂) := by
    dsimp [t]; field_simp [hM₂_ne]; ring
  linarith

namespace ConditionalUpdate

variable (D : ConditionalUpdate μ ν)

/-- Cauchy–Schwarz event transfer from the prefix-tilted law `prefixInputMeasure μ ν ε L` to the
original stationary law `inputMeasure μ ν` (`L ≤ n`, including `L = 0`, `0 < L < n`, `L = n`). -/
theorem measureReal_height_ge_of_prefix_tilt
    {m n L : ℕ} (hL : L ≤ n) (ε : ℝ)
    (hε : Integrable (fun y => Real.exp (ε * y)) ν)
    (h2ε : Integrable (fun y => Real.exp ((2 * ε) * y)) ν)
    {B : Set ℝ} (hB : MeasurableSet B) :
    ((prefixInputMeasure μ ν ε L).real {ω | D.inputHeight ω m n ∈ B}) ^ 2 /
        (∫ ω, (prefixTiltDensity ν ε L ω) ^ 2 ∂inputMeasure μ ν) ≤
      (inputMeasure μ ν).real {ω | D.inputHeight ω m n ∈ B} := by
  let _ := isProbabilityMeasure_prefixInputMeasure (μ := μ) hε L
  let E : Set (InputSite → ℝ) := {ω | D.inputHeight ω m n ∈ B}
  have hE : MeasurableSet E := (D.measurable_inputHeight m n) hB
  let f : ℝ → ℝ := B.indicator 1
  have hf : Measurable f := measurable_const.indicator hB
  have hcom := D.integral_height_prefix_tilt (m := m) hL ε hε f hf
  have hcomp_ind : ∀ ω, f (D.inputHeight ω m n) = E.indicator (1 : (InputSite → ℝ) → ℝ) ω := by
    intro ω
    by_cases h : D.inputHeight ω m n ∈ B <;> simp [f, E, h]
  simp_rw [hcomp_ind] at hcom
  rw [integral_indicator_one hE] at hcom
  obtain ⟨hG2_int, hG2_val⟩ := integrable_and_integral_sq_prefixTiltDensity (μ := μ) ε h2ε L
  have hG2_pos : 0 < ∫ ω, (prefixTiltDensity ν ε L ω) ^ 2 ∂inputMeasure μ ν := by
    rw [hG2_val]; exact Real.exp_pos _
  have hcs := measureReal_ge_sq_div_integral_sq
    (integrable_prefixTiltDensity (μ := μ) ε hε L) hG2_int hG2_pos hE
  rwa [← hcom] at hcs

/-- Cauchy–Schwarz event transfer directly from the common-uniform mixed height
`D.mixedHeight ε L · m n` under `uniformInputMeasure` to the original stationary height
`D.inputHeight · m n` under `inputMeasure μ ν` (`L ≤ n`). -/
theorem measureReal_height_ge_of_mixedHeight
    {m n L : ℕ} (hL : L ≤ n) (ε : ℝ)
    (hε : Integrable (fun y => Real.exp (ε * y)) ν)
    (h2ε : Integrable (fun y => Real.exp ((2 * ε) * y)) ν)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (uniformInputMeasure.real {ω | D.mixedHeight ε L ω m n ∈ B}) ^ 2 /
        (∫ ω, (prefixTiltDensity ν ε L ω) ^ 2 ∂inputMeasure μ ν) ≤
      (inputMeasure μ ν).real {ω | D.inputHeight ω m n ∈ B} := by
  let _ := isProbabilityMeasure_prefixInputMeasure (μ := μ) hε L
  have hmp := measurePreserving_mixedEnvironment (μ := μ) hε L
  have hE : MeasurableSet {ω : InputSite → ℝ | D.inputHeight ω m n ∈ B} :=
    (D.measurable_inputHeight m n) hB
  have hprob_eq :
      uniformInputMeasure.real {ω | D.mixedHeight ε L ω m n ∈ B} =
        (prefixInputMeasure μ ν ε L).real {ω | D.inputHeight ω m n ∈ B} := by
    change uniformInputMeasure.real
        ((mixedEnvironment μ ν ε L) ⁻¹' {ω | D.inputHeight ω m n ∈ B}) = _
    simp only [measureReal_def, hmp.measure_preimage hE.nullMeasurableSet]
  rw [hprob_eq]
  exact D.measureReal_height_ge_of_prefix_tilt hL ε hε h2ε hB

end ConditionalUpdate

end DensityMomentsAndTransfer

end LatticeGrowth
