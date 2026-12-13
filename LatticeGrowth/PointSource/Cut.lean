module

public import LatticeGrowth.PointSource.Field
public import LatticeGrowth.Stationary.BoundaryComparison
public import LatticeGrowth.Stationary.DiniPaths
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Tactic.Linarith

/-!
# Point-source cut coupling and joint path-law independence (`bf:lem:cut`)

This module formalizes Lemma `bf:lem:cut` (`bf:eq:cut`, `eq:family`):
Given a cut displacement `z₀ ∈ ℕ × ℕ` (representing absolute cut vertex `c = o + z₀`) and an
interior tilt `s ∈ 𝒥`:
1. Constructs the cut uniform environment `cutUniformEnv z₀`, which uses the independent boundary
   uniforms `.bottom _`, `.left _` and the bulk uniforms strictly northeast of `c` (`.bulk (z₀.1 + 1 + i) (z₀.2 + 1 + j)`).
2. Proves `measurePreserving_cutUniformEnv`: `cutUniformEnv z₀` preserves `uniformInputMeasure`, so
   the cut stationary field `cutHeight D s z₀` and quenched path measure `cutPathMeasure D hD s z₀`
   have the exact joint law of `(H^{(s,-s)}, Q^{(s,-s)})`.
3. Proves `pointSource_cut_inequality_pointwise` and `ae_pointSource_cut_inequality` (`bf:eq:cut`):
   on the full event of admissible point-source rewards, for every `d ∈ ℕ × ℕ`,
   `H□_{c+d} ≥ Ĥ^{(s,-s)}_d + 𝔼_{Q̂^{(s,-s)}_d}[H□_{c+(τ_X,τ_Y)} - Ĥ^{(s,-s)}_{τ_X,τ_Y}]`.
4. Proves `indepFun_cutPathMeasure_cutLinePointSourceHeights` (`eq:family`): by disjoint coordinate
   subsets of `InputSite`, the entire random quenched path measure `Q̂^{(s,-s)}_d` (and in fact the
   entire cut environment `cutUniformEnv z₀`) is jointly independent of the entire family of
   point-source heights `{H□_{o+w} : w.1 = z₀.1 ∨ w.2 = z₀.2}` along both cut lines through `c`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)

local notation "𝒰" => (volume.restrict (Ioo (0 : ℝ) 1))

local instance : IsProbabilityMeasure 𝒰 := ⟨by simp [Real.volume_Ioo]⟩

/-! ### 1. Cut environment strictly northeast of `c = o + z₀` -/

/-- Relabeling of `InputSite` that keeps fresh independent boundary coordinates `.bottom _`,
`.left _` and shifts bulk coordinates to strictly northeast of `c = o + z₀` (`bf:lem:cut`). -/
@[expose] def cutShiftSite (z₀ : ℕ × ℕ) : InputSite → InputSite
  | .bottom i => .bottom i
  | .left j => .left j
  | .bulk i j => .bulk (z₀.1 + 1 + i) (z₀.2 + 1 + j)

theorem cutShiftSite_injective (z₀ : ℕ × ℕ) : Function.Injective (cutShiftSite z₀) := by
  intro s t h
  cases s <;> cases t <;> simp [cutShiftSite] at h
  · exact congrArg InputSite.bottom h
  · exact congrArg InputSite.left h
  · rcases h with ⟨h1, h2⟩
    exact congrArg₂ InputSite.bulk (by omega) (by omega)

/-- The shifted uniform array feeding the cut stationary field `Ĥ^{(s,-s)}` and path measure
`Q̂^{(s,-s)}` at cut displacement `z₀` (`bf:lem:cut`). -/
@[expose] def cutUniformEnv (z₀ : ℕ × ℕ) (ω : InputSite → ℝ) : InputSite → ℝ :=
  fun site => ω (cutShiftSite z₀ site)

theorem measurable_cutUniformEnv (z₀ : ℕ × ℕ) : Measurable (cutUniformEnv z₀) :=
  Measurable.of_eval fun site => measurable_pi_apply (cutShiftSite z₀ site)

/-- `cutUniformEnv z₀` preserves `uniformInputMeasure`, so all observables of the cut stationary
field have the exact law of the unshifted stationary tilted field (`bf:lem:cut`). -/
theorem measurePreserving_cutUniformEnv (z₀ : ℕ × ℕ) :
    MeasurePreserving (cutUniformEnv z₀) uniformInputMeasure uniformInputMeasure := by
  refine ⟨measurable_cutUniformEnv z₀, ?_⟩
  unfold uniformInputMeasure cutUniformEnv
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : InputSite => 𝒰)
    (cutShiftSite_injective z₀)

/-- Stationary tilted height field `Ĥ^{(s,-s)}` rooted at `c = o + z₀` (`bf:lem:cut`). -/
@[expose] noncomputable def cutHeight (s : ℝ) (z₀ : ℕ × ℕ) (ω : InputSite → ℝ) (d₁ d₂ : ℕ) : ℝ :=
  D.coupledHeight s (-s) (cutUniformEnv z₀ ω) d₁ d₂

/-- Quenched path measure `Q̂^{(s,-s)}_d` of the stationary tilted field rooted at `c = o + z₀`
(`bf:lem:cut`). -/
@[expose] noncomputable def cutPathMeasure [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hD : D.MonotoneOnGaps) (s : ℝ) (z₀ : ℕ × ℕ)
    (ω : InputSite → ℝ) (d₁ d₂ : ℕ) : Measure (UpRightPath d₁ d₂) :=
  D.diniPathMeasure hD s (-s) (cutUniformEnv z₀ ω) d₁ d₂

instance cutPathMeasure_isProbabilityMeasure [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hD : D.MonotoneOnGaps) (s : ℝ) (z₀ : ℕ × ℕ)
    (ω : InputSite → ℝ) (d₁ d₂ : ℕ) :
    IsProbabilityMeasure (D.cutPathMeasure hD s z₀ ω d₁ d₂) := by
  unfold cutPathMeasure diniPathMeasure
  infer_instance

/-- The entire family `{H□_{o+w} : w.1 = z₀.1 ∨ w.2 = z₀.2}` of point-source heights along the
vertical and horizontal lines through `c = o + z₀` (`eq:family`). -/
@[expose] noncomputable def cutLinePointSourceHeights (z₀ : ℕ × ℕ) (ω : InputSite → ℝ) :
    {w : ℕ × ℕ // w.1 = z₀.1 ∨ w.2 = z₀.2} → ℝ :=
  fun w => D.pointSourceHeight ω w.1.1 w.1.2

/-! ### 2. Cut comparison inequality (`bf:eq:cut`) -/

private theorem tilted_inputDomain_of_Ioo_cut [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ω : InputSite → ℝ}
    (hω : ∀ site, ω site ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hν : Integrable (fun y => Real.exp (-s * y)) ν) :
    ∀ p, boundaryQuantileEnvironment
      (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)) ω p ∈ inputDomain μ ν p := by
  let _ := isProbabilityMeasure_tilted hμ
  let _ := isProbabilityMeasure_tilted hν
  intro p
  cases p with
  | bottom i =>
    exact (tilted_absolutelyContinuous μ (fun x => s * x)).support_mono
      (lowerQuantile_mem_support _ (hω (.bottom i)))
  | left j =>
    exact (tilted_absolutelyContinuous ν (fun y => -s * y)).support_mono
      (lowerQuantile_mem_support _ (hω (.left j)))
  | bulk i j => exact hω (.bulk i j)

/-- Pointwise cut comparison (`bf:lem:cut`, `bf:eq:cut`): on any admissible realization where
`ω` has all coordinates in `(0, 1)` and `D.pointSourceInput ω` lies in `inputDomain μ ν`, for any
`s ∈ 𝒥` and `z₀, d ∈ ℕ × ℕ`,
`H□_{o+z₀+d} ≥ Ĥ^{(s,-s)}_d + 𝔼_{Q̂^{(s,-s)}_d}[H□_{o+z₀+τ} - Ĥ^{(s,-s)}_τ]`. -/
theorem pointSource_cut_inequality_pointwise [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hC : D.ConvexOnGaps) {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν)
    {ω : InputSite → ℝ} (hω : ∀ site, ω site ∈ Ioo (0 : ℝ) 1)
    (hps_dom : ∀ site, D.pointSourceInput ω site ∈ inputDomain μ ν site)
    (z₀ : ℕ × ℕ) (d₁ d₂ : ℕ) :
    D.cutHeight s z₀ ω d₁ d₂ +
      (∫ π, (D.pointSourceHeight ω (z₀.1 + π.exit.1) (z₀.2 + π.exit.2) -
        D.cutHeight s z₀ ω π.exit.1 π.exit.2)
        ∂D.cutPathMeasure hC.monotoneOnGaps s z₀ ω d₁ d₂) ≤
      D.pointSourceHeight ω (z₀.1 + d₁) (z₀.2 + d₂) := by
  obtain ⟨hsμ_i, hsν_i⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  have hμ : Integrable (fun x => Real.exp (s * x)) μ :=
    interior_subset (s := integrableExpSet id μ) hsμ_i
  have hν : Integrable (fun y => Real.exp (-s * y)) ν :=
    interior_subset (s := integrableExpSet id ν) hsν_i
  let ξ := boundaryQuantileEnvironment
    (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)) (cutUniformEnv z₀ ω)
  let η := D.translatedEnvironment z₀.1 z₀.2 (D.pointSourceInput ω)
  have hξ_dom : ∀ p, ξ p ∈ inputDomain μ ν p :=
    tilted_inputDomain_of_Ioo_cut (fun site => hω (cutShiftSite z₀ site)) hμ hν
  have hη_dom : ∀ p, η p ∈ inputDomain μ ν p := by
    intro p
    cases p with
    | bottom i =>
      exact (incoming_mem (fun a => D.pointSourceInput ω (.bottom a))
        (fun b => D.pointSourceInput ω (.left b))
        (fun a b => D.theta (D.pointSourceInput ω (.bulk a b)))
        (fun a => hps_dom (.bottom a)) (fun b => hps_dom (.left b))
        (D.preservesEdges (fun a b => D.pointSourceInput ω (.bulk a b))
          (fun a b => hps_dom (.bulk a b))) (z₀.1 + i) z₀.2).1
    | left j =>
      exact (incoming_mem (fun a => D.pointSourceInput ω (.bottom a))
        (fun b => D.pointSourceInput ω (.left b))
        (fun a b => D.theta (D.pointSourceInput ω (.bulk a b)))
        (fun a => hps_dom (.bottom a)) (fun b => hps_dom (.left b))
        (D.preservesEdges (fun a b => D.pointSourceInput ω (.bulk a b))
          (fun a b => hps_dom (.bulk a b))) z₀.1 (z₀.2 + j)).2
    | bulk i j => exact hps_dom (.bulk (z₀.1 + i) (z₀.2 + j))
  have hbulk : ∀ i j, ξ (.bulk i j) = η (.bulk i j) := by
    intro i j
    simp only [ξ, η, boundaryQuantileEnvironment, boundaryQuantile, id_eq, cutUniformEnv,
      cutShiftSite, translatedEnvironment, pointSourceInput, Nat.add_right_comm]
  have hcmp := (D.path_boundary_comparison hC hξ_dom hη_dom hbulk d₁ d₂).1
  have hrec (a b : ℕ) :
      D.inputHeight η a b =
        D.pointSourceHeight ω (z₀.1 + a) (z₀.2 + b) - D.pointSourceHeight ω z₀.1 z₀.2 :=
    (congrFun (congrFun (D.recentered_height_eq z₀.1 z₀.2 (D.pointSourceInput ω)) a) b).symm
  have hQ_eq : quenchedPathMeasure (D.transitionField (D.diniRoute hC.monotoneOnGaps) ξ) d₁ d₂ =
      D.cutPathMeasure hC.monotoneOnGaps s z₀ ω d₁ d₂ := by
    rfl
  have hHξ (a b : ℕ) : D.inputHeight ξ a b = D.cutHeight s z₀ ω a b := rfl
  rw [hQ_eq] at hcmp
  simp_rw [hrec, hHξ] at hcmp
  have hsplit :
      (∫ π, ((D.pointSourceHeight ω (z₀.1 + π.exit.1) (z₀.2 + π.exit.2) -
          D.pointSourceHeight ω z₀.1 z₀.2) - D.cutHeight s z₀ ω π.exit.1 π.exit.2)
        ∂D.cutPathMeasure hC.monotoneOnGaps s z₀ ω d₁ d₂) =
      (∫ π, (D.pointSourceHeight ω (z₀.1 + π.exit.1) (z₀.2 + π.exit.2) -
          D.cutHeight s z₀ ω π.exit.1 π.exit.2)
        ∂D.cutPathMeasure hC.monotoneOnGaps s z₀ ω d₁ d₂) -
      D.pointSourceHeight ω z₀.1 z₀.2 := by
    have hfun :
        (fun π : UpRightPath d₁ d₂ =>
          (D.pointSourceHeight ω (z₀.1 + π.exit.1) (z₀.2 + π.exit.2) -
            D.pointSourceHeight ω z₀.1 z₀.2) - D.cutHeight s z₀ ω π.exit.1 π.exit.2) =
        fun π =>
          (D.pointSourceHeight ω (z₀.1 + π.exit.1) (z₀.2 + π.exit.2) -
            D.cutHeight s z₀ ω π.exit.1 π.exit.2) - D.pointSourceHeight ω z₀.1 z₀.2 := by
      funext π; ring
    rw [hfun, integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
      probReal_univ, one_smul]
  rw [hsplit] at hcmp
  linarith

/-- Almost-sure cut comparison (`bf:lem:cut`, `bf:eq:cut`) simultaneously for all `z₀, d ∈ ℕ × ℕ`
on one full event under `uniformInputMeasure`. -/
theorem ae_pointSource_cut_inequality [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hC : D.ConvexOnGaps) (hBI : D.BoundaryIntegrable) {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) :
    ∀ᵐ ω ∂uniformInputMeasure, ∀ (z₀ : ℕ × ℕ) (d₁ d₂ : ℕ),
      D.cutHeight s z₀ ω d₁ d₂ +
        (∫ π, (D.pointSourceHeight ω (z₀.1 + π.exit.1) (z₀.2 + π.exit.2) -
          D.cutHeight s z₀ ω π.exit.1 π.exit.2)
          ∂D.cutPathMeasure hC.monotoneOnGaps s z₀ ω d₁ d₂) ≤
        D.pointSourceHeight ω (z₀.1 + d₁) (z₀.2 + d₂) := by
  filter_upwards [D.ae_pointSource_admissible hBI] with ω ⟨hω, _, _, hps_dom⟩ z₀ d₁ d₂
  exact D.pointSource_cut_inequality_pointwise hC hs hω hps_dom z₀ d₁ d₂

/-! ### 3. Joint independence of the entire quenched path law from the cut-line family (`eq:family`) -/

private def cutNorthEastSites (z₀ : ℕ × ℕ) : Set InputSite :=
  range (cutShiftSite z₀)

private def cutSouthWestSites (z₀ : ℕ × ℕ) : Set InputSite :=
  {site | ∃ a b : ℕ, site = .bulk a b ∧ (a ≤ z₀.1 ∨ b ≤ z₀.2)}

private theorem disjoint_cutSites (z₀ : ℕ × ℕ) :
    Disjoint (cutNorthEastSites z₀) (cutSouthWestSites z₀) := by
  rw [Set.disjoint_left]
  rintro site ⟨s', rfl⟩ ⟨a, b, heq, hab⟩
  cases s' with
  | bottom i => simp [cutShiftSite] at heq
  | left j => simp [cutShiftSite] at heq
  | bulk i j =>
    simp only [cutShiftSite, InputSite.bulk.injEq] at heq
    omega

private theorem pointSourceHeight_eq_restrict_cutSouthWest (z₀ : ℕ × ℕ)
    {w₁ w₂ : ℕ} (hw : w₁ = z₀.1 ∨ w₂ = z₀.2) (ω η : InputSite → ℝ)
    (heq : ∀ site ∈ cutSouthWestSites z₀, ω site = η site) :
    D.pointSourceHeight ω w₁ w₂ = D.pointSourceHeight η w₁ w₂ := by
  unfold pointSourceHeight inputHeight heightField
  refine height_eq_of_eq_on_rectangle w₁ w₂ ?_ ?_ ?_
  · intro i _
    have hmem : InputSite.bulk (i + 1) 0 ∈ cutSouthWestSites z₀ :=
      ⟨i + 1, 0, rfl, Or.inr (Nat.zero_le _)⟩
    simp only [pointSourceInput, heq _ hmem]
  · intro j _
    have hmem : InputSite.bulk 0 (j + 1) ∈ cutSouthWestSites z₀ :=
      ⟨0, j + 1, rfl, Or.inl (Nat.zero_le _)⟩
    simp only [pointSourceInput, heq _ hmem]
  · intro i hi j hj
    have hmem : InputSite.bulk (i + 1) (j + 1) ∈ cutSouthWestSites z₀ := by
      refine ⟨i + 1, j + 1, rfl, ?_⟩
      rcases hw with rfl | rfl
      · exact Or.inl hi
      · exact Or.inr hj
    simp only [pointSourceInput, heq _ hmem]

/-- The entire cut uniform environment `cutUniformEnv z₀` is jointly independent of the entire
family of point-source heights along both cut lines through `c = o + z₀` (`bf:lem:cut`,
`eq:family`). -/
theorem indepFun_cutUniformEnv_cutLinePointSourceHeights (hD : D.MonotoneOnGaps) (z₀ : ℕ × ℕ) :
    IndepFun (cutUniformEnv z₀) (D.cutLinePointSourceHeights z₀) uniformInputMeasure := by
  have hi : iIndepFun (fun (s : InputSite) (ω : InputSite → ℝ) => ω s) uniformInputMeasure := by
    unfold uniformInputMeasure
    exact iIndepFun_infinitePi (P := fun _ : InputSite => 𝒰) (X := fun _ x => x)
      (fun _ => measurable_id)
  have hind_set := hi.indepFun_set (cutNorthEastSites z₀) (cutSouthWestSites z₀)
    (disjoint_cutSites z₀) (fun s => measurable_pi_apply s)
  let fA : (↥(cutNorthEastSites z₀) → ℝ) → (InputSite → ℝ) :=
    fun x site => x ⟨cutShiftSite z₀ site, mem_range_self site⟩
  have hfA_meas : Measurable fA :=
    Measurable.of_eval fun site =>
      measurable_pi_apply (⟨cutShiftSite z₀ site, mem_range_self site⟩ : ↥(cutNorthEastSites z₀))
  classical
  let extB : (↥(cutSouthWestSites z₀) → ℝ) → (InputSite → ℝ) :=
    fun x site => if h : site ∈ cutSouthWestSites z₀ then x ⟨site, h⟩ else 0
  have hextB_meas : Measurable extB := by
    refine Measurable.of_eval fun site => ?_
    by_cases h : site ∈ cutSouthWestSites z₀
    · simp only [extB, h, ↓reduceDIte]
      exact measurable_pi_apply (⟨site, h⟩ : ↥(cutSouthWestSites z₀))
    · simp only [extB, h, ↓reduceDIte]
      exact measurable_const
  let fB : (↥(cutSouthWestSites z₀) → ℝ) → ({w : ℕ × ℕ // w.1 = z₀.1 ∨ w.2 = z₀.2} → ℝ) :=
    fun x w => D.pointSourceHeight (extB x) w.1.1 w.1.2
  have hfB_meas : Measurable fB :=
    Measurable.of_eval fun w => (D.measurable_pointSourceHeight hD w.1.1 w.1.2).comp hextB_meas
  have hcomp := hind_set.comp hfA_meas hfB_meas
  have hL : (fA ∘ fun ω (s : ↥(cutNorthEastSites z₀)) => ω s.1) = cutUniformEnv z₀ := by
    funext ω site; rfl
  have hR : (fB ∘ fun ω (s : ↥(cutSouthWestSites z₀)) => ω s.1) = D.cutLinePointSourceHeights z₀ := by
    funext ω w
    exact (D.pointSourceHeight_eq_restrict_cutSouthWest z₀ w.2 ω
      (extB fun s => ω s.1) fun site hs => by simp [extB, hs]).symm
  rwa [hL, hR] at hcomp

/-- Measurability of the map sending an environment `ω` to the quenched path measure
`D.diniPathMeasure hD a b ω d₁ d₂ : Measure (UpRightPath d₁ d₂)`. -/
theorem measurable_diniPathMeasure [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hD : D.MonotoneOnGaps) (a b : ℝ) (d₁ d₂ : ℕ) :
    Measurable (fun ω => D.diniPathMeasure hD a b ω d₁ d₂) := by
  refine Measure.measurable_of_measurable_coe _ fun s _ => ?_
  have hmeas_real : Measurable (fun ω => (D.diniPathMeasure hD a b ω d₁ d₂).real s) := by
    have heq : (fun ω => (D.diniPathMeasure hD a b ω d₁ d₂).real s) =
        fun ω => ∫ π, s.indicator (1 : UpRightPath d₁ d₂ → ℝ) π
          ∂D.diniPathMeasure hD a b ω d₁ d₂ := by
      funext ω
      exact (integral_indicator_one (MeasurableSet.of_discrete (s := s))).symm
    rw [heq]
    exact (measurable_integral_quenchedPathMeasure _).comp
      ((D.measurable_transitionField (measurable_diniRoute hD)).comp
        (Measurable.of_eval fun site => by
          cases site with
          | bottom i => exact (measurable_lowerQuantile _).comp (measurable_pi_apply _)
          | left j => exact (measurable_lowerQuantile _).comp (measurable_pi_apply _)
          | bulk i j => exact measurable_pi_apply _))
  have heq_enn : (fun ω => D.diniPathMeasure hD a b ω d₁ d₂ s) =
      fun ω => ENNReal.ofReal ((D.diniPathMeasure hD a b ω d₁ d₂).real s) := by
    funext ω
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [heq_enn]
  exact hmeas_real.ennreal_ofReal

/-- Joint independence (`bf:lem:cut`, `eq:family`): the entire random quenched path measure
`Q̂^{(s,-s)}_d` (as a `Measure (UpRightPath d₁ d₂)`-valued random variable) is independent of the
entire joint family `{H□_{o+w} : w.1 = z₀.1 ∨ w.2 = z₀.2}` of point-source heights along both lines
through `c = o + z₀`. -/
theorem indepFun_cutPathMeasure_cutLinePointSourceHeights [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hD : D.MonotoneOnGaps)
    (s : ℝ) (z₀ : ℕ × ℕ) (d₁ d₂ : ℕ) :
    IndepFun (fun ω => D.cutPathMeasure hD s z₀ ω d₁ d₂)
      (D.cutLinePointSourceHeights z₀) uniformInputMeasure :=
  (D.indepFun_cutUniformEnv_cutLinePointSourceHeights hD z₀).comp
    (D.measurable_diniPathMeasure hD s (-s) d₁ d₂) measurable_id

/-- Consequence of `indepFun_cutPathMeasure_cutLinePointSourceHeights`: for every exit vertex
`e = (e₁, e₂)` on the axes (`e₁ = 0 ∨ e₂ = 0`), the quenched exit probability
`Q̂^{(s,-s)}_d(τ = e)` is independent of `H□_{o + z₀ + e}`. -/
theorem indepFun_cutPathMeasure_exit_pointSourceHeight [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hD : D.MonotoneOnGaps)
    (s : ℝ) (z₀ : ℕ × ℕ) (d₁ d₂ : ℕ) {e : ℕ × ℕ} (he : e.1 = 0 ∨ e.2 = 0) :
    IndepFun
      (fun ω => (D.cutPathMeasure hD s z₀ ω d₁ d₂).real {π | π.exit = e})
      (fun ω => D.pointSourceHeight ω (z₀.1 + e.1) (z₀.2 + e.2))
      uniformInputMeasure := by
  have hw_mem : (z₀.1 + e.1) = z₀.1 ∨ (z₀.2 + e.2) = z₀.2 := by
    rcases he with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hmeas_prob : Measurable (fun (Q : Measure (UpRightPath d₁ d₂)) =>
      Q.real {π : UpRightPath d₁ d₂ | π.exit = e}) :=
    ENNReal.measurable_toReal.comp (Measure.measurable_coe MeasurableSet.of_discrete)
  exact (D.indepFun_cutPathMeasure_cutLinePointSourceHeights hD s z₀ d₁ d₂).comp
    hmeas_prob (measurable_pi_apply ⟨(z₀.1 + e.1, z₀.2 + e.2), hw_mem⟩)

end LatticeGrowth.ConditionalUpdate
