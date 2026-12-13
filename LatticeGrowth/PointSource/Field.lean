module

public import LatticeGrowth.KPZ.TiltSeparation
public import LatticeGrowth.Model.BoundaryCoupling
public import LatticeGrowth.Model.HeightMonotonicity
public import LatticeGrowth.Model.StationaryTilts
public import LatticeGrowth.Stationary.BoundaryComparison
public import LatticeGrowth.Stationary.Moments
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Point-source rewards, boundary integrability, height field, and stationary domination

This module formalizes Section `sec:BI` (`eq:aubu_def`, Assumption `BI`, `bf:eq:rewards`,
Definition `def:point-source`, `eq:point-source-recursion`, `eq:point-source-local-lower`,
`eq:point-source-increment-comparison`, and Proposition `bf:prop:domination`):

1. Defines the extended reward infima `rewardA_ereal` and `rewardB_ereal` over attainable gaps
   `S = gapSet μ.support ν.support` in `EReal`, proves measurability under `(M)` via continuity on
   `S` and a countable dense subset, and defines their real parts `rewardA` and `rewardB`.
2. Formulates Assumption `BI` (`BoundaryIntegrable`) with genuine almost-sure finiteness witnesses
   (`≠ ⊥ ∧ ≠ ⊤` under `Unif(0, 1)`) together with finite second moments (`MemLp _ 2`), and deduces
   pointwise support membership `rewardA u ∈ μ.support` and `rewardB u ∈ ν.support`.
3. Constructs the point-source field `pointSourceHeight` on displacement coordinates `z ∈ ℕ × ℕ`
   (corresponding to absolute site `o + z = (1 + z.1, 1 + z.2)`), its absolute-coordinate version
   `pointSourceAbsHeight`, and its extended version `pointSourceHeightEReal` taking `-∞` (`⊥`) on
   the exterior axes `m = 0` or `n = 0`, verifying `H□_{1,1} = 0`, unused `U_{1,1}`, first-row and
   first-column sums starting at index `2`, and the interior recursion (`def:point-source`).
4. Proves the common-bulk stationary domination `H□_{o+z} ≤ H^{(s,-s)}_{o+z} - H^{(s,-s)}_o` on
   one full event for all `z ∈ ℕ × ℕ`, the shifted field law identity, the reward mean bounds
   `𝔼[a_U] ≤ K_μ'(s)` and `𝔼[b_U] ≤ K_ν'(-s)`, square integrability `MemLp _ 2`, and the coarse
   quadratic second-moment bound `𝔼[(H□_{o+z})^2] ≤ C |z|_1^2` (`bf:prop:domination`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)

local notation "𝒰" => (volume.restrict (Ioo (0 : ℝ) 1))
local notation "S" => gapSet μ.support ν.support

local instance : IsProbabilityMeasure 𝒰 := ⟨by simp [Real.volume_Ioo]⟩

/-! ### 1. Extended boundary rewards and Assumption `BI` (`eq:aubu_def`, `BI`) -/

/-- Extended horizontal first-row reward `𝔞_u = inf_{v ∈ S} θ_u(v)` (`eq:aubu_def`). -/
@[expose] noncomputable def rewardA_ereal (u : ℝ) : EReal :=
  ⨅ v ∈ S, (D.theta u v : EReal)

/-- Extended vertical first-column reward `𝔟_u = inf_{v ∈ S} (θ_u(v) - v)` (`eq:aubu_def`). -/
@[expose] noncomputable def rewardB_ereal (u : ℝ) : EReal :=
  ⨅ v ∈ S, ((D.theta u v - v : ℝ) : EReal)

/-- Real-valued horizontal reward `𝔞_u`, valid whenever `rewardA_ereal D u` is finite. -/
@[expose] noncomputable def rewardA (u : ℝ) : ℝ :=
  (D.rewardA_ereal u).toReal

/-- Real-valued vertical reward `𝔟_u`, valid whenever `rewardB_ereal D u` is finite. -/
@[expose] noncomputable def rewardB (u : ℝ) : ℝ :=
  (D.rewardB_ereal u).toReal

/-- Assumption `BI` (`bf:eq:rewards`): for `U ~ Unif(0, 1)`, the extended boundary reward infima
`𝔞_U` and `𝔟_U` are almost surely finite (`≠ ⊥ ∧ ≠ ⊤`) and have finite second moments. -/
structure BoundaryIntegrable : Prop where
  ae_finite_a : ∀ᵐ u ∂𝒰, D.rewardA_ereal u ≠ ⊥ ∧ D.rewardA_ereal u ≠ ⊤
  ae_finite_b : ∀ᵐ u ∂𝒰, D.rewardB_ereal u ≠ ⊥ ∧ D.rewardB_ereal u ≠ ⊤
  memLp_a : MemLp D.rewardA 2 𝒰
  memLp_b : MemLp D.rewardB 2 𝒰

private theorem gapSet_nonempty [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (gapSet μ.support ν.support).Nonempty := by
  have hμ : μ.support.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : μ Set.univ = 0 := by
      have := μ.measure_compl_support
      rw [h, compl_empty] at this
      exact this
    exact (IsProbabilityMeasure.measure_univ (μ := μ) ▸ h0 |> zero_ne_one.symm)
  have hν : ν.support.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : ν Set.univ = 0 := by
      have := ν.measure_compl_support
      rw [h, compl_empty] at this
      exact this
    exact (IsProbabilityMeasure.measure_univ (μ := ν) ▸ h0 |> zero_ne_one.symm)
  obtain ⟨x, hx⟩ := hμ
  obtain ⟨y, hy⟩ := hν
  rw [gapSet_eq_image_sub]
  exact ⟨x - y, (x, y), ⟨hx, hy⟩, rfl⟩

theorem rewardA_ereal_ne_top [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (u : ℝ) :
    D.rewardA_ereal u ≠ ⊤ := by
  obtain ⟨v₀, hv₀⟩ := gapSet_nonempty (μ := μ) (ν := ν)
  have hle : D.rewardA_ereal u ≤ (D.theta u v₀ : EReal) :=
    iInf₂_le (f := fun v (_ : v ∈ S) => (D.theta u v : EReal)) v₀ hv₀
  exact ne_of_lt (hle.trans_lt (EReal.coe_lt_top _))

theorem rewardB_ereal_ne_top [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (u : ℝ) :
    D.rewardB_ereal u ≠ ⊤ := by
  obtain ⟨v₀, hv₀⟩ := gapSet_nonempty (μ := μ) (ν := ν)
  have hle : D.rewardB_ereal u ≤ ((D.theta u v₀ - v₀ : ℝ) : EReal) :=
    iInf₂_le (f := fun v (_ : v ∈ S) => ((D.theta u v - v : ℝ) : EReal)) v₀ hv₀
  exact ne_of_lt (hle.trans_lt (EReal.coe_lt_top _))

theorem coe_rewardA {u : ℝ} (hbot : D.rewardA_ereal u ≠ ⊥) (htop : D.rewardA_ereal u ≠ ⊤) :
    (D.rewardA u : EReal) = D.rewardA_ereal u :=
  EReal.coe_toReal htop hbot

theorem coe_rewardB {u : ℝ} (hbot : D.rewardB_ereal u ≠ ⊥) (htop : D.rewardB_ereal u ≠ ⊤) :
    (D.rewardB u : EReal) = D.rewardB_ereal u :=
  EReal.coe_toReal htop hbot

/-- Pointwise lower bound `𝔞_u ≤ θ_u(v)` for every attainable gap `v ∈ S`, when `𝔞_u` is finite
(`eq:aubu_def`). -/
theorem rewardA_le_theta {u v : ℝ} (hbot : D.rewardA_ereal u ≠ ⊥) (htop : D.rewardA_ereal u ≠ ⊤)
    (hv : v ∈ S) : D.rewardA u ≤ D.theta u v := by
  have hle : (D.rewardA u : EReal) ≤ (D.theta u v : EReal) := by
    rw [D.coe_rewardA hbot htop]
    exact iInf₂_le (f := fun w (_ : w ∈ S) => (D.theta u w : EReal)) v hv
  exact EReal.coe_le_coe_iff.mp hle

/-- Pointwise lower bound `𝔟_u ≤ θ_u(v) - v` for every attainable gap `v ∈ S`, when `𝔟_u` is finite
(`eq:aubu_def`). -/
theorem rewardB_le_theta_sub {u v : ℝ} (hbot : D.rewardB_ereal u ≠ ⊥)
    (htop : D.rewardB_ereal u ≠ ⊤) (hv : v ∈ S) :
    D.rewardB u ≤ D.theta u v - v := by
  have hle : (D.rewardB u : EReal) ≤ ((D.theta u v - v : ℝ) : EReal) := by
    rw [D.coe_rewardB hbot htop]
    exact iInf₂_le (f := fun w (_ : w ∈ S) => ((D.theta u w - w : ℝ) : EReal)) v hv
  exact EReal.coe_le_coe_iff.mp hle

/-- Whenever `u ∈ (0, 1)` and `𝔞_u` is finite, `𝔞_u ∈ supp μ` (`eq:reward-supports`). -/
theorem rewardA_mem_support {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hbot : D.rewardA_ereal u ≠ ⊥) (htop : D.rewardA_ereal u ≠ ⊤) :
    D.rewardA u ∈ μ.support := by
  rw [← μ.isClosed_support.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hlt : D.rewardA_ereal u < ((D.rewardA u + ε : ℝ) : EReal) := by
    rw [← D.coe_rewardA hbot htop]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hex : ∃ v ∈ S, (D.theta u v : EReal) < ((D.rewardA u + ε : ℝ) : EReal) := by
    by_contra h
    push Not at h
    have hge : ((D.rewardA u + ε : ℝ) : EReal) ≤ D.rewardA_ereal u :=
      le_iInf₂ fun v hv => h v hv
    exact not_lt_of_ge hge hlt
  obtain ⟨v, hv, htv⟩ := hex
  refine ⟨D.theta u v, (D.pair_mem_supports hu hv).1, ?_⟩
  have h1 : D.rewardA u ≤ D.theta u v := D.rewardA_le_theta hbot htop hv
  have h2 : D.theta u v < D.rewardA u + ε := EReal.coe_lt_coe_iff.mp htv
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

/-- Whenever `u ∈ (0, 1)` and `𝔟_u` is finite, `𝔟_u ∈ supp ν` (`eq:reward-supports`). -/
theorem rewardB_mem_support {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hbot : D.rewardB_ereal u ≠ ⊥) (htop : D.rewardB_ereal u ≠ ⊤) :
    D.rewardB u ∈ ν.support := by
  rw [← ν.isClosed_support.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hlt : D.rewardB_ereal u < ((D.rewardB u + ε : ℝ) : EReal) := by
    rw [← D.coe_rewardB hbot htop]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hex : ∃ v ∈ S, ((D.theta u v - v : ℝ) : EReal) < ((D.rewardB u + ε : ℝ) : EReal) := by
    by_contra h
    push Not at h
    have hge : ((D.rewardB u + ε : ℝ) : EReal) ≤ D.rewardB_ereal u :=
      le_iInf₂ fun v hv => h v hv
    exact not_lt_of_ge hge hlt
  obtain ⟨v, hv, htv⟩ := hex
  refine ⟨D.theta u v - v, (D.pair_mem_supports hu hv).2, ?_⟩
  have h1 : D.rewardB u ≤ D.theta u v - v := D.rewardB_le_theta_sub hbot htop hv
  have h2 : D.theta u v - v < D.rewardB u + ε := EReal.coe_lt_coe_iff.mp htv
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

private theorem continuousOn_theta_of_monotone (hD : D.MonotoneOnGaps) (u : ℝ) :
    ContinuousOn (fun v => D.theta u v) S := by
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · intro v hv
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun w hw hdw => ?_⟩
    rw [Real.dist_eq] at hdw ⊢
    rcases lt_trichotomy v w with hlt | rfl | hgt
    · have h := hD u hu v hv w hw hlt
      have hvw : |w - v| = w - v := abs_of_nonneg (sub_nonneg.mpr hlt.le)
      rw [abs_of_nonneg h.1]
      linarith [h.2]
    · simpa using hε
    · have h := hD u hu w hw v hv hgt
      have hvw : |w - v| = v - w := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt.le)]
      rw [abs_sub_comm, abs_of_nonneg h.1]
      linarith [h.2]
  · have hconst : ∀ v, D.theta u v = 0 := fun v => lowerQuantile_of_notMem (D.kernel v) hu
    simp_rw [hconst]
    exact continuousOn_const

private theorem iInf_eq_iInf_dense {f : ℝ → ℝ} (hf : ContinuousOn f S)
    {D₀ : Set ℝ} (hD₀_sub : D₀ ⊆ S) (hD₀_dense : S ⊆ closure D₀) :
    (⨅ v ∈ S, (f v : EReal)) = ⨅ v ∈ D₀, (f v : EReal) := by
  apply le_antisymm
  · exact le_iInf₂ fun v hv => iInf₂_le (f := fun w (_ : w ∈ S) => (f w : EReal)) v (hD₀_sub hv)
  · refine le_iInf₂ fun v hv => ?_
    have hv_cl : v ∈ closure D₀ := hD₀_dense hv
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hv_cl
    have hf_lim : Tendsto (fun n => f (seq n)) atTop (𝓝 (f v)) :=
      (hf v hv).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (Eventually.of_forall fun n => hD₀_sub (hseq_mem n)))
    have hE_lim : Tendsto (fun n => (f (seq n) : EReal)) atTop (𝓝 (f v : EReal)) :=
      (continuous_coe_real_ereal.tendsto (f v)).comp hf_lim
    exact ge_of_tendsto hE_lim (Eventually.of_forall fun n =>
      iInf₂_le (f := fun w (_ : w ∈ D₀) => (f w : EReal)) (seq n) (hseq_mem n))

/-- Under `(M)`, the extended horizontal reward `rewardA_ereal` is Borel measurable (`eq:aubu_def`). -/
theorem measurable_rewardA_ereal (hD : D.MonotoneOnGaps) : Measurable D.rewardA_ereal := by
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense (↥S)
  let T : Set ℝ := Subtype.val '' D₀
  have hT_sub : T ⊆ S := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hT_cnt : T.Countable := hD₀_cnt.image Subtype.val
  have hT_dense : S ⊆ closure T := by
    intro v hv
    have hcl : (⟨v, hv⟩ : ↥S) ∈ closure D₀ := hD₀_dense ⟨v, hv⟩
    exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨v, hv⟩, hcl, rfl⟩
  have heq : D.rewardA_ereal = fun u => ⨅ x : T, (D.theta u x.1 : EReal) := by
    funext u
    rw [rewardA_ereal, iInf_eq_iInf_dense (D.continuousOn_theta_of_monotone hD u) hT_sub hT_dense]
    simp [iInf_subtype']
  rw [heq]
  have : Countable T := hT_cnt.to_subtype
  refine Measurable.iInf fun x => ?_
  exact continuous_coe_real_ereal.measurable.comp
    (D.measurable_theta.comp (measurable_id.prodMk measurable_const))

/-- Under `(M)`, the extended vertical reward `rewardB_ereal` is Borel measurable (`eq:aubu_def`). -/
theorem measurable_rewardB_ereal (hD : D.MonotoneOnGaps) : Measurable D.rewardB_ereal := by
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense (↥S)
  let T : Set ℝ := Subtype.val '' D₀
  have hT_sub : T ⊆ S := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hT_cnt : T.Countable := hD₀_cnt.image Subtype.val
  have hT_dense : S ⊆ closure T := by
    intro v hv
    have hcl : (⟨v, hv⟩ : ↥S) ∈ closure D₀ := hD₀_dense ⟨v, hv⟩
    exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨v, hv⟩, hcl, rfl⟩
  have heq : D.rewardB_ereal = fun u => ⨅ x : T, ((D.theta u x.1 - x.1 : ℝ) : EReal) := by
    funext u
    have hcont : ContinuousOn (fun v => D.theta u v - v) S :=
      (D.continuousOn_theta_of_monotone hD u).sub continuousOn_id
    rw [rewardB_ereal, iInf_eq_iInf_dense hcont hT_sub hT_dense]
    simp [iInf_subtype']
  rw [heq]
  have : Countable T := hT_cnt.to_subtype
  refine Measurable.iInf fun x => ?_
  exact continuous_coe_real_ereal.measurable.comp
    ((D.measurable_theta.comp (measurable_id.prodMk measurable_const)).sub measurable_const)

/-- Under `(M)`, the real-valued horizontal reward `rewardA` is Borel measurable. -/
theorem measurable_rewardA (hD : D.MonotoneOnGaps) : Measurable D.rewardA :=
  measurable_ereal_toReal.comp (D.measurable_rewardA_ereal hD)

/-- Under `(M)`, the real-valued vertical reward `rewardB` is Borel measurable. -/
theorem measurable_rewardB (hD : D.MonotoneOnGaps) : Measurable D.rewardB :=
  measurable_ereal_toReal.comp (D.measurable_rewardB_ereal hD)

/-- Under `(M)`, `BoundaryIntegrable` is equivalent to almost-sure finiteness of both extended
infima together with `𝔼[𝔞_U^2 + 𝔟_U^2] < ∞` (`BI`, `bf:eq:rewards`). -/
theorem boundaryIntegrable_iff_integrable_sq_add (hD : D.MonotoneOnGaps) :
    D.BoundaryIntegrable ↔
      (∀ᵐ u ∂𝒰, D.rewardA_ereal u ≠ ⊥ ∧ D.rewardA_ereal u ≠ ⊤) ∧
      (∀ᵐ u ∂𝒰, D.rewardB_ereal u ≠ ⊥ ∧ D.rewardB_ereal u ≠ ⊤) ∧
      Integrable (fun u => (D.rewardA u) ^ 2 + (D.rewardB u) ^ 2) 𝒰 := by
  constructor
  · intro hBI
    exact ⟨hBI.ae_finite_a, hBI.ae_finite_b,
      hBI.memLp_a.integrable_sq.add hBI.memLp_b.integrable_sq⟩
  · rintro ⟨hfa, hfb, hint⟩
    have ha_sq : Integrable (fun u => (D.rewardA u) ^ 2) 𝒰 :=
      hint.mono' ((D.measurable_rewardA hD).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          linarith [sq_nonneg (D.rewardB u)])
    have hb_sq : Integrable (fun u => (D.rewardB u) ^ 2) 𝒰 :=
      hint.mono' ((D.measurable_rewardB hD).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          linarith [sq_nonneg (D.rewardA u)])
    exact ⟨hfa, hfb,
      (memLp_two_iff_integrable_sq (D.measurable_rewardA hD).aestronglyMeasurable).mpr ha_sq,
      (memLp_two_iff_integrable_sq (D.measurable_rewardB hD).aestronglyMeasurable).mpr hb_sq⟩

/-! ### 2. Point-source environment and height field (`def:point-source`) -/

/-- Shifted input array for the point-source field `H□` based at `o = (1, 1)` (`def:point-source`).
On `ω : InputSite → ℝ`, `.bulk i j` represents the manuscript's `U_{i+1, j+1}` (for `i, j ≥ 0`).
Thus:
- `.bottom i` carries `𝔞_{U_{i+2, 1}} = rewardA (ω (.bulk (i + 1) 0))`;
- `.left j` carries `𝔟_{U_{1, j+2}} = rewardB (ω (.bulk 0 (j + 1)))`;
- `.bulk i j` carries `U_{i+2, j+2} = ω (.bulk (i + 1) (j + 1))`.
Neither `ω (.bottom _)`, `ω (.left _)`, nor `ω (.bulk 0 0)` (`U_{1,1}`) is used. -/
@[expose] noncomputable def pointSourceInput (ω : InputSite → ℝ) : InputSite → ℝ
  | .bottom i => D.rewardA (ω (.bulk (i + 1) 0))
  | .left j => D.rewardB (ω (.bulk 0 (j + 1)))
  | .bulk i j => ω (.bulk (i + 1) (j + 1))

/-- The point-source height field `H□_{o + (z₁, z₂)}` in displacement coordinates `z₁, z₂ : ℕ`
from `o = (1, 1)` (`def:point-source`). -/
@[expose] noncomputable def pointSourceHeight (ω : InputSite → ℝ) (z₁ z₂ : ℕ) : ℝ :=
  D.inputHeight (D.pointSourceInput ω) z₁ z₂

/-- The real-valued point-source height field in absolute lattice coordinates `(m, n) ∈ ℕ × ℕ`,
equal to `H□_{m,n} = pointSourceHeight ω (m - 1) (n - 1)` for `m, n ≥ 1` and `0` on the exterior
axes (`def:point-source`). -/
@[expose] noncomputable def pointSourceAbsHeight (ω : InputSite → ℝ) (m n : ℕ) : ℝ :=
  if 1 ≤ m ∧ 1 ≤ n then D.pointSourceHeight ω (m - 1) (n - 1) else 0

/-- The extended point-source height field `H□_{m,n} ∈ EReal` in absolute coordinates `(m, n) ∈ ℕ × ℕ`,
taking value `⊥` (`-∞`) on the exterior axes `m = 0` or `n = 0` and `(H□_{o+(m-1,n-1)} : EReal)` for
`m, n ≥ 1` (`def:point-source`). -/
@[expose] noncomputable def pointSourceHeightEReal (ω : InputSite → ℝ) (m n : ℕ) : EReal :=
  if 1 ≤ m ∧ 1 ≤ n then (D.pointSourceHeight ω (m - 1) (n - 1) : EReal) else ⊥

@[simp] theorem pointSourceHeight_zero_zero (ω : InputSite → ℝ) :
    D.pointSourceHeight ω 0 0 = 0 := by
  simp [pointSourceHeight, inputHeight, heightField]

@[simp] theorem pointSourceAbsHeight_one_one (ω : InputSite → ℝ) :
    D.pointSourceAbsHeight ω 1 1 = 0 := by
  simp [pointSourceAbsHeight]

@[simp] theorem pointSourceAbsHeight_shift (ω : InputSite → ℝ) (z₁ z₂ : ℕ) :
    D.pointSourceAbsHeight ω (1 + z₁) (1 + z₂) = D.pointSourceHeight ω z₁ z₂ := by
  simp [pointSourceAbsHeight]

@[simp] theorem pointSourceHeightEReal_zero_left (ω : InputSite → ℝ) (n : ℕ) :
    D.pointSourceHeightEReal ω 0 n = ⊥ := by
  simp [pointSourceHeightEReal]

@[simp] theorem pointSourceHeightEReal_zero_right (ω : InputSite → ℝ) (m : ℕ) :
    D.pointSourceHeightEReal ω m 0 = ⊥ := by
  simp [pointSourceHeightEReal]

@[simp] theorem pointSourceHeightEReal_shift (ω : InputSite → ℝ) (z₁ z₂ : ℕ) :
    D.pointSourceHeightEReal ω (1 + z₁) (1 + z₂) = (D.pointSourceHeight ω z₁ z₂ : EReal) := by
  simp [pointSourceHeightEReal]

/-- First-row sum formula `H□_{1+z₁, 1} = ∑_{i=0}^{z₁-1} 𝔞_{U_{i+2,1}}` (`def:point-source`). -/
theorem pointSourceHeight_first_row (ω : InputSite → ℝ) (z₁ : ℕ) :
    D.pointSourceHeight ω z₁ 0 = ∑ i ∈ Finset.range z₁, D.rewardA (ω (.bulk (i + 1) 0)) := by
  simpa [pointSourceHeight, pointSourceInput] using
    D.inputHeight_bottom z₁ (D.pointSourceInput ω)

/-- First-column sum formula `H□_{1, 1+z₂} = ∑_{j=0}^{z₂-1} 𝔟_{U_{1,j+2}}` (`def:point-source`). -/
theorem pointSourceHeight_first_col (ω : InputSite → ℝ) (z₂ : ℕ) :
    D.pointSourceHeight ω 0 z₂ = ∑ j ∈ Finset.range z₂, D.rewardB (ω (.bulk 0 (j + 1))) := by
  simpa [pointSourceHeight, pointSourceInput] using
    D.inputHeight_left z₂ (D.pointSourceInput ω)

/-- First-row sum formula in absolute coordinates: `H□_{m, 1} = ∑_{i=2}^m 𝔞_{U_{i,1}}` for `m ≥ 1`
(`def:point-source`). -/
theorem pointSourceAbsHeight_first_row (ω : InputSite → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    D.pointSourceAbsHeight ω m 1 = ∑ i ∈ Finset.Icc 2 m, D.rewardA (ω (.bulk (i - 1) 0)) := by
  obtain ⟨z₁, rfl⟩ : ∃ z₁, m = 1 + z₁ := ⟨m - 1, by omega⟩
  rw [show D.pointSourceAbsHeight ω (1 + z₁) 1 = D.pointSourceHeight ω z₁ 0 from
    D.pointSourceAbsHeight_shift ω z₁ 0, pointSourceHeight_first_row]
  refine Finset.sum_nbij' (fun i => i + 2) (fun i => i - 2) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_range]
    omega
  · intro i _; omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    omega
  · intro i _
    rfl

/-- First-column sum formula in absolute coordinates: `H□_{1, n} = ∑_{j=2}^n 𝔟_{U_{1,j}}` for `n ≥ 1`
(`def:point-source`). -/
theorem pointSourceAbsHeight_first_col (ω : InputSite → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    D.pointSourceAbsHeight ω 1 n = ∑ j ∈ Finset.Icc 2 n, D.rewardB (ω (.bulk 0 (j - 1))) := by
  obtain ⟨z₂, rfl⟩ : ∃ z₂, n = 1 + z₂ := ⟨n - 1, by omega⟩
  rw [show D.pointSourceAbsHeight ω 1 (1 + z₂) = D.pointSourceHeight ω 0 z₂ from
    D.pointSourceAbsHeight_shift ω 0 z₂, pointSourceHeight_first_col]
  refine Finset.sum_nbij' (fun j => j + 2) (fun j => j - 2) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  · intro j _; omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    omega
  · intro j _
    rfl

/-- Uniqueness of `pointSourceHeight` on displacement coordinates via `height_unique`
(`def:point-source`). -/
theorem pointSourceHeight_unique (ω : InputSite → ℝ) (F : ℕ → ℕ → ℝ)
    (h0 : F 0 0 = 0)
    (hb : ∀ z₁, F (z₁ + 1) 0 = F z₁ 0 + D.rewardA (ω (.bulk (z₁ + 1) 0)))
    (hl : ∀ z₂, F 0 (z₂ + 1) = F 0 z₂ + D.rewardB (ω (.bulk 0 (z₂ + 1))))
    (hc : ∀ z₁ z₂, F (z₁ + 1) (z₂ + 1) =
      F z₁ (z₂ + 1) + D.theta (ω (.bulk (z₁ + 1) (z₂ + 1))) (F (z₁ + 1) z₂ - F z₁ (z₂ + 1))) :
    ∀ z₁ z₂, F z₁ z₂ = D.pointSourceHeight ω z₁ z₂ := fun z₁ z₂ =>
  congrFun (congrFun (height_unique (fun i => D.pointSourceInput ω (.bottom i))
    (fun j => D.pointSourceInput ω (.left j))
    (fun i j => D.theta (D.pointSourceInput ω (.bulk i j))) F h0 hb hl hc) z₁) z₂

/-- Uniqueness of `pointSourceAbsHeight` in absolute coordinates `m, n ≥ 1` (`def:point-source`):
any field satisfying `F 1 1 = 0`, the first-row and first-column reward increments starting at
index `2`, and the bulk recursion for `m, n ≥ 2` agrees with `D.pointSourceAbsHeight ω` on
`ℤ_{>0}^2`. -/
theorem pointSourceAbsHeight_unique (ω : InputSite → ℝ) (F : ℕ → ℕ → ℝ)
    (h11 : F 1 1 = 0)
    (hrow : ∀ m, 2 ≤ m → F m 1 = F (m - 1) 1 + D.rewardA (ω (.bulk (m - 1) 0)))
    (hcol : ∀ n, 2 ≤ n → F 1 n = F 1 (n - 1) + D.rewardB (ω (.bulk 0 (n - 1))))
    (hbulk : ∀ m n, 2 ≤ m → 2 ≤ n →
      F m n = F (m - 1) n + D.theta (ω (.bulk (m - 1) (n - 1))) (F m (n - 1) - F (m - 1) n)) :
    ∀ m n, 1 ≤ m → 1 ≤ n → F m n = D.pointSourceAbsHeight ω m n := by
  have hshift := D.pointSourceHeight_unique ω (fun z₁ z₂ => F (1 + z₁) (1 + z₂)) h11
    (fun z₁ => by
      have h := hrow (z₁ + 2) (by omega)
      have ha : 1 + (z₁ + 1) = z₁ + 2 := by omega
      have hb : 1 + z₁ = z₁ + 2 - 1 := by omega
      have hc : z₁ + 1 = z₁ + 2 - 1 := by omega
      rwa [ha, hb, hc])
    (fun z₂ => by
      have h := hcol (z₂ + 2) (by omega)
      have ha : 1 + (z₂ + 1) = z₂ + 2 := by omega
      have hb : 1 + z₂ = z₂ + 2 - 1 := by omega
      have hc : z₂ + 1 = z₂ + 2 - 1 := by omega
      rwa [ha, hb, hc])
    (fun z₁ z₂ => by
      have h := hbulk (z₁ + 2) (z₂ + 2) (by omega) (by omega)
      have ha1 : 1 + (z₁ + 1) = z₁ + 2 := by omega
      have ha2 : 1 + (z₂ + 1) = z₂ + 2 := by omega
      have hb1 : 1 + z₁ = z₁ + 2 - 1 := by omega
      have hb2 : 1 + z₂ = z₂ + 2 - 1 := by omega
      have hc1 : z₁ + 1 = z₁ + 2 - 1 := by omega
      have hc2 : z₂ + 1 = z₂ + 2 - 1 := by omega
      rwa [ha1, ha2, hb1, hb2, hc1, hc2])
  intro m n hm hn
  obtain ⟨z₁, rfl⟩ : ∃ z₁, m = 1 + z₁ := ⟨m - 1, by omega⟩
  obtain ⟨z₂, rfl⟩ : ∃ z₂, n = 1 + z₂ := ⟨n - 1, by omega⟩
  rw [pointSourceAbsHeight_shift]
  exact hshift z₁ z₂

/-- Bulk recursion in absolute coordinates for `m, n ≥ 2` (`eq:point-source-recursion`):
`H□_{m,n} = H□_{m-1,n} + θ_{U_{m,n}}(H□_{m,n-1} - H□_{m-1,n})`. -/
theorem pointSourceAbsHeight_recursion (ω : InputSite → ℝ) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    D.pointSourceAbsHeight ω m n =
      D.pointSourceAbsHeight ω (m - 1) n +
        D.theta (ω (.bulk (m - 1) (n - 1)))
          (D.pointSourceAbsHeight ω m (n - 1) - D.pointSourceAbsHeight ω (m - 1) n) := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 2 := ⟨m - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  simp only [pointSourceAbsHeight, show 1 ≤ i + 2 by omega, show 1 ≤ j + 2 by omega,
    show 1 ≤ i + 2 - 1 by omega, show 1 ≤ j + 2 - 1 by omega, and_self, ↓reduceIte]
  have h1 : i + 2 - 1 = i + 1 := by omega
  have h2 : j + 2 - 1 = j + 1 := by omega
  have h3 : i + 1 - 1 = i := by omega
  have h4 : j + 1 - 1 = j := by omega
  rw [h1, h2, h3, h4]
  exact height_cell_succ (fun a => D.pointSourceInput ω (.bottom a))
    (fun b => D.pointSourceInput ω (.left b))
    (fun a b => D.theta (D.pointSourceInput ω (.bulk a b))) i j

/-- `pointSourceHeight` does not depend on `ω (.bulk 0 0)` (`U_{1,1}`), nor on `.bottom _` or
`.left _` (`def:point-source`). -/
theorem pointSourceHeight_congr_bulk {ω η : InputSite → ℝ}
    (h : ∀ i j, ¬ (i = 0 ∧ j = 0) → ω (.bulk i j) = η (.bulk i j)) (z₁ z₂ : ℕ) :
    D.pointSourceHeight ω z₁ z₂ = D.pointSourceHeight η z₁ z₂ := by
  have heq : D.pointSourceInput ω = D.pointSourceInput η := by
    funext s
    cases s with
    | bottom i => simp only [pointSourceInput, h (i + 1) 0 (by simp)]
    | left j => simp only [pointSourceInput, h 0 (j + 1) (by simp)]
    | bulk i j => simp only [pointSourceInput, h (i + 1) (j + 1) (by simp)]
  simp only [pointSourceHeight, heq]

/-- `pointSourceAbsHeight` does not depend on `ω (.bulk 0 0)` (`U_{1,1}`), nor on `.bottom _` or
`.left _` (`def:point-source`). -/
theorem pointSourceAbsHeight_congr_bulk {ω η : InputSite → ℝ}
    (h : ∀ i j, ¬ (i = 0 ∧ j = 0) → ω (.bulk i j) = η (.bulk i j)) (m n : ℕ) :
    D.pointSourceAbsHeight ω m n = D.pointSourceAbsHeight η m n := by
  unfold pointSourceAbsHeight
  split_ifs
  · exact D.pointSourceHeight_congr_bulk h (m - 1) (n - 1)
  · rfl

/-- `pointSourceHeightEReal` does not depend on `ω (.bulk 0 0)` (`U_{1,1}`), nor on `.bottom _` or
`.left _` (`def:point-source`). -/
theorem pointSourceHeightEReal_congr_bulk {ω η : InputSite → ℝ}
    (h : ∀ i j, ¬ (i = 0 ∧ j = 0) → ω (.bulk i j) = η (.bulk i j)) (m n : ℕ) :
    D.pointSourceHeightEReal ω m n = D.pointSourceHeightEReal η m n := by
  unfold pointSourceHeightEReal
  split_ifs
  · exact congrArg ((↑) : ℝ → EReal) (D.pointSourceHeight_congr_bulk h (m - 1) (n - 1))
  · rfl

theorem measurable_pointSourceInput (hD : D.MonotoneOnGaps) : Measurable D.pointSourceInput := by
  apply Measurable.of_eval
  intro s
  cases s with
  | bottom i => exact (D.measurable_rewardA hD).comp (measurable_pi_apply _)
  | left j => exact (D.measurable_rewardB hD).comp (measurable_pi_apply _)
  | bulk i j => exact measurable_pi_apply _

theorem measurable_pointSourceHeight (hD : D.MonotoneOnGaps) (z₁ z₂ : ℕ) :
    Measurable (fun ω => D.pointSourceHeight ω z₁ z₂) :=
  (D.measurable_inputHeight z₁ z₂).comp (D.measurable_pointSourceInput hD)

theorem measurable_pointSourceAbsHeight (hD : D.MonotoneOnGaps) (m n : ℕ) :
    Measurable (fun ω => D.pointSourceAbsHeight ω m n) := by
  by_cases h : 1 ≤ m ∧ 1 ≤ n
  · simp only [pointSourceAbsHeight, h]
    exact D.measurable_pointSourceHeight hD (m - 1) (n - 1)
  · simp only [pointSourceAbsHeight, h, ite_false]
    exact measurable_const

/-! ### 3. Full event of finite supported rewards and local lower bound -/

section Probability

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- On a single probability-one event under `uniformInputMeasure`, every input uniform lies in
`(0, 1)`, every bulk reward `𝔞_{U_{i,j}}` and `𝔟_{U_{i,j}}` is finite (`≠ ⊥ ∧ ≠ ⊤`), and every
entry of `pointSourceInput ω` lies in `inputDomain μ ν`. -/
theorem ae_pointSource_admissible (hBI : D.BoundaryIntegrable) :
    ∀ᵐ ω ∂uniformInputMeasure,
      (∀ s : InputSite, ω s ∈ Ioo (0 : ℝ) 1) ∧
      (∀ i j : ℕ, D.rewardA_ereal (ω (.bulk i j)) ≠ ⊥ ∧ D.rewardA_ereal (ω (.bulk i j)) ≠ ⊤) ∧
      (∀ i j : ℕ, D.rewardB_ereal (ω (.bulk i j)) ≠ ⊥ ∧ D.rewardB_ereal (ω (.bulk i j)) ≠ ⊤) ∧
      (∀ s : InputSite, D.pointSourceInput ω s ∈ inputDomain μ ν s) := by
  have ha : ∀ᵐ ω ∂uniformInputMeasure, ∀ i j : ℕ,
      D.rewardA_ereal (ω (.bulk i j)) ≠ ⊥ ∧ D.rewardA_ereal (ω (.bulk i j)) ≠ ⊤ := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    exact (measurePreserving_eval_infinitePi (fun _ : InputSite => 𝒰) (.bulk i j)).quasiMeasurePreserving.ae
      hBI.ae_finite_a
  have hb : ∀ᵐ ω ∂uniformInputMeasure, ∀ i j : ℕ,
      D.rewardB_ereal (ω (.bulk i j)) ≠ ⊥ ∧ D.rewardB_ereal (ω (.bulk i j)) ≠ ⊤ := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    exact (measurePreserving_eval_infinitePi (fun _ : InputSite => 𝒰) (.bulk i j)).quasiMeasurePreserving.ae
      hBI.ae_finite_b
  filter_upwards [ae_inputLevels, ha, hb] with ω hω hfa hfb
  refine ⟨hω, hfa, hfb, fun s => ?_⟩
  cases s with
  | bottom i =>
    exact D.rewardA_mem_support (hω (.bulk (i + 1) 0)) (hfa (i + 1) 0).1 (hfa (i + 1) 0).2
  | left j =>
    exact D.rewardB_mem_support (hω (.bulk 0 (j + 1))) (hfb 0 (j + 1)).1 (hfb 0 (j + 1)).2
  | bulk i j =>
    exact hω (.bulk (i + 1) (j + 1))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Local lower bound `eq:point-source-local-lower` at every interior cell `(z₁ + 1, z₂ + 1)`
(absolute coordinates `(z₁ + 2, z₂ + 2)`) on an admissible realization. -/
theorem pointSource_local_lower {ω : InputSite → ℝ}
    (hdom : ∀ s, D.pointSourceInput ω s ∈ inputDomain μ ν s)
    (hfa : ∀ i j, D.rewardA_ereal (ω (.bulk i j)) ≠ ⊥ ∧ D.rewardA_ereal (ω (.bulk i j)) ≠ ⊤)
    (hfb : ∀ i j, D.rewardB_ereal (ω (.bulk i j)) ≠ ⊥ ∧ D.rewardB_ereal (ω (.bulk i j)) ≠ ⊤)
    (z₁ z₂ : ℕ) :
    max (D.pointSourceHeight ω z₁ (z₂ + 1) + D.rewardA (ω (.bulk (z₁ + 1) (z₂ + 1))))
        (D.pointSourceHeight ω (z₁ + 1) z₂ + D.rewardB (ω (.bulk (z₁ + 1) (z₂ + 1)))) ≤
      D.pointSourceHeight ω (z₁ + 1) (z₂ + 1) := by
  let v : ℝ := D.pointSourceHeight ω (z₁ + 1) z₂ - D.pointSourceHeight ω z₁ (z₂ + 1)
  have hv : v ∈ S := inputGap_mem (D := D) hdom z₁ z₂
  have hcell : D.pointSourceHeight ω (z₁ + 1) (z₂ + 1) =
      D.pointSourceHeight ω z₁ (z₂ + 1) + D.theta (ω (.bulk (z₁ + 1) (z₂ + 1))) v :=
    height_cell_succ (fun a => D.pointSourceInput ω (.bottom a))
      (fun b => D.pointSourceInput ω (.left b))
      (fun a b => D.theta (D.pointSourceInput ω (.bulk a b))) z₁ z₂
  have hA := D.rewardA_le_theta (hfa (z₁ + 1) (z₂ + 1)).1 (hfa (z₁ + 1) (z₂ + 1)).2 hv
  have hB := D.rewardB_le_theta_sub (hfb (z₁ + 1) (z₂ + 1)).1 (hfb (z₁ + 1) (z₂ + 1)).2 hv
  refine max_le ?_ ?_
  · linarith
  · dsimp [v] at hB hcell; linarith

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- Deterministic L-shaped path lower bound for the point-source field (`bf:prop:domination`):
walking right along the first row and then up along column `1 + z₁`. -/
theorem pointSource_path_lower {ω : InputSite → ℝ}
    (hdom : ∀ s, D.pointSourceInput ω s ∈ inputDomain μ ν s)
    (hfa : ∀ i j, D.rewardA_ereal (ω (.bulk i j)) ≠ ⊥ ∧ D.rewardA_ereal (ω (.bulk i j)) ≠ ⊤)
    (hfb : ∀ i j, D.rewardB_ereal (ω (.bulk i j)) ≠ ⊥ ∧ D.rewardB_ereal (ω (.bulk i j)) ≠ ⊤)
    (z₁ z₂ : ℕ) :
    (∑ i ∈ Finset.range z₁, D.rewardA (ω (.bulk (i + 1) 0))) +
      (∑ j ∈ Finset.range z₂, D.rewardB (ω (.bulk z₁ (j + 1)))) ≤
      D.pointSourceHeight ω z₁ z₂ := by
  induction z₂ with
  | zero =>
    simp [D.pointSourceHeight_first_row]
  | succ z₂ ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    cases z₁ with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add] at ih ⊢
      have hcol := D.pointSourceHeight_first_col ω (z₂ + 1)
      rw [Finset.sum_range_succ] at hcol
      linarith [D.pointSourceHeight_first_col ω z₂]
    | succ z₁ =>
      have hloc := (le_max_right _ _).trans (D.pointSource_local_lower hdom hfa hfb z₁ z₂)
      linarith

/-! ### 4. Common-bulk stationary domination, shifted law, and second-moment bound
(`bf:prop:domination`) -/

private theorem tilted_inputDomain_of_Ioo {ω : InputSite → ℝ}
    (hω : ∀ s, ω s ∈ Ioo (0 : ℝ) 1) {s : ℝ}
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

/-- Pointwise boundary-increment comparison `eq:point-source-increment-comparison` between
`pointSourceInput ω` and `translatedEnvironment 1 1` of the stationary opposite-tilted field. -/
theorem pointSource_increment_comparison {ω : InputSite → ℝ}
    (hω : ∀ s, ω s ∈ Ioo (0 : ℝ) 1)
    (hfa : ∀ i j, D.rewardA_ereal (ω (.bulk i j)) ≠ ⊥ ∧ D.rewardA_ereal (ω (.bulk i j)) ≠ ⊤)
    (hfb : ∀ i j, D.rewardB_ereal (ω (.bulk i j)) ≠ ⊥ ∧ D.rewardB_ereal (ω (.bulk i j)) ≠ ⊤)
    {s : ℝ}
    (hμ : Integrable (fun x => Real.exp (s * x)) μ)
    (hν : Integrable (fun y => Real.exp (-s * y)) ν) :
    let η := boundaryQuantileEnvironment (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)) ω
    (∀ i, D.pointSourceInput ω (.bottom i) ≤ D.translatedEnvironment 1 1 η (.bottom i)) ∧
      (∀ j, D.pointSourceInput ω (.left j) ≤ D.translatedEnvironment 1 1 η (.left j)) ∧
      (∀ i j, D.pointSourceInput ω (.bulk i j) = D.translatedEnvironment 1 1 η (.bulk i j)) := by
  intro η
  have hη : ∀ p, η p ∈ inputDomain μ ν p := tilted_inputDomain_of_Ioo hω hμ hν
  refine ⟨fun i => ?_, fun j => ?_, fun i j => ?_⟩
  · have hpair := paired_update (fun a => η (.bottom a)) (fun b => η (.left b))
      (fun a b => D.theta (η (.bulk a b))) (i + 1) 0
    have hhor : horizontal (D.inputHeight η) (1 + i) 1 =
        D.theta (ω (.bulk (i + 1) 0))
          (D.inputHeight η (i + 2) 0 - D.inputHeight η (i + 1) 1) := by
      have h1 := congrArg Prod.fst hpair
      rw [incoming_gap] at h1
      simpa only [Nat.add_comm 1 i, localPair, inputHeight, heightField, η,
        boundaryQuantileEnvironment, boundaryQuantile, id_eq] using h1
    change D.rewardA (ω (.bulk (i + 1) 0)) ≤ horizontal (D.inputHeight η) (1 + i) 1
    rw [hhor]
    exact D.rewardA_le_theta (hfa (i + 1) 0).1 (hfa (i + 1) 0).2 (inputGap_mem (D := D) hη (i + 1) 0)
  · have hpair := paired_update (fun a => η (.bottom a)) (fun b => η (.left b))
      (fun a b => D.theta (η (.bulk a b))) 0 (j + 1)
    have hver : vertical (D.inputHeight η) 1 (1 + j) =
        D.theta (ω (.bulk 0 (j + 1)))
          (D.inputHeight η 1 (j + 1) - D.inputHeight η 0 (j + 2)) -
          (D.inputHeight η 1 (j + 1) - D.inputHeight η 0 (j + 2)) := by
      have h2 := congrArg Prod.snd hpair
      rw [incoming_gap] at h2
      simpa only [Nat.add_comm 1 j, localPair, inputHeight, heightField, η,
        boundaryQuantileEnvironment, boundaryQuantile, id_eq] using h2
    change D.rewardB (ω (.bulk 0 (j + 1))) ≤ vertical (D.inputHeight η) 1 (1 + j)
    rw [hver]
    exact D.rewardB_le_theta_sub (hfb 0 (j + 1)).1 (hfb 0 (j + 1)).2
      (inputGap_mem (D := D) hη 0 (j + 1))
  · simp only [pointSourceInput, translatedEnvironment, η, boundaryQuantileEnvironment,
      boundaryQuantile, id_eq, Nat.add_comm 1 i, Nat.add_comm 1 j]

/-- Stationary comparison (`bf:prop:domination`, `bf:eq:domination`): under `(C)` (in fact `(M)`)
and `(BI)`, for every fixed `s ∈ 𝒥` on a single full event under `uniformInputMeasure`,
`H□_{o + z} ≤ H^{(s,-s)}_{o + z} - H^{(s,-s)}_o` simultaneously for all `z ∈ ℕ × ℕ`. -/
theorem pointSource_domination (hD : D.MonotoneOnGaps) (hBI : D.BoundaryIntegrable)
    {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) :
    ∀ᵐ ω ∂uniformInputMeasure, ∀ z₁ z₂ : ℕ,
      D.pointSourceHeight ω z₁ z₂ ≤
        D.coupledHeight s (-s) ω (1 + z₁) (1 + z₂) - D.coupledHeight s (-s) ω 1 1 := by
  obtain ⟨hsμ_int, hsν_int⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  have hμ : Integrable (fun x => Real.exp (s * x)) μ :=
    interior_subset (s := integrableExpSet id μ) hsμ_int
  have hν : Integrable (fun y => Real.exp (-s * y)) ν :=
    interior_subset (s := integrableExpSet id ν) hsν_int
  filter_upwards [D.ae_pointSource_admissible hBI] with ω ⟨hω, hfa, hfb, hps_dom⟩ z₁ z₂
  let η := boundaryQuantileEnvironment (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)) ω
  have hη_dom : ∀ p, η p ∈ inputDomain μ ν p := tilted_inputDomain_of_Ioo hω hμ hν
  have htr_dom : ∀ p, D.translatedEnvironment 1 1 η p ∈ inputDomain μ ν p := by
    intro p
    cases p with
    | bottom i =>
      exact (incoming_mem (fun a => η (.bottom a)) (fun b => η (.left b))
        (fun a b => D.theta (η (.bulk a b))) (fun a => hη_dom (.bottom a))
        (fun b => hη_dom (.left b))
        (D.preservesEdges (fun a b => η (.bulk a b)) (fun a b => hη_dom (.bulk a b)))
        (1 + i) 1).1
    | left j =>
      exact (incoming_mem (fun a => η (.bottom a)) (fun b => η (.left b))
        (fun a b => D.theta (η (.bulk a b))) (fun a => hη_dom (.bottom a))
        (fun b => hη_dom (.left b))
        (D.preservesEdges (fun a b => η (.bulk a b)) (fun a b => hη_dom (.bulk a b)))
        1 (1 + j)).2
    | bulk i j => exact hη_dom (.bulk (1 + i) (1 + j))
  obtain ⟨hb, hl, hu⟩ := D.pointSource_increment_comparison hω hfa hfb hμ hν
  have hmono := D.inputHeight_mono_boundaries hD hps_dom htr_dom hb hl hu z₁ z₂
  have hrec := congrFun (congrFun (D.recentered_height_eq 1 1 η) z₁) z₂
  exact hmono.trans_eq hrec.symm

/-- The recentered opposite-tilted field `(H^{(s,-s)}_{o+z} - H^{(s,-s)}_o)_{z ≥ 0}` has the same
joint distribution as `(H^{(s,-s)}_z)_{z ≥ 0}` (`bf:prop:domination`). -/
theorem coupledHeight_recentered_identDistrib {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) :
    IdentDistrib
      (fun ω (z : ℕ × ℕ) => D.coupledHeight s (-s) ω (1 + z.1) (1 + z.2) - D.coupledHeight s (-s) ω 1 1)
      (fun ω (z : ℕ × ℕ) => D.coupledHeight s (-s) ω z.1 z.2)
      uniformInputMeasure uniformInputMeasure := by
  obtain ⟨hsμ_int, hsν_int⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  have hμ : Integrable (fun x => Real.exp (s * x)) μ :=
    interior_subset (s := integrableExpSet id μ) hsμ_int
  have hν : Integrable (fun y => Real.exp (-s * y)) ν :=
    interior_subset (s := integrableExpSet id ν) hsν_int
  have : IsProbabilityMeasure (μ.tilted (fun x => s * x)) := isProbabilityMeasure_tilted hμ
  have : IsProbabilityMeasure (ν.tilted (fun y => -s * y)) := isProbabilityMeasure_tilted hν
  have hmp := measurePreserving_boundaryQuantileEnvironment
    (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y))
  have hstat := D.height_stationarity_opposite_tilts s hμ hν 1 1
  have hcur : Measurable (fun (F : ℕ → ℕ → ℝ) (z : ℕ × ℕ) => F z.1 z.2) :=
    Measurable.of_eval fun z => (measurable_pi_apply z.2).comp (measurable_pi_apply z.1)
  have h1 := hstat.comp hcur
  have hL : IdentDistrib
      (fun ω (z : ℕ × ℕ) => D.coupledHeight s (-s) ω (1 + z.1) (1 + z.2) - D.coupledHeight s (-s) ω 1 1)
      (fun η (z : ℕ × ℕ) => D.inputHeight η (1 + z.1) (1 + z.2) - D.inputHeight η 1 1)
      uniformInputMeasure (inputMeasure (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y))) := by
    have hm : Measurable (fun η (z : ℕ × ℕ) => D.inputHeight η (1 + z.1) (1 + z.2) - D.inputHeight η 1 1) :=
      Measurable.of_eval fun z => (D.measurable_inputHeight (1 + z.1) (1 + z.2)).sub
        (D.measurable_inputHeight 1 1)
    exact (hmp.hasLaw.identDistrib (MeasurePreserving.id _).hasLaw).comp hm
  have hR : IdentDistrib
      (fun η (z : ℕ × ℕ) => D.inputHeight η z.1 z.2)
      (fun ω (z : ℕ × ℕ) => D.coupledHeight s (-s) ω z.1 z.2)
      (inputMeasure (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y))) uniformInputMeasure := by
    have hm : Measurable (fun η (z : ℕ × ℕ) => D.inputHeight η z.1 z.2) :=
      Measurable.of_eval fun z => D.measurable_inputHeight z.1 z.2
    exact ((MeasurePreserving.id _).hasLaw.identDistrib hmp.hasLaw).comp hm
  exact (hL.trans h1).trans hR

/-- Reward expectation bounds `𝔼[𝔞_U] ≤ K_μ'(s)` and `𝔼[𝔟_U] ≤ K_ν'(-s)` for every `s ∈ 𝒥`
(`eq:point-source-shape-growth`). -/
theorem integral_rewards_le_deriv_cgf (hD : D.MonotoneOnGaps) (hBI : D.BoundaryIntegrable)
    {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) :
    (∫ u, D.rewardA u ∂𝒰) ≤ deriv (cgf id μ) s ∧
      (∫ u, D.rewardB u ∂𝒰) ≤ deriv (cgf id ν) (-s) := by
  obtain ⟨hsμ_int, hsν_int⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  have hμ : Integrable (fun x => Real.exp (s * x)) μ :=
    interior_subset (s := integrableExpSet id μ) hsμ_int
  have hν : Integrable (fun y => Real.exp (-s * y)) ν :=
    interior_subset (s := integrableExpSet id ν) hsν_int
  have : IsProbabilityMeasure (μ.tilted (fun x => s * x)) := isProbabilityMeasure_tilted hμ
  have : IsProbabilityMeasure (ν.tilted (fun y => -s * y)) := isProbabilityMeasure_tilted hν
  have hμ1 : Integrable id (μ.tilted (fun x => s * x)) :=
    (memLp_of_mem_interior_integrableExpSet (zero_mem_interior_integrableExpSet_tilted hsμ_int) 2).integrable (by norm_num)
  have hν1 : Integrable id (ν.tilted (fun y => -s * y)) :=
    (memLp_of_mem_interior_integrableExpSet (zero_mem_interior_integrableExpSet_tilted hsν_int) 2).integrable (by norm_num)
  have hmp := measurePreserving_boundaryQuantileEnvironment
    (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y))
  have hstat := D.edge_stationarity_opposite_tilts s hμ hν 1 1
  have hA_int : Integrable (fun ω => D.rewardA (ω (.bulk 1 0))) uniformInputMeasure :=
    (measurePreserving_eval_infinitePi (fun _ : InputSite => 𝒰) (.bulk 1 0)).integrable_comp_of_integrable
      (hBI.memLp_a.integrable (by norm_num))
  have hB_int : Integrable (fun ω => D.rewardB (ω (.bulk 0 1))) uniformInputMeasure :=
    (measurePreserving_eval_infinitePi (fun _ : InputSite => 𝒰) (.bulk 0 1)).integrable_comp_of_integrable
      (hBI.memLp_b.integrable (by norm_num))
  have hA_eq : (∫ ω, D.rewardA (ω (.bulk 1 0)) ∂uniformInputMeasure) = ∫ u, D.rewardA u ∂𝒰 :=
    (measurePreserving_eval_infinitePi (fun _ : InputSite => 𝒰) (.bulk 1 0)).hasLaw.integral_comp
      (D.measurable_rewardA hD).aestronglyMeasurable
  have hB_eq : (∫ ω, D.rewardB (ω (.bulk 0 1)) ∂uniformInputMeasure) = ∫ u, D.rewardB u ∂𝒰 :=
    (measurePreserving_eval_infinitePi (fun _ : InputSite => 𝒰) (.bulk 0 1)).hasLaw.integral_comp
      (D.measurable_rewardB hD).aestronglyMeasurable
  -- Identify the laws of `horizontal H^{(s,-s)} 1 1` and `vertical H^{(s,-s)} 1 1`.
  have hhor_id : IdentDistrib
      (fun ω => horizontal (D.coupledHeight s (-s) ω) 1 1)
      (fun η => η (.bottom 0))
      uniformInputMeasure (inputMeasure (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y))) := by
    have hproj : Measurable (fun (E : ℕ → ℕ → ℝ × ℝ) => (E 0 0).1) :=
      measurable_fst.comp ((measurable_pi_apply 0).comp (measurable_pi_apply 0))
    have h1 := hstat.comp hproj
    have h1' : IdentDistrib (fun η => horizontal (D.inputHeight η) 1 1) (fun η => η (.bottom 0))
        (inputMeasure (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)))
        (inputMeasure (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y))) := by
      simpa [Function.comp_def, horizontal_bottom, inputHeight, heightField] using h1
    have hm : Measurable (fun η => horizontal (D.inputHeight η) 1 1) :=
      (D.measurable_inputHeight 2 1).sub (D.measurable_inputHeight 1 1)
    have hpre : IdentDistrib (fun ω => horizontal (D.coupledHeight s (-s) ω) 1 1)
        (fun η => horizontal (D.inputHeight η) 1 1)
        uniformInputMeasure (inputMeasure (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y))) :=
      (hmp.hasLaw.identDistrib (MeasurePreserving.id _).hasLaw).comp hm
    exact hpre.trans h1'
  have hver_id : IdentDistrib
      (fun ω => vertical (D.coupledHeight s (-s) ω) 1 1)
      (fun η => η (.left 0))
      uniformInputMeasure (inputMeasure (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y))) := by
    have hproj : Measurable (fun (E : ℕ → ℕ → ℝ × ℝ) => (E 0 0).2) :=
      measurable_snd.comp ((measurable_pi_apply 0).comp (measurable_pi_apply 0))
    have h1 := hstat.comp hproj
    have h1' : IdentDistrib (fun η => vertical (D.inputHeight η) 1 1) (fun η => η (.left 0))
        (inputMeasure (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)))
        (inputMeasure (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y))) := by
      simpa [Function.comp_def, vertical_left, inputHeight, heightField] using h1
    have hm : Measurable (fun η => vertical (D.inputHeight η) 1 1) :=
      (D.measurable_inputHeight 1 2).sub (D.measurable_inputHeight 1 1)
    have hpre : IdentDistrib (fun ω => vertical (D.coupledHeight s (-s) ω) 1 1)
        (fun η => vertical (D.inputHeight η) 1 1)
        uniformInputMeasure (inputMeasure (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y))) :=
      (hmp.hasLaw.identDistrib (MeasurePreserving.id _).hasLaw).comp hm
    exact hpre.trans h1'
  have hhor_law : HasLaw (fun ω => horizontal (D.coupledHeight s (-s) ω) 1 1)
      (μ.tilted (fun x => s * x)) uniformInputMeasure :=
    hhor_id.symm.hasLaw (inputCoordinate_hasLaw
      (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)) (.bottom 0))
  have hver_law : HasLaw (fun ω => vertical (D.coupledHeight s (-s) ω) 1 1)
      (ν.tilted (fun y => -s * y)) uniformInputMeasure :=
    hver_id.symm.hasLaw (inputCoordinate_hasLaw
      (μ.tilted (fun x => s * x)) (ν.tilted (fun y => -s * y)) (.left 0))
  constructor
  · rw [← hA_eq, deriv_cgf_eq_integral_tilted hsμ_int, ← hhor_law.integral_eq]
    refine integral_mono_ae hA_int (hhor_law.integrable hμ1) ?_
    filter_upwards [D.ae_pointSource_admissible hBI] with ω ⟨hω, hfa, hfb, _⟩
    exact (D.pointSource_increment_comparison hω hfa hfb hμ hν).1 0
  · rw [← hB_eq, deriv_cgf_eq_integral_tilted hsν_int, ← hver_law.integral_eq]
    refine integral_mono_ae hB_int (hver_law.integrable hν1) ?_
    filter_upwards [D.ae_pointSource_admissible hBI] with ω ⟨hω, hfa, hfb, _⟩
    exact (D.pointSource_increment_comparison hω hfa hfb hμ hν).2.1 0

private theorem coupledHeight_memLp_two_and_sq_le {s : ℝ} (hs : s ∈ stationaryTiltDomain μ ν) :
    ∃ C > 0, ∀ m n : ℕ,
      MemLp (fun ω => D.coupledHeight s (-s) ω m n) 2 uniformInputMeasure ∧
      (∫ ω, (D.coupledHeight s (-s) ω m n) ^ 2 ∂uniformInputMeasure) ≤ C * ((m + n : ℕ) : ℝ) ^ 2 := by
  obtain ⟨hsμ_int, hsν_int⟩ := mem_interior_integrableExpSet_of_mem_stationaryTiltDomain hs
  have hμ : Integrable (fun x => Real.exp (s * x)) μ :=
    interior_subset (s := integrableExpSet id μ) hsμ_int
  have hν : Integrable (fun y => Real.exp (-s * y)) ν :=
    interior_subset (s := integrableExpSet id ν) hsν_int
  let μs := μ.tilted (fun x => s * x)
  let νs := ν.tilted (fun y => -s * y)
  let _ : IsProbabilityMeasure μs := isProbabilityMeasure_tilted hμ
  let _ : IsProbabilityMeasure νs := isProbabilityMeasure_tilted hν
  have hμ2 : MemLp id 2 μs :=
    memLp_of_mem_interior_integrableExpSet (zero_mem_interior_integrableExpSet_tilted hsμ_int) 2
  have hν2 : MemLp id 2 νs :=
    memLp_of_mem_interior_integrableExpSet (zero_mem_interior_integrableExpSet_tilted hsν_int) 2
  let Mμ : ℝ := ∫ x, x ^ 2 ∂μs
  let Mν : ℝ := ∫ y, y ^ 2 ∂νs
  have hMμ : 0 ≤ Mμ := integral_nonneg fun x => sq_nonneg x
  have hMν : 0 ≤ Mν := integral_nonneg fun y => sq_nonneg y
  refine ⟨2 * (Mμ + Mν) + 1, by positivity, fun m n => ?_⟩
  let Pₛ := inputMeasure μs νs
  have hmp := measurePreserving_boundaryQuantileEnvironment μs νs
  -- Decompose `H m n = H m 0 + (H m n - H m 0)`.
  have hB_mem : MemLp (fun η => D.inputHeight η m 0) 2 Pₛ := by
    simp_rw [D.inputHeight_bottom]
    exact memLp_finsetSum _ fun i _ => (inputCoordinate_hasLaw μs νs (.bottom i)).memLp hμ2
  have hL_mem : MemLp (fun η => D.inputHeight η 0 n) 2 Pₛ := by
    simp_rw [D.inputHeight_left]
    exact memLp_finsetSum _ fun j _ => (inputCoordinate_hasLaw μs νs (.left j)).memLp hν2
  have hE_id : IdentDistrib (fun η => D.inputHeight η m n - D.inputHeight η m 0)
      (fun η => D.inputHeight η 0 n) Pₛ Pₛ := by
    have hrect := (D.oppositeTilt s hμ hν).rectangle_boundary_law m n
    have hae := D.inputHeight_opposite_tilts_ae_eq s hμ hν (D.oppositeTilt s hμ hν)
    have h2 := hrect.comp measurable_snd
    have hL_ae : (fun η => D.inputHeight η m n - D.inputHeight η m 0) =ᵐ[Pₛ]
        fun η => (D.oppositeTilt s hμ hν).inputHeight η m n - (D.oppositeTilt s hμ hν).inputHeight η m 0 :=
      hae.mono fun η hη => by
        dsimp only
        rw [congrFun (congrFun hη m) n, congrFun (congrFun hη m) 0]
    have hR_ae : (fun η => D.inputHeight η 0 n) =ᵐ[Pₛ]
        fun η => (D.oppositeTilt s hμ hν).inputHeight η 0 n :=
      hae.mono fun η hη => congrFun (congrFun hη 0) n
    exact (IdentDistrib.of_ae_eq ((D.measurable_inputHeight m n).sub (D.measurable_inputHeight m 0)).aemeasurable hL_ae).trans
      (h2.trans (IdentDistrib.of_ae_eq (D.measurable_inputHeight 0 n).aemeasurable hR_ae).symm)
  have hE_mem : MemLp (fun η => D.inputHeight η m n - D.inputHeight η m 0) 2 Pₛ :=
    hE_id.memLp_iff.mpr hL_mem
  have hH_mem_P : MemLp (fun η => D.inputHeight η m n) 2 Pₛ := by
    have heq : (fun η => D.inputHeight η m n) =
        fun η => D.inputHeight η m 0 + (D.inputHeight η m n - D.inputHeight η m 0) := by
      funext η; ring
    rw [heq]; exact hB_mem.add hE_mem
  have hH_mem : MemLp (fun ω => D.coupledHeight s (-s) ω m n) 2 uniformInputMeasure :=
    hH_mem_P.comp_measurePreserving hmp
  refine ⟨hH_mem, ?_⟩
  have hB_sq : (∫ η, (D.inputHeight η m 0) ^ 2 ∂Pₛ) ≤ (m : ℝ) ^ 2 * Mμ := by
    have hB_eq : (fun η => (D.inputHeight η m 0) ^ 2) =
        fun η => (∑ i ∈ Finset.range m, η (.bottom i)) ^ 2 := by
      funext η; rw [D.inputHeight_bottom]
    rw [hB_eq]
    have hpt (η : InputSite → ℝ) :
        (∑ i ∈ Finset.range m, η (.bottom i)) ^ 2 ≤
          (m : ℝ) * ∑ i ∈ Finset.range m, (η (.bottom i)) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ => (1 : ℝ)) (fun i => η (.bottom i))
      simpa [Finset.sum_const, nsmul_eq_mul] using hcs
    have hrhs_int : Integrable (fun η => (m : ℝ) * ∑ i ∈ Finset.range m, (η (.bottom i)) ^ 2) Pₛ :=
      (integrable_finsetSum _ fun i _ =>
        ((inputCoordinate_hasLaw μs νs (.bottom i)).memLp hμ2).integrable_sq).const_mul _
    calc
      (∫ η, (∑ i ∈ Finset.range m, η (.bottom i)) ^ 2 ∂Pₛ)
          ≤ ∫ η, (m : ℝ) * ∑ i ∈ Finset.range m, (η (.bottom i)) ^ 2 ∂Pₛ :=
            integral_mono (hB_eq ▸ hB_mem.integrable_sq) hrhs_int hpt
      _ = (m : ℝ) * ∑ i ∈ Finset.range m, ∫ η, (η (.bottom i)) ^ 2 ∂Pₛ := by
            rw [integral_const_mul, integral_finsetSum _ fun i _ =>
              ((inputCoordinate_hasLaw μs νs (.bottom i)).memLp hμ2).integrable_sq]
      _ = (m : ℝ) ^ 2 * Mμ := by
            have hterm (i : ℕ) : (∫ η, (η (.bottom i)) ^ 2 ∂Pₛ) = Mμ :=
              (inputCoordinate_hasLaw μs νs (.bottom i)).integral_comp
                (measurable_id.pow_const 2).aestronglyMeasurable
            simp [hterm, Finset.sum_const, nsmul_eq_mul]; ring
  have hL_sq : (∫ η, (D.inputHeight η 0 n) ^ 2 ∂Pₛ) ≤ (n : ℝ) ^ 2 * Mν := by
    have hL_eq : (fun η => (D.inputHeight η 0 n) ^ 2) =
        fun η => (∑ j ∈ Finset.range n, η (.left j)) ^ 2 := by
      funext η; rw [D.inputHeight_left]
    rw [hL_eq]
    have hpt (η : InputSite → ℝ) :
        (∑ j ∈ Finset.range n, η (.left j)) ^ 2 ≤
          (n : ℝ) * ∑ j ∈ Finset.range n, (η (.left j)) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1 : ℝ)) (fun j => η (.left j))
      simpa [Finset.sum_const, nsmul_eq_mul] using hcs
    have hrhs_int : Integrable (fun η => (n : ℝ) * ∑ j ∈ Finset.range n, (η (.left j)) ^ 2) Pₛ :=
      (integrable_finsetSum _ fun j _ =>
        ((inputCoordinate_hasLaw μs νs (.left j)).memLp hν2).integrable_sq).const_mul _
    calc
      (∫ η, (∑ j ∈ Finset.range n, η (.left j)) ^ 2 ∂Pₛ)
          ≤ ∫ η, (n : ℝ) * ∑ j ∈ Finset.range n, (η (.left j)) ^ 2 ∂Pₛ :=
            integral_mono (hL_eq ▸ hL_mem.integrable_sq) hrhs_int hpt
      _ = (n : ℝ) * ∑ j ∈ Finset.range n, ∫ η, (η (.left j)) ^ 2 ∂Pₛ := by
            rw [integral_const_mul, integral_finsetSum _ fun j _ =>
              ((inputCoordinate_hasLaw μs νs (.left j)).memLp hν2).integrable_sq]
      _ = (n : ℝ) ^ 2 * Mν := by
            have hterm (j : ℕ) : (∫ η, (η (.left j)) ^ 2 ∂Pₛ) = Mν :=
              (inputCoordinate_hasLaw μs νs (.left j)).integral_comp
                (measurable_id.pow_const 2).aestronglyMeasurable
            simp [hterm, Finset.sum_const, nsmul_eq_mul]; ring
  have hE_sq : (∫ η, (D.inputHeight η m n - D.inputHeight η m 0) ^ 2 ∂Pₛ) ≤ (n : ℝ) ^ 2 * Mν := by
    have h := (hE_id.comp (measurable_id.pow_const 2)).integral_eq
    change (∫ η, (D.inputHeight η m n - D.inputHeight η m 0) ^ 2 ∂Pₛ) =
        ∫ η, (D.inputHeight η 0 n) ^ 2 ∂Pₛ at h
    rw [h]
    exact hL_sq
  have hH_sq_P : (∫ η, (D.inputHeight η m n) ^ 2 ∂Pₛ) ≤
      (2 * (Mμ + Mν) + 1) * ((m + n : ℕ) : ℝ) ^ 2 := by
    have hpt (η : InputSite → ℝ) :
        (D.inputHeight η m n) ^ 2 ≤
          2 * (D.inputHeight η m 0) ^ 2 + 2 * (D.inputHeight η m n - D.inputHeight η m 0) ^ 2 := by
      nlinarith [sq_nonneg (D.inputHeight η m 0 - (D.inputHeight η m n - D.inputHeight η m 0))]
    calc
      (∫ η, (D.inputHeight η m n) ^ 2 ∂Pₛ)
          ≤ ∫ η, (2 * (D.inputHeight η m 0) ^ 2 +
              2 * (D.inputHeight η m n - D.inputHeight η m 0) ^ 2) ∂Pₛ :=
            integral_mono hH_mem_P.integrable_sq
              ((hB_mem.integrable_sq.const_mul 2).add (hE_mem.integrable_sq.const_mul 2)) hpt
      _ = 2 * (∫ η, (D.inputHeight η m 0) ^ 2 ∂Pₛ) +
            2 * (∫ η, (D.inputHeight η m n - D.inputHeight η m 0) ^ 2 ∂Pₛ) := by
            rw [integral_add (hB_mem.integrable_sq.const_mul 2) (hE_mem.integrable_sq.const_mul 2),
              integral_const_mul, integral_const_mul]
      _ ≤ 2 * ((m : ℝ) ^ 2 * Mμ) + 2 * ((n : ℝ) ^ 2 * Mν) := by linarith
      _ ≤ (2 * (Mμ + Mν) + 1) * ((m + n : ℕ) : ℝ) ^ 2 := by
            push_cast
            have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have hm2 : (m : ℝ) ^ 2 ≤ ((m : ℝ) + (n : ℝ)) ^ 2 := by nlinarith
            have hn2 : (n : ℝ) ^ 2 ≤ ((m : ℝ) + (n : ℝ)) ^ 2 := by nlinarith
            nlinarith [sq_nonneg ((m : ℝ) + (n : ℝ))]
  have hmp_eq : (∫ ω, (D.coupledHeight s (-s) ω m n) ^ 2 ∂uniformInputMeasure) =
      ∫ η, (D.inputHeight η m n) ^ 2 ∂Pₛ :=
    hmp.hasLaw.integral_comp ((D.measurable_inputHeight m n).pow_const 2).aestronglyMeasurable
  rw [hmp_eq]
  exact hH_sq_P

/-- Coarse quadratic second-moment bound and `L²` integrability of the point-source field
(`bf:prop:domination`, `bf:eq:coarse`): under `(C)` (in fact `(M)`), `(BI)`, and `𝒥 ≠ ∅`,
every `H□_{o+z}` belongs to `L²(uniformInputMeasure)` and there exists `C > 0` such that
`𝔼[(H□_{o+z})^2] ≤ C |z|_1^2` for all `z ∈ ℕ × ℕ`. -/
theorem pointSource_memLp_two_and_coarse_bound (hD : D.MonotoneOnGaps) (hBI : D.BoundaryIntegrable)
    (hJ : (stationaryTiltDomain μ ν).Nonempty) :
    (∀ z₁ z₂ : ℕ, MemLp (fun ω => D.pointSourceHeight ω z₁ z₂) 2 uniformInputMeasure) ∧
      ∃ C > 0, ∀ z₁ z₂ : ℕ,
        (∫ ω, (D.pointSourceHeight ω z₁ z₂) ^ 2 ∂uniformInputMeasure) ≤
          C * ((z₁ + z₂ : ℕ) : ℝ) ^ 2 := by
  obtain ⟨s₀, hs₀⟩ := hJ
  obtain ⟨Cs, hCs_pos, hCs⟩ := D.coupledHeight_memLp_two_and_sq_le hs₀
  let Ma : ℝ := ∫ u, (D.rewardA u) ^ 2 ∂𝒰
  let Mb : ℝ := ∫ u, (D.rewardB u) ^ 2 ∂𝒰
  have hMa : 0 ≤ Ma := integral_nonneg fun u => sq_nonneg _
  have hMb : 0 ≤ Mb := integral_nonneg fun u => sq_nonneg _
  have hdom_ae := D.pointSource_domination hD hBI hs₀
  have hrec_id := D.coupledHeight_recentered_identDistrib hs₀
  have hpoint (z₁ z₂ : ℕ) :
      MemLp (fun ω => D.pointSourceHeight ω z₁ z₂) 2 uniformInputMeasure ∧
      (∫ ω, (D.pointSourceHeight ω z₁ z₂) ^ 2 ∂uniformInputMeasure) ≤
        (Cs + 2 * (Ma + Mb) + 1) * ((z₁ + z₂ : ℕ) : ℝ) ^ 2 := by
    let U : (InputSite → ℝ) → ℝ := fun ω =>
      D.coupledHeight s₀ (-s₀) ω (1 + z₁) (1 + z₂) - D.coupledHeight s₀ (-s₀) ω 1 1
    let L : (InputSite → ℝ) → ℝ := fun ω =>
      (∑ i ∈ Finset.range z₁, D.rewardA (ω (.bulk (i + 1) 0))) +
        (∑ j ∈ Finset.range z₂, D.rewardB (ω (.bulk z₁ (j + 1))))
    have hU_id : IdentDistrib U (fun ω => D.coupledHeight s₀ (-s₀) ω z₁ z₂)
        uniformInputMeasure uniformInputMeasure :=
      hrec_id.comp (measurable_pi_apply (z₁, z₂))
    have hU_mem : MemLp U 2 uniformInputMeasure := hU_id.memLp_iff.mpr (hCs z₁ z₂).1
    have hU_sq : (∫ ω, (U ω) ^ 2 ∂uniformInputMeasure) ≤ Cs * ((z₁ + z₂ : ℕ) : ℝ) ^ 2 := by
      have heq := (hU_id.comp (measurable_id.pow_const 2)).integral_eq
      change (∫ ω, (U ω) ^ 2 ∂uniformInputMeasure) =
        ∫ ω, (D.coupledHeight s₀ (-s₀) ω z₁ z₂) ^ 2 ∂uniformInputMeasure at heq
      rw [heq]
      exact (hCs z₁ z₂).2
    have hA_mem (i : ℕ) : MemLp (fun ω => D.rewardA (ω (.bulk (i + 1) 0))) 2 uniformInputMeasure :=
      hBI.memLp_a.comp_measurePreserving
        (measurePreserving_eval_infinitePi (fun _ : InputSite => 𝒰) (.bulk (i + 1) 0))
    have hB_mem (j : ℕ) : MemLp (fun ω => D.rewardB (ω (.bulk z₁ (j + 1)))) 2 uniformInputMeasure :=
      hBI.memLp_b.comp_measurePreserving
        (measurePreserving_eval_infinitePi (fun _ : InputSite => 𝒰) (.bulk z₁ (j + 1)))
    have hL1_mem : MemLp (fun ω => ∑ i ∈ Finset.range z₁, D.rewardA (ω (.bulk (i + 1) 0)))
        2 uniformInputMeasure := memLp_finsetSum _ fun i _ => hA_mem i
    have hL2_mem : MemLp (fun ω => ∑ j ∈ Finset.range z₂, D.rewardB (ω (.bulk z₁ (j + 1))))
        2 uniformInputMeasure := memLp_finsetSum _ fun j _ => hB_mem j
    have hL_mem : MemLp L 2 uniformInputMeasure := hL1_mem.add hL2_mem
    have hL1_sq :
        (∫ ω, (∑ i ∈ Finset.range z₁, D.rewardA (ω (.bulk (i + 1) 0))) ^ 2 ∂uniformInputMeasure) ≤
          (z₁ : ℝ) ^ 2 * Ma := by
      have hpt (ω : InputSite → ℝ) :
          (∑ i ∈ Finset.range z₁, D.rewardA (ω (.bulk (i + 1) 0))) ^ 2 ≤
            (z₁ : ℝ) * ∑ i ∈ Finset.range z₁, (D.rewardA (ω (.bulk (i + 1) 0))) ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range z₁) (fun _ => (1 : ℝ))
          (fun i => D.rewardA (ω (.bulk (i + 1) 0)))
        simpa [Finset.sum_const, nsmul_eq_mul] using hcs
      have hrhs : Integrable (fun ω => (z₁ : ℝ) * ∑ i ∈ Finset.range z₁,
          (D.rewardA (ω (.bulk (i + 1) 0))) ^ 2) uniformInputMeasure :=
        (integrable_finsetSum _ fun i _ => (hA_mem i).integrable_sq).const_mul _
      calc
        (∫ ω, (∑ i ∈ Finset.range z₁, D.rewardA (ω (.bulk (i + 1) 0))) ^ 2 ∂uniformInputMeasure)
            ≤ ∫ ω, (z₁ : ℝ) * ∑ i ∈ Finset.range z₁,
                (D.rewardA (ω (.bulk (i + 1) 0))) ^ 2 ∂uniformInputMeasure :=
              integral_mono hL1_mem.integrable_sq hrhs hpt
        _ = (z₁ : ℝ) * ∑ i ∈ Finset.range z₁,
              ∫ ω, (D.rewardA (ω (.bulk (i + 1) 0))) ^ 2 ∂uniformInputMeasure := by
              rw [integral_const_mul, integral_finsetSum _ fun i _ => (hA_mem i).integrable_sq]
        _ = (z₁ : ℝ) ^ 2 * Ma := by
              have hterm (i : ℕ) :
                  (∫ ω, (D.rewardA (ω (.bulk (i + 1) 0))) ^ 2 ∂uniformInputMeasure) = Ma :=
                (measurePreserving_eval_infinitePi (fun _ : InputSite => 𝒰) (.bulk (i + 1) 0)).hasLaw.integral_comp
                  ((D.measurable_rewardA hD).pow_const 2).aestronglyMeasurable
              simp [hterm, Finset.sum_const, nsmul_eq_mul]; ring
    have hL2_sq :
        (∫ ω, (∑ j ∈ Finset.range z₂, D.rewardB (ω (.bulk z₁ (j + 1)))) ^ 2 ∂uniformInputMeasure) ≤
          (z₂ : ℝ) ^ 2 * Mb := by
      have hpt (ω : InputSite → ℝ) :
          (∑ j ∈ Finset.range z₂, D.rewardB (ω (.bulk z₁ (j + 1)))) ^ 2 ≤
            (z₂ : ℝ) * ∑ j ∈ Finset.range z₂, (D.rewardB (ω (.bulk z₁ (j + 1)))) ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range z₂) (fun _ => (1 : ℝ))
          (fun j => D.rewardB (ω (.bulk z₁ (j + 1))))
        simpa [Finset.sum_const, nsmul_eq_mul] using hcs
      have hrhs : Integrable (fun ω => (z₂ : ℝ) * ∑ j ∈ Finset.range z₂,
          (D.rewardB (ω (.bulk z₁ (j + 1)))) ^ 2) uniformInputMeasure :=
        (integrable_finsetSum _ fun j _ => (hB_mem j).integrable_sq).const_mul _
      calc
        (∫ ω, (∑ j ∈ Finset.range z₂, D.rewardB (ω (.bulk z₁ (j + 1)))) ^ 2 ∂uniformInputMeasure)
            ≤ ∫ ω, (z₂ : ℝ) * ∑ j ∈ Finset.range z₂,
                (D.rewardB (ω (.bulk z₁ (j + 1)))) ^ 2 ∂uniformInputMeasure :=
              integral_mono hL2_mem.integrable_sq hrhs hpt
        _ = (z₂ : ℝ) * ∑ j ∈ Finset.range z₂,
              ∫ ω, (D.rewardB (ω (.bulk z₁ (j + 1)))) ^ 2 ∂uniformInputMeasure := by
              rw [integral_const_mul, integral_finsetSum _ fun j _ => (hB_mem j).integrable_sq]
        _ = (z₂ : ℝ) ^ 2 * Mb := by
              have hterm (j : ℕ) :
                  (∫ ω, (D.rewardB (ω (.bulk z₁ (j + 1)))) ^ 2 ∂uniformInputMeasure) = Mb :=
                (measurePreserving_eval_infinitePi (fun _ : InputSite => 𝒰) (.bulk z₁ (j + 1))).hasLaw.integral_comp
                  ((D.measurable_rewardB hD).pow_const 2).aestronglyMeasurable
              simp [hterm, Finset.sum_const, nsmul_eq_mul]; ring
    have hL_sq : (∫ ω, (L ω) ^ 2 ∂uniformInputMeasure) ≤
        2 * (Ma + Mb) * ((z₁ + z₂ : ℕ) : ℝ) ^ 2 := by
      have hpt (ω : InputSite → ℝ) :
          (L ω) ^ 2 ≤
            2 * (∑ i ∈ Finset.range z₁, D.rewardA (ω (.bulk (i + 1) 0))) ^ 2 +
              2 * (∑ j ∈ Finset.range z₂, D.rewardB (ω (.bulk z₁ (j + 1)))) ^ 2 := by
        dsimp [L]
        nlinarith [sq_nonneg ((∑ i ∈ Finset.range z₁, D.rewardA (ω (.bulk (i + 1) 0))) -
          (∑ j ∈ Finset.range z₂, D.rewardB (ω (.bulk z₁ (j + 1)))))]
      calc
        (∫ ω, (L ω) ^ 2 ∂uniformInputMeasure)
            ≤ ∫ ω, (2 * (∑ i ∈ Finset.range z₁, D.rewardA (ω (.bulk (i + 1) 0))) ^ 2 +
                2 * (∑ j ∈ Finset.range z₂, D.rewardB (ω (.bulk z₁ (j + 1)))) ^ 2)
                ∂uniformInputMeasure :=
              integral_mono hL_mem.integrable_sq
                ((hL1_mem.integrable_sq.const_mul 2).add (hL2_mem.integrable_sq.const_mul 2)) hpt
        _ = 2 * (∫ ω, (∑ i ∈ Finset.range z₁, D.rewardA (ω (.bulk (i + 1) 0))) ^ 2
                ∂uniformInputMeasure) +
              2 * (∫ ω, (∑ j ∈ Finset.range z₂, D.rewardB (ω (.bulk z₁ (j + 1)))) ^ 2
                ∂uniformInputMeasure) := by
              rw [integral_add (hL1_mem.integrable_sq.const_mul 2) (hL2_mem.integrable_sq.const_mul 2),
                integral_const_mul, integral_const_mul]
        _ ≤ 2 * ((z₁ : ℝ) ^ 2 * Ma) + 2 * ((z₂ : ℝ) ^ 2 * Mb) := by linarith
        _ ≤ 2 * (Ma + Mb) * ((z₁ + z₂ : ℕ) : ℝ) ^ 2 := by
              push_cast
              have hz1 : (0 : ℝ) ≤ (z₁ : ℝ) := Nat.cast_nonneg z₁
              have hz2 : (0 : ℝ) ≤ (z₂ : ℝ) := Nat.cast_nonneg z₂
              have h1 : (z₁ : ℝ) ^ 2 ≤ ((z₁ : ℝ) + (z₂ : ℝ)) ^ 2 := by nlinarith
              have h2 : (z₂ : ℝ) ^ 2 ≤ ((z₁ : ℝ) + (z₂ : ℝ)) ^ 2 := by nlinarith
              nlinarith [sq_nonneg ((z₁ : ℝ) + (z₂ : ℝ))]
    -- Sandwich `L ω ≤ H□_{o+z} ω ≤ U ω` a.s., hence `(H□)^2 ≤ U^2 + L^2` a.s.
    have hsand_sq : ∀ᵐ ω ∂uniformInputMeasure,
        (D.pointSourceHeight ω z₁ z₂) ^ 2 ≤ (U ω) ^ 2 + (L ω) ^ 2 := by
      filter_upwards [D.ae_pointSource_admissible hBI, hdom_ae] with ω ⟨_, hfa, hfb, hps_dom⟩ hdom
      have hlo : L ω ≤ D.pointSourceHeight ω z₁ z₂ :=
        D.pointSource_path_lower hps_dom hfa hfb z₁ z₂
      have hhi : D.pointSourceHeight ω z₁ z₂ ≤ U ω := hdom z₁ z₂
      rcases le_total 0 (D.pointSourceHeight ω z₁ z₂) with h0 | h0
      · have : (D.pointSourceHeight ω z₁ z₂) ^ 2 ≤ (U ω) ^ 2 := by nlinarith
        linarith [sq_nonneg (L ω)]
      · have : (D.pointSourceHeight ω z₁ z₂) ^ 2 ≤ (L ω) ^ 2 := by nlinarith
        linarith [sq_nonneg (U ω)]
    have hps_sq_int : Integrable (fun ω => (D.pointSourceHeight ω z₁ z₂) ^ 2) uniformInputMeasure := by
      refine (hU_mem.integrable_sq.add hL_mem.integrable_sq).mono'
        (((D.measurable_pointSourceHeight hD z₁ z₂).pow_const 2).aestronglyMeasurable) ?_
      filter_upwards [hsand_sq] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hω
    have hps_mem : MemLp (fun ω => D.pointSourceHeight ω z₁ z₂) 2 uniformInputMeasure :=
      (memLp_two_iff_integrable_sq (D.measurable_pointSourceHeight hD z₁ z₂).aestronglyMeasurable).mpr
        hps_sq_int
    refine ⟨hps_mem, ?_⟩
    calc
      (∫ ω, (D.pointSourceHeight ω z₁ z₂) ^ 2 ∂uniformInputMeasure)
          ≤ ∫ ω, ((U ω) ^ 2 + (L ω) ^ 2) ∂uniformInputMeasure :=
            integral_mono_ae hps_sq_int (hU_mem.integrable_sq.add hL_mem.integrable_sq) hsand_sq
      _ = (∫ ω, (U ω) ^ 2 ∂uniformInputMeasure) + (∫ ω, (L ω) ^ 2 ∂uniformInputMeasure) :=
            integral_add hU_mem.integrable_sq hL_mem.integrable_sq
      _ ≤ Cs * ((z₁ + z₂ : ℕ) : ℝ) ^ 2 + 2 * (Ma + Mb) * ((z₁ + z₂ : ℕ) : ℝ) ^ 2 :=
            add_le_add hU_sq hL_sq
      _ ≤ (Cs + 2 * (Ma + Mb) + 1) * ((z₁ + z₂ : ℕ) : ℝ) ^ 2 := by
            nlinarith [sq_nonneg ((z₁ + z₂ : ℕ) : ℝ)]
  exact ⟨fun z₁ z₂ => (hpoint z₁ z₂).1,
    Cs + 2 * (Ma + Mb) + 1, by positivity, fun z₁ z₂ => (hpoint z₁ z₂).2⟩

end Probability

end LatticeGrowth.ConditionalUpdate
