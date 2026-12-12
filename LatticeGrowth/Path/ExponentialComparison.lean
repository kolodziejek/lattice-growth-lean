module

public import LatticeGrowth.Analysis.PolymerConvexity
public import LatticeGrowth.Model.HeightMonotonicity
public import LatticeGrowth.Path.Finite
public import LatticeGrowth.Stationary.TransitionField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential boundary comparison under exact and approximate polymer convexity

This module combines the local exponential comparison factor `ℬ_{r,u}(v, w)` (`eq:defB`,
`eq:exponential-comparison-factor`) with the backward quenched path recursion (`lem:Q-recursion`,
`boundaryPayoff_le_of_super`) using the hatted transition field `q̂_{i,j} = p_{U_{i,j}}(V̂_{i,j})`.
It proves both axis conclusions of `lem:exponential-boundary-comparison` under `PC` and the
subset comparison with bad-event indicator `lem:variance-barrier` (`eq:variance-barrier`) under
`APC`.
-/

public section

open MeasureTheory Set
open scoped unitInterval

namespace LatticeGrowth

/-- Every backward path exit lies on the horizontal or vertical boundary of its endpoint
rectangle (`eq:path-boundary-exits`). -/
theorem UpRightPath.exit_on_axes {m n : ℕ} (π : UpRightPath m n) :
    (π.exit.1 ≤ m ∧ π.exit.2 = 0) ∨ (π.exit.1 = 0 ∧ π.exit.2 ≤ n) := by
  induction π with
  | origin => exact Or.inl ⟨le_rfl, rfl⟩
  | @east i j π ih => cases j <;> simp_all [UpRightPath.exit]; omega
  | @north i j π ih => cases i <;> simp_all [UpRightPath.exit]; omega

private theorem boundaryPayoff_indicator_exit (q : TransitionField) (J : Set (ℕ × ℕ)) (m n : ℕ) :
    boundaryPayoff q (fun i j => J.indicator 1 (i, j)) (fun _ _ => 0) m n =
      (quenchedPathMeasure q m n).real {π | π.exit ∈ J} := by
  have hzero : ∀ l : List (ℕ × ℕ), (l.map (fun _ : ℕ × ℕ => (0 : ℝ))).sum = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => simp
  have hpay (π : UpRightPath m n) :
      π.payoff (fun i j => J.indicator 1 (i, j)) (fun _ _ => 0) =
        ({π' : UpRightPath m n | π'.exit ∈ J}).indicator (1 : UpRightPath m n → ℝ) π := by
    rw [UpRightPath.payoff, hzero, add_zero]
    by_cases h : π.exit ∈ J <;> simp [h]
  unfold boundaryPayoff
  simp_rw [hpay]
  exact integral_indicator_one (MeasurableSet.of_discrete)

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ConditionalUpdate μ ν}

/-- Single-cell exponential comparison identity (`eq:exponential-comparison-factor`) requiring bulk
uniform agreement only at cell `(i, j)`. -/
theorem exponential_comparison_factor_at (hD : D.MonotoneOnGaps)
    {ωhat ω : InputSite → ℝ} {i j : ℕ} (hu : ωhat (.bulk i j) = ω (.bulk i j))
    (r : ℝ) :
    let F := fun a b => Real.exp (r * (D.inputHeight ω a b - D.inputHeight ωhat a b))
    let qhat := D.transitionField (D.diniRoute hD) ωhat
    let Vhat := D.inputHeight ωhat (i + 1) j - D.inputHeight ωhat i (j + 1)
    let V := D.inputHeight ω (i + 1) j - D.inputHeight ω i (j + 1)
    (1 - (qhat i j).val) * F i (j + 1) + (qhat i j).val * F (i + 1) j =
      D.polymerFactor hD r (ωhat (.bulk i j)) Vhat V * F (i + 1) (j + 1) := by
  intro F qhat Vhat V
  have Hcell (z : InputSite → ℝ) :
      D.inputHeight z (i + 1) (j + 1) =
        D.inputHeight z i (j + 1) +
          D.theta (z (.bulk i j)) (D.inputHeight z (i + 1) j - D.inputHeight z i (j + 1)) :=
    height_cell_succ ..
  have hwest :
      D.inputHeight ω i (j + 1) - D.inputHeight ωhat i (j + 1) =
        (D.inputHeight ω (i + 1) (j + 1) - D.inputHeight ωhat (i + 1) (j + 1)) +
          (D.theta (ωhat (.bulk i j)) Vhat - D.theta (ωhat (.bulk i j)) V) := by
    rw [Hcell ω, Hcell ωhat, ← hu]
    dsimp only [Vhat, V]
    ring
  have hsouth :
      D.inputHeight ω (i + 1) j - D.inputHeight ωhat (i + 1) j =
        (D.inputHeight ω (i + 1) (j + 1) - D.inputHeight ωhat (i + 1) (j + 1)) +
          (D.theta (ωhat (.bulk i j)) Vhat - Vhat - D.theta (ωhat (.bulk i j)) V + V) := by
    rw [Hcell ω, Hcell ωhat, ← hu]
    dsimp only [Vhat, V]
    ring
  have hFw :
      F i (j + 1) =
        Real.exp (r * (D.theta (ωhat (.bulk i j)) Vhat - D.theta (ωhat (.bulk i j)) V)) *
          F (i + 1) (j + 1) := by
    dsimp only [F]
    rw [hwest, ← Real.exp_add]
    congr 1
    ring
  have hFs :
      F (i + 1) j =
        Real.exp (r * (D.theta (ωhat (.bulk i j)) Vhat - Vhat -
          D.theta (ωhat (.bulk i j)) V + V)) * F (i + 1) (j + 1) := by
    dsimp only [F]
    rw [hsouth, ← Real.exp_add]
    congr 1
    ring
  have hq : (qhat i j).val = (D.diniRoute hD (ωhat (.bulk i j), Vhat)).val := rfl
  rw [hFw, hFs, hq]
  unfold polymerFactor
  ring

/-- Pointwise local exponential comparison identity (`eq:exponential-comparison-factor`) for two
fields sharing bulk uniforms under the hatted transition field. -/
theorem exponential_comparison_factor (hD : D.MonotoneOnGaps)
    {ωhat ω : InputSite → ℝ} (hu : ∀ i j, ωhat (.bulk i j) = ω (.bulk i j))
    (r : ℝ) (i j : ℕ) :
    let F := fun a b => Real.exp (r * (D.inputHeight ω a b - D.inputHeight ωhat a b))
    let qhat := D.transitionField (D.diniRoute hD) ωhat
    let Vhat := D.inputHeight ωhat (i + 1) j - D.inputHeight ωhat i (j + 1)
    let V := D.inputHeight ω (i + 1) j - D.inputHeight ω i (j + 1)
    (1 - (qhat i j).val) * F i (j + 1) + (qhat i j).val * F (i + 1) j =
      D.polymerFactor hD r (ωhat (.bulk i j)) Vhat V * F (i + 1) (j + 1) :=
  exponential_comparison_factor_at hD (hu i j) r

/-- Core finite-path exponential superharmonic comparison: if `ℬ_{r, U_{i,j}}(V̂_{i,j}, V_{i,j}) ≤ e^c`
for `c ≥ 0` on the `m × n` rectangle and `Ĥ ≤ H` on the boundary points of `J` in the `m × n`
rectangle, then `Q̂_{m,n}(exit ∈ J) ≤ exp(r (H_{m,n} - Ĥ_{m,n}) + (m + n) c)`. -/
private theorem quenched_exit_le_exp_of_polymerFactor_le (hD : D.MonotoneOnGaps)
    {ωhat ω : InputSite → ℝ} (m n : ℕ)
    (hu : ∀ i < m, ∀ j < n, ωhat (.bulk i j) = ω (.bulk i j))
    {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (J : Set (ℕ × ℕ))
    (hJ : ∀ p ∈ J, ((p.1 ≤ m ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 ≤ n)) →
      D.inputHeight ωhat p.1 p.2 ≤ D.inputHeight ω p.1 p.2)
    (hloc : ∀ i < m, ∀ j < n,
      D.polymerFactor hD r (ωhat (.bulk i j))
        (D.inputHeight ωhat (i + 1) j - D.inputHeight ωhat i (j + 1))
        (D.inputHeight ω (i + 1) j - D.inputHeight ω i (j + 1)) ≤ Real.exp c) :
    (quenchedPathMeasure (D.transitionField (D.diniRoute hD) ωhat) m n).real
        {π | π.exit ∈ J} ≤
      Real.exp (r * (D.inputHeight ω m n - D.inputHeight ωhat m n) + ((m : ℝ) + (n : ℝ)) * c) := by
  let qhat := D.transitionField (D.diniRoute hD) ωhat
  let F := fun a b => Real.exp (r * (D.inputHeight ω a b - D.inputHeight ωhat a b))
  let K := fun a b =>
    Real.exp (r * (D.inputHeight ω a b - D.inputHeight ωhat a b) + ((a : ℝ) + (b : ℝ)) * c)
  let b := fun a d => J.indicator (1 : ℕ × ℕ → ℝ) (a, d)
  have hb (i : ℕ) (him : i ≤ m) : b i 0 ≤ K i 0 := by
    by_cases hi : (i, 0) ∈ J
    · have hle := hJ (i, 0) hi (Or.inl ⟨him, rfl⟩)
      have hexp : 0 ≤ r * (D.inputHeight ω i 0 - D.inputHeight ωhat i 0) + ((i : ℝ) + (0 : ℕ)) * c :=
        add_nonneg (mul_nonneg hr (sub_nonneg.mpr hle)) (mul_nonneg (by positivity) hc)
      simpa [b, K, hi] using hexp
    · simpa [b, hi] using (Real.exp_pos _).le
  have hl (j : ℕ) (hjn : j ≤ n) : b 0 j ≤ K 0 j := by
    by_cases hj : (0, j) ∈ J
    · have hle := hJ (0, j) hj (Or.inr ⟨rfl, hjn⟩)
      have hexp : 0 ≤ r * (D.inputHeight ω 0 j - D.inputHeight ωhat 0 j) + ((0 : ℕ) + (j : ℝ)) * c :=
        add_nonneg (mul_nonneg hr (sub_nonneg.mpr hle)) (mul_nonneg (by positivity) hc)
      simpa [b, K, hj] using hexp
    · simpa [b, hj] using (Real.exp_pos _).le
  have hstep (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < n) :
      (1 - (qhat i j).val) * K i (j + 1) + (qhat i j).val * K (i + 1) j + 0 ≤
        K (i + 1) (j + 1) := by
    have hKw : K i (j + 1) = F i (j + 1) * Real.exp (((i : ℝ) + (j : ℝ) + 1) * c) := by
      dsimp only [K, F]
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have hKs : K (i + 1) j = F (i + 1) j * Real.exp (((i : ℝ) + (j : ℝ) + 1) * c) := by
      dsimp only [K, F]
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have hKnext :
        K (i + 1) (j + 1) =
          Real.exp c * F (i + 1) (j + 1) * Real.exp (((i : ℝ) + (j : ℝ) + 1) * c) := by
      dsimp only [K, F]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [add_zero, hKw, hKs, hKnext]
    have hcomb :
        (1 - (qhat i j).val) * (F i (j + 1) * Real.exp (((i : ℝ) + (j : ℝ) + 1) * c)) +
          (qhat i j).val * (F (i + 1) j * Real.exp (((i : ℝ) + (j : ℝ) + 1) * c)) =
        ((1 - (qhat i j).val) * F i (j + 1) + (qhat i j).val * F (i + 1) j) *
          Real.exp (((i : ℝ) + (j : ℝ) + 1) * c) := by
      ring
    rw [hcomb, exponential_comparison_factor_at hD (hu i hi j hj) r]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hloc i hi j hj) (Real.exp_pos _).le)
      (Real.exp_pos _).le
  have hsuper := boundaryPayoff_le_of_super qhat b (fun _ _ => 0) K m n hb hl hstep m le_rfl n le_rfl
  rwa [boundaryPayoff_indicator_exit] at hsuper

/-- Pointwise interior gap condition `𝒢_{m,n}(r)` (`eq:gap_ineq`) for a pair of input arrays
`(ωhat, ω)`: at every interior cell `(i, j)` with `i < m` and `j < n`,
`-(log (1 / r)) ^ 2 ≤ V̂_{i,j} ≤ V_{i,j}`. -/
@[expose] noncomputable def BarrierGapGood (D : ConditionalUpdate μ ν)
    (ωhat ω : InputSite → ℝ) (m n : ℕ) (r : ℝ) : Prop :=
  ∀ i < m, ∀ j < n,
    -(Real.log (1 / r)) ^ 2 ≤
      D.inputHeight ωhat (i + 1) j - D.inputHeight ωhat i (j + 1) ∧
    D.inputHeight ωhat (i + 1) j - D.inputHeight ωhat i (j + 1) ≤
      D.inputHeight ω (i + 1) j - D.inputHeight ω i (j + 1)

/-- The set `𝒢_{m,n}(r)` (`eq:gap_ineq`) of pairs `(ωhat, ω)` satisfying `BarrierGapGood`, so that
`(D.barrierGoodSet m n r)ᶜ.indicator 1 (ωhat, ω)` represents `1_{𝒢_{m,n}(r)ᶜ}` in
`eq:variance-barrier`. -/
@[expose] noncomputable def barrierGoodSet (D : ConditionalUpdate μ ν)
    (m n : ℕ) (r : ℝ) : Set ((InputSite → ℝ) × (InputSite → ℝ)) :=
  {p | D.BarrierGapGood p.1 p.2 m n r}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- The two-environment good gap set `𝒢_{m,n}(r)` (`eq:gap_ineq`) is measurable for all
parameters. -/
theorem measurableSet_barrierGoodSet (D : ConditionalUpdate μ ν) (m n : ℕ) (r : ℝ) :
    MeasurableSet (D.barrierGoodSet m n r) := by
  have heq : D.barrierGoodSet m n r =
      ⋂ i ∈ Finset.range m, ⋂ j ∈ Finset.range n,
        {p : (InputSite → ℝ) × (InputSite → ℝ) |
          -(Real.log (1 / r)) ^ 2 ≤
            D.inputHeight p.1 (i + 1) j - D.inputHeight p.1 i (j + 1)} ∩
        {p : (InputSite → ℝ) × (InputSite → ℝ) |
          D.inputHeight p.1 (i + 1) j - D.inputHeight p.1 i (j + 1) ≤
            D.inputHeight p.2 (i + 1) j - D.inputHeight p.2 i (j + 1)} := by
    ext p
    simp [barrierGoodSet, BarrierGapGood]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun i _ => Finset.measurableSet_biInter _ fun j _ => ?_
  have hVhat : Measurable (fun p : (InputSite → ℝ) × (InputSite → ℝ) =>
      D.inputHeight p.1 (i + 1) j - D.inputHeight p.1 i (j + 1)) :=
    ((D.measurable_inputHeight (i + 1) j).comp measurable_fst).sub
      ((D.measurable_inputHeight i (j + 1)).comp measurable_fst)
  have hV : Measurable (fun p : (InputSite → ℝ) × (InputSite → ℝ) =>
      D.inputHeight p.2 (i + 1) j - D.inputHeight p.2 i (j + 1)) :=
    ((D.measurable_inputHeight (i + 1) j).comp measurable_snd).sub
      ((D.measurable_inputHeight i (j + 1)).comp measurable_snd)
  exact (measurableSet_le measurable_const hVhat).inter (measurableSet_le hVhat hV)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
@[simp] theorem barrierGoodSet_zero_left (D : ConditionalUpdate μ ν) (n : ℕ) (r : ℝ) :
    D.barrierGoodSet 0 n r = univ := by
  ext p
  simp [barrierGoodSet, BarrierGapGood]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
@[simp] theorem barrierGoodSet_zero_right (D : ConditionalUpdate μ ν) (m : ℕ) (r : ℝ) :
    D.barrierGoodSet m 0 r = univ := by
  ext p
  simp [barrierGoodSet, BarrierGapGood]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
@[simp] theorem compl_barrierGoodSet_zero_left (D : ConditionalUpdate μ ν) (n : ℕ) (r : ℝ) :
    (D.barrierGoodSet 0 n r)ᶜ = ∅ := by
  simp

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
@[simp] theorem compl_barrierGoodSet_zero_right (D : ConditionalUpdate μ ν) (m : ℕ) (r : ℝ) :
    (D.barrierGoodSet m 0 r)ᶜ = ∅ := by
  simp

/-- Rectangle-local exponential comparison on boundary subsets under `APC` when `BarrierGapGood`
holds (`lem:variance-barrier`, `eq:variance-barrier` on `𝒢_{m,n}(r)`), requiring bulk-uniform
agreement only for `i < m, j < n` and boundary domination only at exit sites of the `m × n`
rectangle. -/
theorem variance_barrier_of_good_rect {r₀ C_APC : ℝ}
    (hAPC : D.ApproxPolymerConvexWith r₀ C_APC)
    {ωhat ω : InputSite → ℝ}
    (hωhat : ∀ s, ωhat s ∈ inputDomain μ ν s)
    (hω : ∀ s, ω s ∈ inputDomain μ ν s)
    (m n : ℕ) (hu : ∀ i < m, ∀ j < n, ωhat (.bulk i j) = ω (.bulk i j))
    {r : ℝ} (hr : r ∈ Ioc 0 r₀)
    (J : Set (ℕ × ℕ))
    (hJ : ∀ p ∈ J, ((p.1 ≤ m ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 ≤ n)) →
      D.inputHeight ωhat p.1 p.2 ≤ D.inputHeight ω p.1 p.2)
    (hG : D.BarrierGapGood ωhat ω m n r) :
    (quenchedPathMeasure (D.transitionField (D.diniRoute hAPC.monotoneOnGaps) ωhat) m n).real
        {π | π.exit ∈ J} ≤
      Real.exp (r * (D.inputHeight ω m n - D.inputHeight ωhat m n) +
        C_APC * ((m : ℝ) + (n : ℝ)) * r ^ 3) := by
  have h := quenched_exit_le_exp_of_polymerFactor_le hAPC.monotoneOnGaps m n hu hr.1.le
    (mul_nonneg hAPC.nonneg (pow_nonneg hr.1.le 3)) J hJ fun i hi j hj =>
      hAPC.polymerFactor_le (hωhat (.bulk i j)) hr
        (inputGap_mem (D := D) hωhat i j) (inputGap_mem (D := D) hω i j)
        (hG i hi j hj).1 (hG i hi j hj).2
  simpa only [show ((m : ℝ) + (n : ℝ)) * (C_APC * r ^ 3) = C_APC * ((m : ℝ) + (n : ℝ)) * r ^ 3
    by ring] using h

/-- Exponential comparison on boundary subsets under `APC` when `BarrierGapGood` holds
(`lem:variance-barrier`, `eq:variance-barrier` on `𝒢_{m,n}(r)`). -/
theorem variance_barrier_of_good {r₀ C_APC : ℝ}
    (hAPC : D.ApproxPolymerConvexWith r₀ C_APC)
    {ωhat ω : InputSite → ℝ}
    (hωhat : ∀ s, ωhat s ∈ inputDomain μ ν s)
    (hω : ∀ s, ω s ∈ inputDomain μ ν s)
    (hu : ∀ i j, ωhat (.bulk i j) = ω (.bulk i j))
    (m n : ℕ) {r : ℝ} (hr : r ∈ Ioc 0 r₀)
    (J : Set (ℕ × ℕ))
    (hJ : ∀ p ∈ J, D.inputHeight ωhat p.1 p.2 ≤ D.inputHeight ω p.1 p.2)
    (hG : D.BarrierGapGood ωhat ω m n r) :
    (quenchedPathMeasure (D.transitionField (D.diniRoute hAPC.monotoneOnGaps) ωhat) m n).real
        {π | π.exit ∈ J} ≤
      Real.exp (r * (D.inputHeight ω m n - D.inputHeight ωhat m n) +
        C_APC * ((m : ℝ) + (n : ℝ)) * r ^ 3) :=
  variance_barrier_of_good_rect hAPC hωhat hω m n (fun i _ j _ => hu i j) hr J
    (fun p hp _ => hJ p hp) hG

/-- Rectangle-local exponential comparison on boundary subsets under `APC` (`lem:variance-barrier`,
`eq:variance-barrier`), requiring bulk-uniform agreement only for `i < m, j < n` and boundary
domination only on exit sites of the `m × n` rectangle. -/
theorem variance_barrier_rect {r₀ C_APC : ℝ}
    (hAPC : D.ApproxPolymerConvexWith r₀ C_APC)
    {ωhat ω : InputSite → ℝ}
    (hωhat : ∀ s, ωhat s ∈ inputDomain μ ν s)
    (hω : ∀ s, ω s ∈ inputDomain μ ν s)
    (m n : ℕ) (hu : ∀ i < m, ∀ j < n, ωhat (.bulk i j) = ω (.bulk i j))
    {r : ℝ} (hr : r ∈ Ioc 0 r₀)
    (J : Set (ℕ × ℕ))
    (hJ : ∀ p ∈ J, ((p.1 ≤ m ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 ≤ n)) →
      D.inputHeight ωhat p.1 p.2 ≤ D.inputHeight ω p.1 p.2) :
    (quenchedPathMeasure (D.transitionField (D.diniRoute hAPC.monotoneOnGaps) ωhat) m n).real
        {π | π.exit ∈ J} ≤
      Real.exp (r * (D.inputHeight ω m n - D.inputHeight ωhat m n) +
        C_APC * ((m : ℝ) + (n : ℝ)) * r ^ 3) +
      (D.barrierGoodSet m n r)ᶜ.indicator (1 : (InputSite → ℝ) × (InputSite → ℝ) → ℝ)
        (ωhat, ω) := by
  classical
  by_cases hG : D.BarrierGapGood ωhat ω m n r
  · have hmem : (ωhat, ω) ∉ (D.barrierGoodSet m n r)ᶜ := by
      simp [barrierGoodSet, hG]
    rw [indicator_of_notMem hmem, add_zero]
    exact variance_barrier_of_good_rect hAPC hωhat hω m n hu hr J hJ hG
  · have hmem : (ωhat, ω) ∈ (D.barrierGoodSet m n r)ᶜ := by
      simp [barrierGoodSet, hG]
    rw [indicator_of_mem hmem]
    have hprob :
        (quenchedPathMeasure (D.transitionField (D.diniRoute hAPC.monotoneOnGaps) ωhat) m n).real
          {π | π.exit ∈ J} ≤ 1 :=
      (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    have hexp : 0 ≤ Real.exp (r * (D.inputHeight ω m n - D.inputHeight ωhat m n) +
        C_APC * ((m : ℝ) + (n : ℝ)) * r ^ 3) := (Real.exp_pos _).le
    simp only [Pi.one_apply]
    linarith

/-- Exponential comparison on boundary subsets under `APC` (`lem:variance-barrier`,
`eq:variance-barrier`), valid for arbitrary supported boundary data, shared bulk uniforms, all
endpoints `m, n : ℕ`, and any boundary subset `J` on which `Ĥ ≤ H`. -/
theorem variance_barrier {r₀ C_APC : ℝ}
    (hAPC : D.ApproxPolymerConvexWith r₀ C_APC)
    {ωhat ω : InputSite → ℝ}
    (hωhat : ∀ s, ωhat s ∈ inputDomain μ ν s)
    (hω : ∀ s, ω s ∈ inputDomain μ ν s)
    (hu : ∀ i j, ωhat (.bulk i j) = ω (.bulk i j))
    (m n : ℕ) {r : ℝ} (hr : r ∈ Ioc 0 r₀)
    (J : Set (ℕ × ℕ))
    (hJ : ∀ p ∈ J, D.inputHeight ωhat p.1 p.2 ≤ D.inputHeight ω p.1 p.2) :
    (quenchedPathMeasure (D.transitionField (D.diniRoute hAPC.monotoneOnGaps) ωhat) m n).real
        {π | π.exit ∈ J} ≤
      Real.exp (r * (D.inputHeight ω m n - D.inputHeight ωhat m n) +
        C_APC * ((m : ℝ) + (n : ℝ)) * r ^ 3) +
      (D.barrierGoodSet m n r)ᶜ.indicator (1 : (InputSite → ℝ) × (InputSite → ℝ) → ℝ)
        (ωhat, ω) :=
  variance_barrier_rect hAPC hωhat hω m n (fun i _ j _ => hu i j) hr J (fun p hp _ => hJ p hp)

/-- Exact exponential comparison on an arbitrary boundary subset `J` under `PC`
(`lem:exponential-boundary-comparison`). -/
theorem exponential_boundary_comparison_subset {γ : ℝ}
    (hPC : D.PolymerConvexWith γ)
    {ωhat ω : InputSite → ℝ}
    (hωhat : ∀ s, ωhat s ∈ inputDomain μ ν s)
    (hω : ∀ s, ω s ∈ inputDomain μ ν s)
    (hu : ∀ i j, ωhat (.bulk i j) = ω (.bulk i j))
    (m n : ℕ) {r : ℝ} (hr : r ∈ Ioc 0 γ)
    (J : Set (ℕ × ℕ))
    (hJ : ∀ p ∈ J, D.inputHeight ωhat p.1 p.2 ≤ D.inputHeight ω p.1 p.2) :
    (quenchedPathMeasure (D.transitionField (D.diniRoute hPC.monotoneOnGaps) ωhat) m n).real
        {π | π.exit ∈ J} ≤
      Real.exp (r * (D.inputHeight ω m n - D.inputHeight ωhat m n)) := by
  have h := quenched_exit_le_exp_of_polymerFactor_le hPC.monotoneOnGaps m n (fun i _ j _ => hu i j)
    hr.1.le (le_rfl : (0 : ℝ) ≤ 0) J (fun p hp _ => hJ p hp) fun i _ j _ => by
      simpa only [Real.exp_zero] using
        hPC.polymerFactor_le_one (hωhat (.bulk i j)) hr
          (inputGap_mem (D := D) hωhat i j) (inputGap_mem (D := D) hω i j)
  simpa using h

/-- Horizontal axis conclusion of `lem:exponential-boundary-comparison`
(`eq:exponential-exit-comparison`): if `H_{i,0} ≥ Ĥ_{i,0}` for `1 ≤ i ≤ m`, then
`Q̂_{m,n}(τ_X ≥ 1) ≤ exp(r (H_{m,n} - Ĥ_{m,n}))`. -/
theorem exponential_boundary_comparison_horizontal {γ : ℝ}
    (hPC : D.PolymerConvexWith γ)
    {ωhat ω : InputSite → ℝ}
    (hωhat : ∀ s, ωhat s ∈ inputDomain μ ν s)
    (hω : ∀ s, ω s ∈ inputDomain μ ν s)
    (hu : ∀ i j, ωhat (.bulk i j) = ω (.bulk i j))
    (m n : ℕ) {r : ℝ} (hr : r ∈ Ioc 0 γ)
    (hb : ∀ i, 1 ≤ i → i ≤ m → D.inputHeight ωhat i 0 ≤ D.inputHeight ω i 0) :
    (quenchedPathMeasure (D.transitionField (D.diniRoute hPC.monotoneOnGaps) ωhat) m n).real
        {π | 1 ≤ π.exit.1} ≤
      Real.exp (r * (D.inputHeight ω m n - D.inputHeight ωhat m n)) := by
  let J : Set (ℕ × ℕ) := {p | 1 ≤ p.1 ∧ p.1 ≤ m ∧ p.2 = 0}
  have heq : ({π : UpRightPath m n | 1 ≤ π.exit.1} : Set (UpRightPath m n)) =
      {π | π.exit ∈ J} := by
    ext π
    simp only [mem_ofPred_eq, J]
    constructor
    · intro h1
      rcases π.exit_on_axes with ⟨hle, h2⟩ | ⟨h0, _⟩
      · exact ⟨h1, hle, h2⟩
      · omega
    · exact fun h => h.1
  rw [heq]
  exact exponential_boundary_comparison_subset hPC hωhat hω hu m n hr J
    fun p hp => hp.2.2 ▸ hb p.1 hp.1 hp.2.1

/-- Vertical axis conclusion of `lem:exponential-boundary-comparison`: if `H_{0,j} ≥ Ĥ_{0,j}` for
`1 ≤ j ≤ n`, then `Q̂_{m,n}(τ_Y ≥ 1) ≤ exp(r (H_{m,n} - Ĥ_{m,n}))`. -/
theorem exponential_boundary_comparison_vertical {γ : ℝ}
    (hPC : D.PolymerConvexWith γ)
    {ωhat ω : InputSite → ℝ}
    (hωhat : ∀ s, ωhat s ∈ inputDomain μ ν s)
    (hω : ∀ s, ω s ∈ inputDomain μ ν s)
    (hu : ∀ i j, ωhat (.bulk i j) = ω (.bulk i j))
    (m n : ℕ) {r : ℝ} (hr : r ∈ Ioc 0 γ)
    (hl : ∀ j, 1 ≤ j → j ≤ n → D.inputHeight ωhat 0 j ≤ D.inputHeight ω 0 j) :
    (quenchedPathMeasure (D.transitionField (D.diniRoute hPC.monotoneOnGaps) ωhat) m n).real
        {π | 1 ≤ π.exit.2} ≤
      Real.exp (r * (D.inputHeight ω m n - D.inputHeight ωhat m n)) := by
  let J : Set (ℕ × ℕ) := {p | p.1 = 0 ∧ 1 ≤ p.2 ∧ p.2 ≤ n}
  have heq : ({π : UpRightPath m n | 1 ≤ π.exit.2} : Set (UpRightPath m n)) =
      {π | π.exit ∈ J} := by
    ext π
    simp only [mem_ofPred_eq, J]
    constructor
    · intro h1
      rcases π.exit_on_axes with ⟨_, h0⟩ | ⟨h0, hle⟩
      · omega
      · exact ⟨h0, h1, hle⟩
    · exact fun h => h.2.1
  rw [heq]
  exact exponential_boundary_comparison_subset hPC hωhat hω hu m n hr J
    fun p hp => hp.1 ▸ hl p.2 hp.2.1 hp.2.2

/-- Bundled statement of both axis conclusions in `lem:exponential-boundary-comparison`. -/
theorem exponential_boundary_comparison {γ : ℝ}
    (hPC : D.PolymerConvexWith γ)
    {ωhat ω : InputSite → ℝ}
    (hωhat : ∀ s, ωhat s ∈ inputDomain μ ν s)
    (hω : ∀ s, ω s ∈ inputDomain μ ν s)
    (hu : ∀ i j, ωhat (.bulk i j) = ω (.bulk i j))
    (m n : ℕ) {r : ℝ} (hr : r ∈ Ioc 0 γ) :
    let Qhat := quenchedPathMeasure (D.transitionField (D.diniRoute hPC.monotoneOnGaps) ωhat) m n
    ((∀ i, 1 ≤ i → i ≤ m → D.inputHeight ωhat i 0 ≤ D.inputHeight ω i 0) →
      Qhat.real {π | 1 ≤ π.exit.1} ≤
        Real.exp (r * (D.inputHeight ω m n - D.inputHeight ωhat m n))) ∧
    ((∀ j, 1 ≤ j → j ≤ n → D.inputHeight ωhat 0 j ≤ D.inputHeight ω 0 j) →
      Qhat.real {π | 1 ≤ π.exit.2} ≤
        Real.exp (r * (D.inputHeight ω m n - D.inputHeight ωhat m n))) :=
  ⟨exponential_boundary_comparison_horizontal hPC hωhat hω hu m n hr,
    exponential_boundary_comparison_vertical hPC hωhat hω hu m n hr⟩

end ConditionalUpdate

end LatticeGrowth
