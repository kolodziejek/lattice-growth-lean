module

public import LatticeGrowth.Model.Frontier
public import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.Linarith

/-! # Mean and covariance of the stationary height

The northeast sides of a rectangle have the same joint law as its coordinate
axes. Telescoping the increments gives the rectangle boundary law and the two
covariance identities in `prop:moments`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)

theorem inputHeight_bottom (m : ℕ) (ω : InputSite → ℝ) :
    D.inputHeight ω m 0 = ∑ i ∈ Finset.range m, ω (.bottom i) := by
  induction m with
  | zero => simp [inputHeight, heightField]
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; exact height_bottom_succ ..

theorem inputHeight_left (n : ℕ) (ω : InputSite → ℝ) :
    D.inputHeight ω 0 n = ∑ j ∈ Finset.range n, ω (.left j) := by
  induction n with
  | zero => simp [inputHeight, heightField]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; exact height_left_succ ..

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
local notation "P" => inputMeasure μ ν

/-- The two sums on the north and east sides have the same joint law as the bottom
and left heights, including rectangles with a zero side (`eq:rectangle-boundary-law`). -/
theorem rectangle_boundary_law (m n : ℕ) :
    IdentDistrib
      (fun ω => (D.inputHeight ω m n - D.inputHeight ω 0 n,
        D.inputHeight ω m n - D.inputHeight ω m 0))
      (fun ω => (D.inputHeight ω m 0, D.inputHeight ω 0 n)) P P := by
  let S := Finset.range m ×ˢ Finset.range n
  have hS : IsCellIdeal S := by
    rintro ⟨i,j⟩ hij ⟨x,y⟩ hx hy
    simp only [S, Finset.mem_product, Finset.mem_range] at hij ⊢
    exact ⟨lt_of_le_of_lt hx hij.1, lt_of_le_of_lt hy hij.2⟩
  have hcol (i : ℕ) (hi : i < m) : colHeight S i = n := by
    have eq (r : ℕ) : r < colHeight S i ↔ r < n := by
      rw [← hS.mem_iff_lt_colHeight]
      simp [S, hi]
    have := eq n
    have := eq (colHeight S i)
    omega
  have hrow (j : ℕ) (hj : j < n) : rowWidth S j = m := by
    have eq (r : ℕ) : r < rowWidth S j ↔ r < m := by
      rw [← hS.mem_iff_lt_rowWidth]
      simp [S, hj]
    have := eq m
    have := eq (rowWidth S j)
    omega
  let B := fun ω => (D.inputHeight ω m 0, D.inputHeight ω 0 n)
  have heq : (fun ω => (D.inputHeight ω m n - D.inputHeight ω 0 n,
        D.inputHeight ω m n - D.inputHeight ω m 0)) = B ∘ D.frontierEnvironment S := by
    funext ω
    apply Prod.ext
    · change D.inputHeight ω m n - D.inputHeight ω 0 n = D.inputHeight (D.frontierEnvironment S ω) m 0
      rw [D.inputHeight_bottom, ← Finset.sum_range_sub (fun i => D.inputHeight ω i n)]
      exact Finset.sum_congr rfl fun i hi => by
        simp [frontierEnvironment, hcol i (Finset.mem_range.mp hi), horizontal]
    · change D.inputHeight ω m n - D.inputHeight ω m 0 = D.inputHeight (D.frontierEnvironment S ω) 0 n
      rw [D.inputHeight_left, ← Finset.sum_range_sub (fun j => D.inputHeight ω m j)]
      exact Finset.sum_congr rfl fun j hj => by
        simp [frontierEnvironment, hrow j (Finset.mem_range.mp hj), vertical]
  rw [heq]
  have mp := D.measurePreserving_frontierEnvironment hS
  have hid : IdentDistrib (D.frontierEnvironment S) id P P :=
    mp.hasLaw.identDistrib (MeasurePreserving.id P).hasLaw
  exact hid.comp ((D.measurable_inputHeight m 0).prodMk (D.measurable_inputHeight 0 n))

private theorem sum_integral {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {σ : Measure ℝ} {Z : ℕ → Ω → ℝ} (hZ : ∀ i, HasLaw (Z i) σ Q)
    (hσ : Integrable id σ) (n : ℕ) :
    Integrable (fun ω => ∑ i ∈ Finset.range n, Z i ω) Q ∧
      (∫ ω, ∑ i ∈ Finset.range n, Z i ω ∂Q) = n * ∫ x, x ∂σ := by
  have hi (i : ℕ) := (hZ i).integrable hσ
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [(hZ _).integral_eq, nsmul_eq_mul]

private theorem sum_variance {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {σ : Measure ℝ} {Z : ℕ → Ω → ℝ} (hZ : ∀ i, HasLaw (Z i) σ Q) (hInd : iIndepFun Z Q)
    (hσ : MemLp id 2 σ) (n : ℕ) :
    MemLp (fun ω => ∑ i ∈ Finset.range n, Z i ω) 2 Q ∧
      Var[fun ω => ∑ i ∈ Finset.range n, Z i ω; Q] = n * Var[id; σ] := by
  have hi (i : ℕ) := (hZ i).memLp hσ
  refine ⟨memLp_finsetSum _ (fun i _ => hi i), ?_⟩
  have hs := IndepFun.variance_sum (s := Finset.range n) (fun i _ => hi i)
    (fun _ _ _ _ hij => hInd.indepFun hij)
  have hfun : (∑ i ∈ Finset.range n, Z i) = (fun ω => ∑ i ∈ Finset.range n, Z i ω) := by
    funext ω; simp
  simpa [hfun, (hZ _).variance_eq, nsmul_eq_mul] using hs

private theorem bottom_hasLaw (i : ℕ) : HasLaw (fun ω : InputSite → ℝ => ω (.bottom i)) μ P :=
  inputCoordinate_hasLaw μ ν (.bottom i)

private theorem left_hasLaw (j : ℕ) : HasLaw (fun ω : InputSite → ℝ => ω (.left j)) ν P :=
  inputCoordinate_hasLaw μ ν (.left j)

/-- The first assertion of `prop:moments` (`eq:mean`). Finite first absolute
moments suffice for integrability of the height and its exact mean. -/
theorem height_mean (hμ : Integrable id μ) (hν : Integrable id ν) (m n : ℕ) :
    Integrable (fun ω => D.inputHeight ω m n) P ∧
      (∫ ω, D.inputHeight ω m n ∂P) = m * (∫ x, x ∂μ) + n * ∫ y, y ∂ν := by
  let H := fun ω => D.inputHeight ω m n
  let B := fun ω => D.inputHeight ω m 0
  let L := fun ω => D.inputHeight ω 0 n
  have hb : Integrable B P ∧ (∫ ω, B ω ∂P) = m * ∫ x, x ∂μ := by
    simpa only [B, D.inputHeight_bottom] using sum_integral (bottom_hasLaw (μ := μ) (ν := ν)) hμ m
  have hl : Integrable L P ∧ (∫ ω, L ω ∂P) = n * ∫ y, y ∂ν := by
    simpa only [L, D.inputHeight_left] using sum_integral (left_hasLaw (μ := μ) (ν := ν)) hν n
  have htop : IdentDistrib (H - L) B P P := (D.rectangle_boundary_law m n).comp measurable_fst
  have ht := htop.integrable_iff.mpr hb.1
  have heq : H = (H - L) + L := (sub_add_cancel ..).symm
  change Integrable H P ∧ (∫ ω, H ω ∂P) = _
  rw [heq]
  refine ⟨ht.add hl.1, ?_⟩
  change (∫ ω, (H - L) ω + L ω ∂P) = _
  rw [integral_add ht hl.1, htop.integral_eq, hb.2, hl.2]

/-- Square integrability and variance of the bottom axis sum in `prop:EW-variance`. -/
theorem bottom_variance (hμ : MemLp id 2 μ) (m : ℕ) :
    MemLp (fun ω => D.inputHeight ω m 0) 2 P ∧
      Var[fun ω => D.inputHeight ω m 0; P] = m * Var[id; μ] := by
  have hi := (iIndepFun_inputCoordinate μ ν).precomp (g := InputSite.bottom)
    (fun _ _ h => InputSite.bottom.inj h)
  simpa only [D.inputHeight_bottom] using
    sum_variance (bottom_hasLaw (μ := μ) (ν := ν)) hi hμ m

/-- Square integrability and variance of the left axis sum in `prop:EW-variance`. -/
theorem left_variance (hν : MemLp id 2 ν) (n : ℕ) :
    MemLp (fun ω => D.inputHeight ω 0 n) 2 P ∧
      Var[fun ω => D.inputHeight ω 0 n; P] = n * Var[id; ν] := by
  have hi := (iIndepFun_inputCoordinate μ ν).precomp (g := InputSite.left)
    (fun _ _ h => InputSite.left.inj h)
  simpa only [D.inputHeight_left] using
    sum_variance (left_hasLaw (μ := μ) (ν := ν)) hi hν n

/-- Both identities in `eq:covariance-identities` of `prop:moments` and square
integrability of the height under the manuscript's finite-second-moment assumptions. -/
theorem height_covariance (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) (m n : ℕ) :
    let H := fun ω => D.inputHeight ω m n
    let B := fun ω => D.inputHeight ω m 0
    let L := fun ω => D.inputHeight ω 0 n
    MemLp H 2 P ∧ Var[H; P] = cov[H, B; P] + cov[H, L; P] ∧
      m * Var[id; μ] - n * Var[id; ν] = cov[H, B; P] - cov[H, L; P] := by
  intro H B L
  have hb := D.bottom_variance hμ m
  have hl := D.left_variance hν n
  change MemLp B 2 P ∧ Var[B; P] = _ at hb
  change MemLp L 2 P ∧ Var[L; P] = _ at hl
  have htop : IdentDistrib (H - L) B P P := (D.rectangle_boundary_law m n).comp measurable_fst
  have heast : IdentDistrib (H - B) L P P := (D.rectangle_boundary_law m n).comp measurable_snd
  have hh : MemLp H 2 P := by
    have := (htop.memLp_iff.mpr hb.1).add hl.1
    rwa [sub_add_cancel] at this
  have hx := htop.variance_eq
  have hy := heast.variance_eq
  rw [variance_sub hh hl.1] at hx
  rw [variance_sub hh hb.1] at hy
  exact ⟨hh, by linarith only [hx, hy], by linarith only [hx, hy, hb.2, hl.2]⟩

end LatticeGrowth.ConditionalUpdate
