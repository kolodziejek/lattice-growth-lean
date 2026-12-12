module

public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar two-sided cubic-MGF-to-upper-tail estimate

This module formalizes the scalar MGF-to-tail implication used to pass from Proposition
`prop:tails-mgf` to the moderate-deviation upper-tail bounds `eq:upper-tail` in Theorem
`thm:tails` (following Proposition A.1 of Landon–Sosoe). Exponential Markov at a small scaled tilt
`λ = b₁ √t N^{-1/3}` yields the upper estimate, while a second-moment Cauchy–Schwarz /
Paley–Zygmund estimate on `exp(λ Z)` at a large scaled tilt `λ = b₂ √t N^{-1/3}` with `2λ ≤ λ₀`
yields the matching lower estimate on the same upper-tail event `{Z ≥ t N^{1/3}}`.
-/

public section

open MeasureTheory ProbabilityTheory Set Real

namespace LatticeGrowth

/-- Elementary set-integral Cauchy–Schwarz inequality `(∫_E f ∂P)^2 ≤ P.real E * ∫ f^2 ∂P` for a
nonnegative function `f` with `f` and `f^2` integrable on a finite measure space. -/
private theorem sq_setIntegral_le_measureReal_mul_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} {E : Set Ω}
    (hf : Integrable f P) (hf2 : Integrable (fun ω => (f ω) ^ 2) P)
    (hpos : 0 < ∫ ω in E, f ω ∂P) :
    (∫ ω in E, f ω ∂P) ^ 2 ≤ P.real E * ∫ ω, (f ω) ^ 2 ∂P := by
  let I : ℝ := ∫ ω in E, f ω ∂P
  let M₂ : ℝ := ∫ ω, (f ω) ^ 2 ∂P
  have hM₂_nonneg : 0 ≤ M₂ := integral_nonneg fun ω => sq_nonneg (f ω)
  have hM₂_ge : ∫ ω in E, (f ω) ^ 2 ∂P ≤ M₂ :=
    setIntegral_le_integral hf2 (ae_of_all _ fun ω => sq_nonneg (f ω))
  rcases hM₂_nonneg.eq_or_lt with hM₂0 | hM₂_pos
  · have hE2 : ∫ ω in E, (f ω) ^ 2 ∂P ≤ 0 := hM₂_ge.trans_eq hM₂0.symm
    have hpoint (ε : ℝ) (hε : 0 < ε) : I ≤ (1 / (2 * ε)) * (∫ ω in E, (f ω) ^ 2 ∂P) +
        (ε / 2) * P.real E := by
      have hle : ∀ ω, f ω ≤ (1 / (2 * ε)) * (f ω) ^ 2 + ε / 2 := by
        intro ω
        have hsq : 0 ≤ (f ω - ε) ^ 2 := sq_nonneg _
        have h1 : 2 * ε * f ω ≤ (f ω) ^ 2 + ε ^ 2 := by nlinarith
        have h2 : f ω ≤ ((f ω) ^ 2 + ε ^ 2) / (2 * ε) :=
          (le_div_iff₀ (by positivity)).mpr (by linarith)
        refine h2.trans_eq ?_
        field_simp
      have hint_rhs : IntegrableOn (fun ω => (1 / (2 * ε)) * (f ω) ^ 2 + ε / 2) E P :=
        (hf2.integrableOn.const_mul _).add (integrableOn_const (measure_ne_top P E))
      calc
        I ≤ ∫ ω in E, ((1 / (2 * ε)) * (f ω) ^ 2 + ε / 2) ∂P :=
          integral_mono hf.integrableOn hint_rhs hle
        _ = (1 / (2 * ε)) * (∫ ω in E, (f ω) ^ 2 ∂P) + (ε / 2) * P.real E := by
          rw [integral_add (hf2.integrableOn.const_mul _)
            (integrableOn_const (measure_ne_top P E)), integral_const_mul, setIntegral_const,
            smul_eq_mul, mul_comm (P.real E)]
    have h0 : (∫ ω in E, (f ω) ^ 2 ∂P) = 0 :=
      le_antisymm hE2 (integral_nonneg fun ω => sq_nonneg (f ω))
    have hPpos : 0 < P.real E := by
      refine lt_of_le_of_ne measureReal_nonneg fun hP0 => ?_
      have h := hpoint I hpos
      rw [h0, ← hP0] at h
      linarith
    have h := hpoint (I / P.real E) (by positivity)
    rw [h0, mul_zero, zero_add, div_mul_eq_mul_div, div_mul_cancel₀ _ hPpos.ne'] at h
    linarith
  · let α : ℝ := M₂ / I
    have hα : 0 < α := div_pos hM₂_pos hpos
    have hle : ∀ ω, f ω ≤ (1 / (2 * α)) * (f ω) ^ 2 + α / 2 := by
      intro ω
      have hsq : 0 ≤ (f ω - α) ^ 2 := sq_nonneg _
      have h1 : 2 * α * f ω ≤ (f ω) ^ 2 + α ^ 2 := by nlinarith
      have h2 : f ω ≤ ((f ω) ^ 2 + α ^ 2) / (2 * α) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      refine h2.trans_eq ?_
      field_simp
    have hint_rhs : IntegrableOn (fun ω => (1 / (2 * α)) * (f ω) ^ 2 + α / 2) E P :=
      (hf2.integrableOn.const_mul _).add (integrableOn_const (measure_ne_top P E))
    have hI_le : I ≤ (1 / (2 * α)) * M₂ + (α / 2) * P.real E := by
      calc
        I ≤ ∫ ω in E, ((1 / (2 * α)) * (f ω) ^ 2 + α / 2) ∂P :=
          integral_mono hf.integrableOn hint_rhs hle
        _ = (1 / (2 * α)) * (∫ ω in E, (f ω) ^ 2 ∂P) + (α / 2) * P.real E := by
          rw [integral_add (hf2.integrableOn.const_mul _)
            (integrableOn_const (measure_ne_top P E)), integral_const_mul, setIntegral_const,
            smul_eq_mul, mul_comm (P.real E)]
        _ ≤ (1 / (2 * α)) * M₂ + (α / 2) * P.real E := by
          gcongr
    have hhalf : (1 / (2 * α)) * M₂ = I / 2 := by
      dsimp [α]
      have hI_ne : I ≠ 0 := hpos.ne'
      have hM_ne : M₂ ≠ 0 := hM₂_pos.ne'
      field_simp
    rw [hhalf] at hI_le
    have hhalf2 : I / 2 ≤ M₂ / (2 * I) * P.real E := by
      have hα2 : α / 2 = M₂ / (2 * I) := by dsimp [α]; ring
      rw [hα2] at hI_le
      linarith
    have hmul := mul_le_mul_of_nonneg_left hhalf2 (by positivity : 0 ≤ 2 * I)
    have hL : 2 * I * (I / 2) = I ^ 2 := by ring
    have hR : 2 * I * (M₂ / (2 * I) * P.real E) = P.real E * M₂ := by
      have hI_ne : I ≠ 0 := hpos.ne'
      field_simp
    linarith

/-- Upper-tail Chernoff bound from a cubic MGF upper bound at `l = (2v)^{-1/2} √t N^{-1/3}`
(`prop:tails-mgf`, `eq:upper-tail`). -/
theorem upper_tail_le_of_cubic_mgf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {v N t : ℝ} (hv : 0 < v)
    (hN : 1 ≤ N) (ht : 0 ≤ t)
    {Z : Ω → ℝ}
    (hint : Integrable (fun ω =>
      exp (((1 / sqrt (2 * v)) * sqrt t / N ^ ((1 : ℝ) / 3)) * Z ω)) P)
    (hup : (∫ ω, exp (((1 / sqrt (2 * v)) * sqrt t / N ^ ((1 : ℝ) / 3)) * Z ω) ∂P) ≤
      v * exp (v * N * ((1 / sqrt (2 * v)) * sqrt t / N ^ ((1 : ℝ) / 3)) ^ 3)) :
    P.real {ω | t * N ^ ((1 : ℝ) / 3) ≤ Z ω} ≤
      v * exp (-(1 / (2 * sqrt (2 * v))) * t ^ ((3 : ℝ) / 2)) := by
  let b₁ : ℝ := 1 / sqrt (2 * v)
  let s : ℝ := N ^ ((1 : ℝ) / 3)
  let r : ℝ := sqrt t
  let l : ℝ := b₁ * r / s
  have hN0 : 0 ≤ N := by linarith
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by linarith) _
  have hs3 : s ^ 3 = N := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    norm_num
  have hr2 : r ^ 2 = t := Real.sq_sqrt ht
  have hr3 : r ^ 3 = t ^ ((3 : ℝ) / 2) := by
    dsimp [r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
    norm_num
  have hl0 : 0 ≤ l := by
    dsimp [l, b₁, r]
    positivity
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := P) (X := Z) (t := l) (t * s) hl0 hint
  have hb₁_sq : b₁ ^ 2 = 1 / (2 * v) := by
    dsimp [b₁]
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hexp1 : -l * (t * s) = -b₁ * r ^ 3 := by
    dsimp [l]
    rw [← hr2]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    field_simp
  have hexp2 : v * N * l ^ 3 = v * b₁ ^ 3 * r ^ 3 := by
    dsimp [l]
    rw [← hs3]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    field_simp
  have hrate :
      -b₁ * r ^ 3 + v * b₁ ^ 3 * r ^ 3 = -(1 / (2 * sqrt (2 * v))) * t ^ ((3 : ℝ) / 2) := by
    rw [← hr3]
    have hb : -b₁ + v * b₁ ^ 3 = -(b₁ / 2) := by
      calc
        -b₁ + v * b₁ ^ 3 = -b₁ * (1 - v * b₁ ^ 2) := by ring
        _ = -b₁ * (1 - v * (1 / (2 * v))) := by rw [hb₁_sq]
        _ = -(b₁ / 2) := by
          have hv_ne : v ≠ 0 := hv.ne'
          field_simp
          ring
    calc
      -b₁ * r ^ 3 + v * b₁ ^ 3 * r ^ 3 = (-b₁ + v * b₁ ^ 3) * r ^ 3 := by ring
      _ = -(b₁ / 2) * r ^ 3 := by rw [hb]
      _ = -(1 / (2 * sqrt (2 * v))) * r ^ 3 := by
        dsimp [b₁]
        ring
  calc
    P.real {ω | t * s ≤ Z ω}
      ≤ exp (-l * (t * s)) * mgf Z P l := hmarkov
    _ ≤ exp (-l * (t * s)) * (v * exp (v * N * l ^ 3)) :=
        mul_le_mul_of_nonneg_left hup (Real.exp_pos _).le
    _ = v * exp (-b₁ * r ^ 3 + v * b₁ ^ 3 * r ^ 3) := by
        rw [hexp1, hexp2, mul_left_comm, ← Real.exp_add]
    _ = v * exp (-(1 / (2 * sqrt (2 * v))) * t ^ ((3 : ℝ) / 2)) := by
        rw [hrate]

/-- Lower bound on the upper-tail probability `P(Z ≥ t N^{1/3})` from two-sided cubic MGF bounds,
using a second-moment Cauchy–Schwarz / Paley–Zygmund estimate on `exp(λ Z)` with `2λ ≤ λ₀`
(`prop:tails-mgf`, `eq:upper-tail`). -/
theorem upper_tail_ge_of_cubic_mgf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {u v b₂ N t : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hb₂ : 1 + 2 / u ≤ b₂)
    (hN : 1 ≤ N) (ht : 1 ≤ t)
    {Z : Ω → ℝ}
    (hint₁ : Integrable (fun ω => exp ((b₂ * sqrt t / N ^ ((1 : ℝ) / 3)) * Z ω)) P)
    (hint₂ : Integrable (fun ω => exp ((2 * (b₂ * sqrt t / N ^ ((1 : ℝ) / 3))) * Z ω)) P)
    (hlow : u * exp (u * N * (b₂ * sqrt t / N ^ ((1 : ℝ) / 3)) ^ 3) ≤
      ∫ ω, exp ((b₂ * sqrt t / N ^ ((1 : ℝ) / 3)) * Z ω) ∂P)
    (hup₂ : (∫ ω, exp ((2 * (b₂ * sqrt t / N ^ ((1 : ℝ) / 3))) * Z ω) ∂P) ≤
      v * exp (v * N * (2 * (b₂ * sqrt t / N ^ ((1 : ℝ) / 3))) ^ 3)) :
    (u ^ 2 / (4 * v)) * exp (-(8 * v * b₂ ^ 3) * t ^ ((3 : ℝ) / 2)) ≤
      P.real {ω | t * N ^ ((1 : ℝ) / 3) ≤ Z ω} := by
  let s : ℝ := N ^ ((1 : ℝ) / 3)
  let r : ℝ := sqrt t
  let l : ℝ := b₂ * r / s
  let E : Set Ω := {ω | t * s ≤ Z ω}
  have hN0 : 0 ≤ N := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by linarith) _
  have hs3 : s ^ 3 = N := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    norm_num
  have hr1 : 1 ≤ r := by
    dsimp [r]
    simpa using Real.sqrt_le_sqrt ht
  have hr_pos : 0 < r := by linarith
  have hr2 : r ^ 2 = t := Real.sq_sqrt ht0
  have hr3_ge1 : 1 ≤ r ^ 3 := one_le_pow₀ hr1
  have hr3 : r ^ 3 = t ^ ((3 : ℝ) / 2) := by
    dsimp [r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0]
    norm_num
  have hb₂_one : 1 ≤ b₂ := by
    have : 0 < 2 / u := by positivity
    linarith
  have hb₂_pos : 0 < b₂ := by linarith
  have hl_pos : 0 < l := by
    dsimp [l]
    positivity
  have hE_eq : E = {ω | exp (l * (t * s)) ≤ exp (l * Z ω)} := by
    ext ω
    simp only [E, mem_ofPred_eq, Real.exp_le_exp]
    exact ⟨fun h => mul_le_mul_of_nonneg_left h hl_pos.le,
      fun h => le_of_mul_le_mul_left h hl_pos⟩
  have hE_null : NullMeasurableSet E P := by
    rw [hE_eq]
    exact aestronglyMeasurable_const.nullMeasurableSet_le hint₁.1
  have hexp_lt : l * (t * s) = b₂ * r ^ 3 := by
    dsimp [l]
    rw [← hr2]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    field_simp
  have hexp_N1 : N * l ^ 3 = b₂ ^ 3 * r ^ 3 := by
    dsimp [l]
    rw [← hs3]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    field_simp
  have hexp_N2 : N * (2 * l) ^ 3 = 8 * b₂ ^ 3 * r ^ 3 := by
    calc
      N * (2 * l) ^ 3 = 8 * (N * l ^ 3) := by ring
      _ = 8 * (b₂ ^ 3 * r ^ 3) := by rw [hexp_N1]
      _ = 8 * b₂ ^ 3 * r ^ 3 := by ring
  -- Step 1: Bound the contribution from `Eᶜ = {Z < t N^{1/3}}`.
  have hcompl_le : (∫ ω in Eᶜ, exp (l * Z ω) ∂P) ≤ exp (b₂ * r ^ 3) := by
    rw [← integral_indicator₀ hE_null.compl]
    have hpt : ∀ ω, Eᶜ.indicator (fun ω => exp (l * Z ω)) ω ≤ exp (b₂ * r ^ 3) := by
      intro ω
      by_cases hω : ω ∈ Eᶜ
      · simp only [indicator_of_mem hω]
        have hlt : Z ω < t * s := by
          simp only [E, mem_compl_iff, mem_ofPred_eq, not_le] at hω
          exact hω
        rw [← hexp_lt]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le hl_pos.le)
      · simp only [indicator_of_notMem hω]
        exact (Real.exp_pos _).le
    calc
      (∫ ω, Eᶜ.indicator (fun ω => exp (l * Z ω)) ω ∂P)
        ≤ ∫ _ω, exp (b₂ * r ^ 3) ∂P :=
          integral_mono (hint₁.integrableOn.integrable_indicator₀ hE_null.compl)
            (integrable_const _) hpt
      _ = exp (b₂ * r ^ 3) := by simp
  -- Step 2: Ensure `exp (b₂ * r ^ 3) ≤ (u / 2) * exp (u * b₂ ^ 3 * r ^ 3)`.
  have hub_gap : 2 / u ≤ u * b₂ ^ 3 - b₂ := by
    have hub1 : u + 2 ≤ u * b₂ := by
      have h := mul_le_mul_of_nonneg_left hb₂ hu.le
      have hu_ne : u ≠ 0 := hu.ne'
      have hlhs : u * (1 + 2 / u) = u + 2 := by field_simp
      linarith
    have hub2 : 1 ≤ u * b₂ ^ 2 - 1 := by nlinarith
    have h2u : 2 / u ≤ b₂ := by linarith
    nlinarith
  have hhalf_dom : exp (b₂ * r ^ 3) ≤ (u / 2) * exp (u * b₂ ^ 3 * r ^ 3) := by
    have hdiff_pos : 0 < u * b₂ ^ 3 - b₂ := lt_of_lt_of_le (by positivity) hub_gap
    have hr_scale : 2 / u ≤ (u * b₂ ^ 3 - b₂) * r ^ 3 := by
      calc
        2 / u ≤ (u * b₂ ^ 3 - b₂) * 1 := by linarith
        _ ≤ (u * b₂ ^ 3 - b₂) * r ^ 3 := mul_le_mul_of_nonneg_left hr3_ge1 hdiff_pos.le
    have hexp_diff : 2 / u ≤ exp ((u * b₂ ^ 3 - b₂) * r ^ 3) := by
      have h1 := Real.add_one_le_exp ((u * b₂ ^ 3 - b₂) * r ^ 3)
      linarith
    calc
      exp (b₂ * r ^ 3) = (u / 2) * (2 / u) * exp (b₂ * r ^ 3) := by
        have hu_ne : u ≠ 0 := hu.ne'
        field_simp
      _ ≤ (u / 2) * exp ((u * b₂ ^ 3 - b₂) * r ^ 3) * exp (b₂ * r ^ 3) := by
        gcongr
      _ = (u / 2) * exp (u * b₂ ^ 3 * r ^ 3) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  -- Step 3: Deduce the lower bound on `∫_E exp(λ Z) ∂P`.
  have hE_int_ge : (u / 2) * exp (u * b₂ ^ 3 * r ^ 3) ≤ ∫ ω in E, exp (l * Z ω) ∂P := by
    have hsum := integral_add_compl₀ hE_null hint₁
    have htot : u * exp (u * b₂ ^ 3 * r ^ 3) ≤ ∫ ω, exp (l * Z ω) ∂P := by
      have : u * N * l ^ 3 = u * b₂ ^ 3 * r ^ 3 := by
        calc
          u * N * l ^ 3 = u * (N * l ^ 3) := by ring
          _ = u * (b₂ ^ 3 * r ^ 3) := by rw [hexp_N1]
          _ = u * b₂ ^ 3 * r ^ 3 := by ring
      rwa [← this]
    linarith
  -- Step 4: Apply Cauchy–Schwarz on `E`.
  have hsq_eq : (fun ω => (exp (l * Z ω)) ^ 2) = fun ω => exp ((2 * l) * Z ω) := by
    funext ω
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hint_sq : Integrable (fun ω => (exp (l * Z ω)) ^ 2) P := by
    rw [hsq_eq]
    exact hint₂
  have hI_pos : 0 < ∫ ω in E, exp (l * Z ω) ∂P :=
    lt_of_lt_of_le (by positivity) hE_int_ge
  have hcs := sq_setIntegral_le_measureReal_mul_integral_sq hint₁ hint_sq hI_pos
  rw [hsq_eq] at hcs
  have hM₂_pos : 0 < v * exp (v * (8 * b₂ ^ 3 * r ^ 3)) := by positivity
  have hM₂_le : (∫ ω, exp ((2 * l) * Z ω) ∂P) ≤ v * exp (v * (8 * b₂ ^ 3 * r ^ 3)) := by
    have heq : v * N * (2 * l) ^ 3 = v * (8 * b₂ ^ 3 * r ^ 3) := by
      calc
        v * N * (2 * l) ^ 3 = v * (N * (2 * l) ^ 3) := by ring
        _ = v * (8 * b₂ ^ 3 * r ^ 3) := by rw [hexp_N2]
    exact hup₂.trans_eq (by rw [heq])
  have hsq_lower :
      ((u / 2) * exp (u * b₂ ^ 3 * r ^ 3)) ^ 2 ≤
        P.real E * (v * exp (v * (8 * b₂ ^ 3 * r ^ 3))) := by
    have h1 : ((u / 2) * exp (u * b₂ ^ 3 * r ^ 3)) ^ 2 ≤ (∫ ω in E, exp (l * Z ω) ∂P) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hE_int_ge 2
    have h2 : P.real E * (∫ ω, exp ((2 * l) * Z ω) ∂P) ≤
        P.real E * (v * exp (v * (8 * b₂ ^ 3 * r ^ 3))) :=
      mul_le_mul_of_nonneg_left hM₂_le measureReal_nonneg
    exact h1.trans (hcs.trans h2)
  have hdiv :
      ((u / 2) * exp (u * b₂ ^ 3 * r ^ 3)) ^ 2 / (v * exp (v * (8 * b₂ ^ 3 * r ^ 3))) ≤
        P.real E := by
    rw [div_le_iff₀ hM₂_pos]
    linarith
  refine le_trans ?_ hdiv
  have hexp_ge1 : 1 ≤ (exp (u * b₂ ^ 3 * r ^ 3)) ^ 2 := by
    have : 1 ≤ exp (u * b₂ ^ 3 * r ^ 3) := Real.one_le_exp (by positivity)
    nlinarith
  calc
    (u ^ 2 / (4 * v)) * exp (-(8 * v * b₂ ^ 3) * t ^ ((3 : ℝ) / 2))
      = (u / 2) ^ 2 * 1 / (v * exp (v * (8 * b₂ ^ 3 * r ^ 3))) := by
        rw [← hr3, show -(8 * v * b₂ ^ 3) * r ^ 3 = -(v * (8 * b₂ ^ 3 * r ^ 3)) by ring,
          Real.exp_neg, ← div_eq_mul_inv]
        have hv_ne : v ≠ 0 := hv.ne'
        have he_ne : exp (v * (8 * b₂ ^ 3 * r ^ 3)) ≠ 0 := (Real.exp_pos _).ne'
        field_simp
        ring
    _ ≤ (u / 2) ^ 2 * (exp (u * b₂ ^ 3 * r ^ 3)) ^ 2 /
          (v * exp (v * (8 * b₂ ^ 3 * r ^ 3))) := by
        gcongr
    _ = ((u / 2) * exp (u * b₂ ^ 3 * r ^ 3)) ^ 2 /
          (v * exp (v * (8 * b₂ ^ 3 * r ^ 3))) := by
        rw [mul_pow]

/-- Scalar cubic-MGF-to-upper-tail theorem (`prop:tails-mgf`, `eq:upper-tail`):
for fixed `u, v, l₀ > 0`, there exist `c, C > 0` depending only on `u, v, l₀` such that whenever
`N ≥ 1` and a real random variable `Z` has finite exponential moments on `[0, l₀]` satisfying
`u exp(u N l^3) ≤ 𝔼[exp(l Z)] ≤ v exp(v N l^3)`, every deviation `1 ≤ t ≤ c N^{2/3}` obeys
`c exp(-C t^{3/2}) ≤ ℙ(Z ≥ t N^{1/3}) ≤ C exp(-c t^{3/2})`. -/
theorem exists_upper_tail_of_cubic_mgf.{w} {u v l₀ : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hl₀ : 0 < l₀) :
    ∃ c > 0, ∃ C > 0,
      ∀ {Ω : Type w} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {N : ℝ} (Z : Ω → ℝ),
        1 ≤ N →
        (∀ l ∈ Icc (0 : ℝ) l₀,
          Integrable (fun ω => exp (l * Z ω)) P ∧
          u * exp (u * N * l ^ 3) ≤ (∫ ω, exp (l * Z ω) ∂P) ∧
          (∫ ω, exp (l * Z ω) ∂P) ≤ v * exp (v * N * l ^ 3)) →
        ∀ {t : ℝ}, 1 ≤ t → t ≤ c * N ^ ((2 : ℝ) / 3) →
          c * exp (-C * t ^ ((3 : ℝ) / 2)) ≤ P.real {ω | t * N ^ ((1 : ℝ) / 3) ≤ Z ω} ∧
          P.real {ω | t * N ^ ((1 : ℝ) / 3) ≤ Z ω} ≤ C * exp (-c * t ^ ((3 : ℝ) / 2)) := by
  let b₁ : ℝ := 1 / sqrt (2 * v)
  let b₂ : ℝ := max b₁ (1 + 2 / u)
  have hb₁_pos : 0 < b₁ := by dsimp [b₁]; positivity
  have hb₂_ge_u : 1 + 2 / u ≤ b₂ := le_max_right _ _
  have hb₂_ge_b₁ : b₁ ≤ b₂ := le_max_left _ _
  have hb₂_one : 1 ≤ b₂ := by
    have : 0 < 2 / u := by positivity
    linarith
  have hb₂_pos : 0 < b₂ := by linarith
  let c : ℝ := min ((l₀ / (2 * b₂)) ^ 2) (min (b₁ / 2) (u ^ 2 / (4 * v)))
  let C : ℝ := 8 * v * b₂ ^ 3
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨c, hc_pos, C, hC_pos, ?_⟩
  intro Ω _ P _ N Z hN hmgf t ht1 htc
  have hN0 : 0 ≤ N := by linarith
  have ht0 : 0 ≤ t := by linarith
  let s : ℝ := N ^ ((1 : ℝ) / 3)
  let r : ℝ := sqrt t
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by linarith) _
  have hs2 : s ^ 2 = N ^ ((2 : ℝ) / 3) := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    norm_num
  have hr2 : r ^ 2 = t := Real.sq_sqrt ht0
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg t
  -- Check the deviation window guarantees `2 * (b₂ * r / s) ≤ l₀`.
  have hc_win : c ≤ (l₀ / (2 * b₂)) ^ 2 := min_le_left _ _
  have hr_le : r ≤ l₀ * s / (2 * b₂) := by
    have hsq : r ^ 2 ≤ (l₀ * s / (2 * b₂)) ^ 2 := by
      calc
        r ^ 2 = t := hr2
        _ ≤ c * N ^ ((2 : ℝ) / 3) := htc
        _ = c * s ^ 2 := by rw [hs2]
        _ ≤ (l₀ / (2 * b₂)) ^ 2 * s ^ 2 :=
          mul_le_mul_of_nonneg_right hc_win (sq_nonneg s)
        _ = (l₀ * s / (2 * b₂)) ^ 2 := by ring
    exact (sq_le_sq₀ hr_nonneg (by positivity)).mp hsq
  have h2l₂_le : 2 * (b₂ * r / s) ≤ l₀ := by
    have hmul : 2 * b₂ * r ≤ l₀ * s := by
      have h := mul_le_mul_of_nonneg_left hr_le (by positivity : 0 ≤ 2 * b₂)
      have hb_ne : 2 * b₂ ≠ 0 := by positivity
      have hrhs : 2 * b₂ * (l₀ * s / (2 * b₂)) = l₀ * s := by field_simp
      linarith
    have hdiv := (div_le_iff₀ hs_pos).mpr hmul
    calc
      2 * (b₂ * r / s) = 2 * b₂ * r / s := by ring
      _ ≤ l₀ := hdiv
  have hl₂_nonneg : 0 ≤ b₂ * r / s := by positivity
  have hl₂_mem : b₂ * r / s ∈ Icc (0 : ℝ) l₀ := ⟨hl₂_nonneg, by linarith⟩
  have h2l₂_mem : 2 * (b₂ * r / s) ∈ Icc (0 : ℝ) l₀ := ⟨by positivity, h2l₂_le⟩
  have hl₁_le_l₂ : b₁ * r / s ≤ b₂ * r / s := by
    gcongr
  have hl₁_mem : b₁ * r / s ∈ Icc (0 : ℝ) l₀ := ⟨by positivity, hl₁_le_l₂.trans hl₂_mem.2⟩
  have ht32_nonneg : 0 ≤ t ^ ((3 : ℝ) / 2) := Real.rpow_nonneg ht0 _
  constructor
  · -- Lower tail bound via Cauchy–Schwarz / Paley–Zygmund
    have hlow_raw := upper_tail_ge_of_cubic_mgf P hu hv hb₂_ge_u hN ht1
      (hmgf _ hl₂_mem).1 (hmgf _ h2l₂_mem).1 (hmgf _ hl₂_mem).2.1 (hmgf _ h2l₂_mem).2.2
    have hc_u : c ≤ u ^ 2 / (4 * v) := (min_le_right _ _).trans (min_le_right _ _)
    have hexp_eq : exp (-C * t ^ ((3 : ℝ) / 2)) =
        exp (-(8 * v * b₂ ^ 3) * t ^ ((3 : ℝ) / 2)) := rfl
    calc
      c * exp (-C * t ^ ((3 : ℝ) / 2))
        ≤ (u ^ 2 / (4 * v)) * exp (-(8 * v * b₂ ^ 3) * t ^ ((3 : ℝ) / 2)) := by
          rw [hexp_eq]
          exact mul_le_mul_of_nonneg_right hc_u (Real.exp_pos _).le
      _ ≤ P.real {ω | t * N ^ ((1 : ℝ) / 3) ≤ Z ω} := hlow_raw
  · -- Upper tail bound via exponential Markov
    have hup_raw := upper_tail_le_of_cubic_mgf P hv hN ht0
      (hmgf _ hl₁_mem).1 (hmgf _ hl₁_mem).2.2
    have hc_b₁ : c ≤ b₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hb₁_half : b₁ / 2 = 1 / (2 * sqrt (2 * v)) := by
      dsimp [b₁]
      ring
    have hC_ge_v : v ≤ C := by
      dsimp [C]
      have : 1 ≤ b₂ ^ 3 := one_le_pow₀ hb₂_one
      nlinarith
    have hexp_le :
        exp (-(1 / (2 * sqrt (2 * v))) * t ^ ((3 : ℝ) / 2)) ≤
          exp (-c * t ^ ((3 : ℝ) / 2)) := by
      apply Real.exp_le_exp.mpr
      rw [← hb₁_half]
      nlinarith
    calc
      P.real {ω | t * N ^ ((1 : ℝ) / 3) ≤ Z ω}
        ≤ v * exp (-(1 / (2 * sqrt (2 * v))) * t ^ ((3 : ℝ) / 2)) := hup_raw
      _ ≤ C * exp (-c * t ^ ((3 : ℝ) / 2)) :=
          mul_le_mul hC_ge_v hexp_le (Real.exp_pos _).le hC_pos.le

end LatticeGrowth
