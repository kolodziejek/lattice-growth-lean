module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith

/-! # Extraction with decreasing random weights

The maximum of the prefix sums, including the empty prefix, is the positive part
of the first increment plus the corresponding maximum for the remaining walk.
Independence and centering then bound its second moment by the sum of the
increment variances. Applying this bound to both signs gives the constant two
in `eq:monotone-boundary-extraction` without any adaptedness of the weights.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth

private def prefixMaximum : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n+1, x => max (x 0 + prefixMaximum n (fun i => x i.succ)) 0

private theorem prefixMaximum_nonneg (n : ℕ) (x : Fin n → ℝ) : 0 ≤ prefixMaximum n x := by
  cases n with
  | zero => rfl
  | succ n => exact le_max_right _ _

private theorem measurable_prefixMaximum (n : ℕ) : Measurable (prefixMaximum n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ((measurable_pi_apply 0).add (ih.comp (Measurable.of_eval fun i => measurable_pi_apply i.succ))).max
      measurable_const

/-- Finite Abel bound, proved by peeling off the first weight. The remaining
weights cost at most this first weight times the maximum for the tail. -/
private theorem weighted_le_prefixMaximum (n : ℕ) (h x : Fin n → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ h i) (h₁ : ∀ i, h i ≤ c) (hm : Antitone h) :
    ∑ i, h i * x i ≤ c * prefixMaximum n x := by
  induction n generalizing c with
  | zero => simp [prefixMaximum]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have ht := ih (fun i => h i.succ) (fun i => x i.succ) (h 0) (h₀ 0)
      (fun i => h₀ i.succ) (fun i => hm (Fin.zero_le i.succ))
      (fun i j hij => hm (Fin.succ_le_succ_iff.mpr hij))
    calc
      _ ≤ h 0 * (x 0 + prefixMaximum n (fun i => x i.succ)) := by
        rw [mul_add]
        exact add_le_add_right ht _
      _ ≤ h 0 * prefixMaximum (n+1) x := mul_le_mul_of_nonneg_left (le_max_left ..) (h₀ 0)
      _ ≤ c * prefixMaximum (n+1) x := mul_le_mul_of_nonneg_right (h₁ 0) (prefixMaximum_nonneg ..)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem prefixMaximum_moment (n : ℕ) (X : Fin n → Ω → ℝ)
    (hi : iIndepFun X P) (hL : ∀ i, MemLp (X i) 2 P) (hzero : ∀ i, ∫ ω, X i ω ∂P = 0)
    (v : ℝ) (hsecond : ∀ i, ∫ ω, (X i ω)^2 ∂P ≤ v) :
    let M := fun ω => prefixMaximum n (fun i => X i ω)
    MemLp M 2 P ∧ ∫ ω, (M ω)^2 ∂P ≤ n*v := by
  induction n with
  | zero => exact ⟨MemLp.zero, by simp [prefixMaximum]⟩
  | succ n ih =>
    let Y := fun ω => prefixMaximum n (fun i => X i.succ ω)
    obtain ⟨hY,hsY⟩ := ih (fun i => X i.succ) (hi.precomp (Fin.succ_injective n))
      (fun i => hL i.succ) (fun i => hzero i.succ) (fun i => hsecond i.succ)
    change MemLp Y 2 P at hY
    change (∫ ω, (Y ω)^2 ∂P) ≤ n*v at hsY
    let T : Finset (Fin (n+1)) := Finset.univ.erase 0
    have hind := hi.indepFun_finset₀ {0} T (by simp [T]) (fun i => (hL i).aemeasurable)
    have hXY : IndepFun (X 0) Y P :=
      hind.comp (measurable_pi_apply (⟨0, by simp⟩ : ↥({0} : Finset (Fin (n+1)))))
        ((measurable_prefixMaximum n).comp (Measurable.of_eval fun i : Fin n =>
          measurable_pi_apply (⟨i.succ, by simp [T]⟩ : T)))
    have hsum := (hL 0).add hY
    have hpos := hsum.pos_part
    refine ⟨hpos, ?_⟩
    have h := hXY.variance_add (hL 0) hY
    rw [variance_eq_sub hsum, variance_eq_sub (hL 0), variance_eq_sub hY,
      integral_add' ((hL 0).integrable (by norm_num)) (hY.integrable (by norm_num)), hzero, zero_add] at h
    change (∫ ω, ((X 0 + Y) ω)^2 ∂P) - (∫ ω, Y ω ∂P)^2 =
      (∫ ω, (X 0 ω)^2 ∂P) - 0^2 + ((∫ ω, (Y ω)^2 ∂P) - (∫ ω, Y ω ∂P)^2) at h
    apply (integral_mono hpos.integrable_sq hsum.integrable_sq
      (fun ω => show (max ((X 0+Y) ω) 0)^2 ≤ ((X 0+Y) ω)^2 by
        rcases le_total ((X 0+Y) ω) 0 with hz | hz
        · rw [max_eq_right hz, zero_pow (by decide : 2 ≠ 0)]
          exact sq_nonneg _
        · rw [max_eq_left hz])).trans
    rw [Nat.cast_succ, add_mul, one_mul]
    linarith [hsecond 0]

private theorem prefixMaximum_mean (n : ℕ) (X : Fin n → Ω → ℝ)
    (hi : iIndepFun X P) (hL : ∀ i, MemLp (X i) 2 P) (hzero : ∀ i, ∫ ω, X i ω ∂P = 0)
    (v : ℝ) (hsecond : ∀ i, ∫ ω, (X i ω)^2 ∂P ≤ v) :
    let M := fun ω => prefixMaximum n (fun i => X i ω)
    Integrable M P ∧ ∫ ω, M ω ∂P ≤ Real.sqrt (n*v) := by
  let M := fun ω => prefixMaximum n (fun i => X i ω)
  obtain ⟨hM,hs⟩ := prefixMaximum_moment n X hi hL hzero v hsecond
  refine ⟨hM.integrable (by norm_num), Real.le_sqrt_of_sq_le ?_⟩
  have h := variance_nonneg M P
  rw [variance_eq_sub hM] at h
  change 0 ≤ (∫ ω, (M ω)^2 ∂P) - (∫ ω, M ω ∂P)^2 at h
  exact (sub_nonneg.mp h).trans hs

omit [IsProbabilityMeasure P] in
/-- Integrability for the finite weighted boundary sum in
`lem:seppalainen-boundary-extraction`, including weights dependent on all the increments. -/
theorem integrable_weighted_sum {ι : Type*} (s : Finset ι) (h X : ι → Ω → ℝ)
    (hX : ∀ i ∈ s, Integrable (X i) P) (hmeas : ∀ i ∈ s, AEMeasurable (h i) P)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂P, h i ω ∈ Icc (0:ℝ) 1) :
    Integrable (fun ω => ∑ i ∈ s, h i ω * X i ω) P := by
  refine integrable_finsetSum _ fun i hi => (hX i hi).bdd_mul
    (hmeas i hi).aestronglyMeasurable (c := 1) ?_
  filter_upwards [hb i hi] with ω hw
  simpa only [Real.norm_eq_abs, abs_of_nonneg hw.1] using hw.2

/-- The expected absolute weighted sum of centered independent increments is bounded
by twice the square root of the total second-moment bound. The weights may depend
on the entire sample and their bounds and ordering are needed only almost surely. -/
theorem integral_abs_weighted_sum_le {n : ℕ} (X h : Fin n → Ω → ℝ) (v : ℝ)
    (hi : iIndepFun X P) (hL : ∀ i, MemLp (X i) 2 P) (hzero : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hsecond : ∀ i, ∫ ω, (X i ω)^2 ∂P ≤ v)
    (hmeas : ∀ i, AEMeasurable (h i) P)
    (hh : ∀ᵐ ω ∂P, (∀ i, h i ω ∈ Icc (0:ℝ) 1) ∧ Antitone (fun i => h i ω)) :
    (∫ ω, |∑ i, h i ω * X i ω| ∂P) ≤ 2 * Real.sqrt (n*v) := by
  let M := fun ω => prefixMaximum n (fun i => X i ω)
  let N := fun ω => prefixMaximum n (fun i => -X i ω)
  obtain ⟨hM,hm⟩ := prefixMaximum_mean n X hi hL hzero v hsecond
  obtain ⟨hN,hn⟩ := prefixMaximum_mean n (fun i ω => -X i ω)
    (hi.comp (fun _ x => -x) (fun _ => measurable_neg)) (fun i => (hL i).neg)
    (fun i => by simp [integral_neg, hzero i]) v (fun i => by simpa using hsecond i)
  have he : (fun ω => |∑ i, h i ω * X i ω|) ≤ᵐ[P] (fun ω => M ω + N ω) := by
    filter_upwards [hh] with ω ⟨hb,ha⟩
    have le (x : Fin n → ℝ) : ∑ i, h i ω * x i ≤ prefixMaximum n x := by
      simpa only [one_mul] using weighted_le_prefixMaximum n (fun i => h i ω) x 1
        zero_le_one (fun i => (hb i).1) (fun i => (hb i).2) ha
    have hpos := le (fun i => X i ω)
    have hneg := le (fun i => -X i ω)
    simp only [mul_neg, Finset.sum_neg_distrib] at hneg
    exact abs_le.mpr ⟨by linarith only [hneg, prefixMaximum_nonneg n (fun i => X i ω)],
      by linarith only [hpos, prefixMaximum_nonneg n (fun i => -X i ω)]⟩
  have hw : Integrable (fun ω => ∑ i, h i ω * X i ω) P := by
    exact integrable_weighted_sum Finset.univ h X (fun i _ => (hL i).integrable (by norm_num))
      (fun i _ => hmeas i) (fun i _ => hh.mono fun ω hω => hω.1 i)
  calc
    _ ≤ ∫ ω, M ω + N ω ∂P := integral_mono_ae hw.abs (hM.add hN) he
    _ ≤ _ := by rw [integral_add hM hN]; linarith only [hm, hn]

/-- The iid form of `eq:monotone-boundary-extraction` in
`lem:seppalainen-boundary-extraction`. Center at the mean of the common law;
its variance gives the constant uniformly in the number of steps. -/
theorem integral_abs_weighted_centered_sum_fin_le {n : ℕ} {η : Measure ℝ}
    (X h : Fin n → Ω → ℝ) (hi : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) η P)
    (hη : MemLp id 2 η)
    (hmeas : ∀ i, AEMeasurable (h i) P)
    (hh : ∀ᵐ ω ∂P, (∀ i, h i ω ∈ Icc (0:ℝ) 1) ∧ Antitone (fun i => h i ω)) :
    (∫ ω, |∑ i, h i ω * (X i ω - ∫ x, x ∂η)| ∂P) ≤ 2 * Real.sqrt (n*Var[id; η]) := by
  let m := ∫ x, x ∂η
  let Y := fun i ω => X i ω - m
  have hX (i) := (hlaw i).memLp hη
  refine integral_abs_weighted_sum_le Y h _ (hi.comp (fun _ x => x-m) (fun _ => measurable_id.sub_const _))
    (fun i => (hX i).sub (memLp_const m)) ?_ ?_ hmeas hh
  · intro i
    dsimp only [Y]
    rw [integral_sub ((hX i).integrable (by norm_num)) (integrable_const _),
      (hlaw i).integral_eq, integral_const, probReal_univ, one_smul, sub_self]
  · intro i
    apply le_of_eq
    rw [← (hlaw i).variance_eq, variance_eq_integral (hlaw i).aemeasurable, (hlaw i).integral_eq]

/-- Range-sum form of `eq:monotone-boundary-extraction` for the first `n` terms
of an iid sequence. Weight measurability and ordering are local to that range. -/
theorem integral_abs_weighted_centered_sum_le {η : Measure ℝ}
    (X h : ℕ → Ω → ℝ) (hi : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) η P)
    (hη : MemLp id 2 η) (n : ℕ) (hmeas : ∀ i < n, AEMeasurable (h i) P)
    (hh : ∀ᵐ ω ∂P, (∀ i < n, h i ω ∈ Icc (0:ℝ) 1) ∧ AntitoneOn (fun i => h i ω) (Iio n)) :
    (∫ ω, |∑ i ∈ Finset.range n, h i ω * (X i ω - ∫ x, x ∂η)| ∂P) ≤
      2 * Real.sqrt (n*Var[id; η]) := by
  have hb : ∀ᵐ ω ∂P, (∀ i : Fin n, h i ω ∈ Icc (0:ℝ) 1) ∧ Antitone (fun i : Fin n => h i ω) := by
    filter_upwards [hh] with ω ⟨h₁,h₂⟩
    exact ⟨fun i => h₁ i i.isLt, fun i j hij => h₂ i.isLt j.isLt hij⟩
  have H := integral_abs_weighted_centered_sum_fin_le (fun i : Fin n => X i) (fun i => h i)
    (hi.precomp Fin.val_injective) (fun i => hlaw i) hη (fun i => hmeas i i.isLt) hb
  have he (ω : Ω) : ∑ i : Fin n, h i ω * (X i ω - ∫ x, x ∂η) =
      ∑ i ∈ Finset.range n, h i ω * (X i ω - ∫ x, x ∂η) :=
    Fin.sum_univ_eq_sum_range (fun i => h i ω * (X i ω - ∫ x, x ∂η)) n
  simpa only [he] using H

end LatticeGrowth
