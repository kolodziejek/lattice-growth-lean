module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

/-! ### Fourth-moment dyadic bound for randomly weighted partial sums (`bf:lem:walk`) -/

private theorem partialSum_le_prefixMaximum (n : ℕ) (x : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    (∑ i : Fin k, x ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ≤ prefixMaximum n x := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simp [prefixMaximum]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact prefixMaximum_nonneg (n + 1) x
    | succ k =>
      rw [Fin.sum_univ_succ]
      have htail := ih (fun i : Fin n => x i.succ) k (Nat.le_of_succ_le_succ hk)
      exact (add_le_add_right htail (x 0)).trans (le_max_left _ _)

private theorem prefixMaximum_fourth_moment (n : ℕ) (X : Fin n → Ω → ℝ)
    (hi : iIndepFun X P) (hL4 : ∀ i, MemLp (X i) 4 P) (hzero : ∀ i, ∫ ω, X i ω ∂P = 0)
    (M : ℝ) (hM : 0 ≤ M) (hfourth : ∀ i, ∫ ω, (X i ω) ^ 4 ∂P ≤ M) :
    let T := fun ω => prefixMaximum n (fun i => X i ω)
    MemLp T 4 P ∧ (∫ ω, (T ω) ^ 2 ∂P) ≤ (n : ℝ) * Real.sqrt M ∧
      (∫ ω, (T ω) ^ 4 ∂P) ≤ 4 * M * (n : ℝ) ^ 2 := by
  have hL2 (i : Fin n) : MemLp (X i) 2 P := (hL4 i).mono_exponent (by norm_num)
  have hsecond (i : Fin n) : ∫ ω, (X i ω) ^ 2 ∂P ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    have hint4 : Integrable (fun ω => (X i ω) ^ 4) P := by
      have h1 := (hL4 i).integrable_norm_rpow (by norm_num) (by norm_num)
      refine h1.mono' ((hL4 i).aestronglyMeasurable.pow 4) (ae_of_all _ fun ω => ?_)
      have h4 : (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) := by norm_num
      rw [h4, Real.rpow_natCast, norm_pow]
    have hsq2 : MemLp (fun ω => (X i ω) ^ 2) 2 P := by
      refine (memLp_two_iff_integrable_sq ((hL2 i).aestronglyMeasurable.pow 2)).mpr ?_
      have heq : (fun x => ((fun ω => X i ω ^ 2) x) ^ 2) = fun ω => (X i ω) ^ 4 := by
        funext ω; ring
      change Integrable (fun x => ((fun ω => X i ω ^ 2) x) ^ 2) P
      rw [heq]; exact hint4
    have hvar := variance_nonneg (fun ω => (X i ω) ^ 2) P
    rw [variance_eq_sub hsq2] at hvar
    change 0 ≤ (∫ ω, ((X i ω) ^ 2) ^ 2 ∂P) - (∫ ω, (X i ω) ^ 2 ∂P) ^ 2 at hvar
    have h4eq : (∫ ω, ((X i ω) ^ 2) ^ 2 ∂P) = ∫ ω, (X i ω) ^ 4 ∂P := by
      congr 1; funext ω; ring
    rw [h4eq] at hvar
    linarith [hfourth i]
  induction n with
  | zero =>
    refine ⟨MemLp.zero, by simp [prefixMaximum], by simp [prefixMaximum]⟩
  | succ n ih =>
    let T' := fun ω => prefixMaximum n (fun i => X i.succ ω)
    let T := fun ω => prefixMaximum (n + 1) (fun i => X i ω)
    have hhi' : iIndepFun (fun i : Fin n => X i.succ) P := hi.precomp (Fin.succ_injective n)
    obtain ⟨hT'4, hT'2_bd, hT'4_bd⟩ := ih (fun i => X i.succ) hhi'
      (fun i => hL4 i.succ) (fun i => hzero i.succ) (fun i => hfourth i.succ)
      (fun i => hL2 i.succ) (fun i => hsecond i.succ)
    change MemLp T' 4 P at hT'4
    change (∫ ω, (T' ω) ^ 2 ∂P) ≤ (n : ℝ) * Real.sqrt M at hT'2_bd
    change (∫ ω, (T' ω) ^ 4 ∂P) ≤ 4 * M * (n : ℝ) ^ 2 at hT'4_bd
    obtain ⟨_, hT2_bd⟩ := prefixMaximum_moment (n + 1) X hi hL2 hzero (Real.sqrt M) hsecond
    change (∫ ω, (T ω) ^ 2 ∂P) ≤ ((n + 1 : ℕ) : ℝ) * Real.sqrt M at hT2_bd
    have hsum4 : MemLp (fun ω => X 0 ω + T' ω) 4 P := (hL4 0).add hT'4
    have hT4 : MemLp T 4 P := hsum4.pos_part
    refine ⟨hT4, hT2_bd, ?_⟩
    let Sset : Finset (Fin (n + 1)) := Finset.univ.erase 0
    have hind := hi.indepFun_finset₀ {0} Sset (by simp [Sset]) (fun i => (hL4 i).aemeasurable)
    have hXT' : IndepFun (X 0) T' P :=
      hind.comp (measurable_pi_apply (⟨0, by simp⟩ : ↥({0} : Finset (Fin (n + 1)))))
        ((measurable_prefixMaximum n).comp (Measurable.of_eval fun i : Fin n =>
          measurable_pi_apply (⟨i.succ, by simp [Sset]⟩ : Sset)))
    have hint_pow4 : ∀ {f : Ω → ℝ}, MemLp f 4 P → Integrable (fun ω => (f ω) ^ 4) P := by
      intro f hf
      have h1 := hf.integrable_norm_rpow (by norm_num) (by norm_num)
      refine h1.mono' (hf.aestronglyMeasurable.pow 4) (ae_of_all _ fun ω => ?_)
      have h4 : (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) := by norm_num
      rw [h4, Real.rpow_natCast, norm_pow]
    have hint_pow3 : ∀ {f : Ω → ℝ}, MemLp f 4 P → Integrable (fun ω => (f ω) ^ 3) P := by
      intro f hf
      have hf3 : MemLp f 3 P := hf.mono_exponent (by norm_num)
      have h1 := hf3.integrable_norm_rpow (by norm_num) (by norm_num)
      refine h1.mono' (hf.aestronglyMeasurable.pow 3) (ae_of_all _ fun ω => ?_)
      have h3 : (3 : ENNReal).toReal = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_natCast, norm_pow]
    have hX0_4 : Integrable (fun ω => (X 0 ω) ^ 4) P := hint_pow4 (hL4 0)
    have hT'_4 : Integrable (fun ω => (T' ω) ^ 4) P := hint_pow4 hT'4
    have hT_4 : Integrable (fun ω => (T ω) ^ 4) P := hint_pow4 hT4
    have hX0_2 : Integrable (fun ω => (X 0 ω) ^ 2) P := (hL2 0).integrable_sq
    have hT'_2 : Integrable (fun ω => (T' ω) ^ 2) P := (hT'4.mono_exponent (by norm_num)).integrable_sq
    have hX0_1 : Integrable (X 0) P := (hL4 0).integrable (by norm_num)
    have hT'_3 : Integrable (fun ω => (T' ω) ^ 3) P := hint_pow3 hT'4
    have hind_22 : IndepFun (fun ω => (X 0 ω) ^ 2) (fun ω => (T' ω) ^ 2) P :=
      hXT'.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have hind_13 : IndepFun (X 0) (fun ω => (T' ω) ^ 3) P :=
      hXT'.comp measurable_id (measurable_id.pow_const 3)
    have h22_int : Integrable (fun ω => (X 0 ω) ^ 2 * (T' ω) ^ 2) P := by
      refine (hX0_4.add hT'_4).mono' (hX0_2.aestronglyMeasurable.mul hT'_2.aestronglyMeasurable)
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg ((X 0 ω) ^ 2 - (T' ω) ^ 2)]
    have h13_int : Integrable (fun ω => X 0 ω * (T' ω) ^ 3) P := by
      refine (hX0_4.add hT'_4).mono' (hX0_1.aestronglyMeasurable.mul hT'_3.aestronglyMeasurable)
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      dsimp only [Pi.add_apply]
      have ha : (|X 0 ω|) ^ 4 = (X 0 ω) ^ 4 := by
        have := sq_abs (X 0 ω)
        nlinarith [sq_nonneg (X 0 ω)]
      have hb : (|T' ω|) ^ 4 = (T' ω) ^ 4 := by
        have := sq_abs (T' ω)
        nlinarith [sq_nonneg (T' ω)]
      rcases le_total |X 0 ω| |T' ω| with hle | hge
      · have h1 : |X 0 ω| * |T' ω| ^ 3 ≤ |T' ω| ^ 4 := by
          calc
            |X 0 ω| * |T' ω| ^ 3 ≤ |T' ω| * |T' ω| ^ 3 :=
              mul_le_mul_of_nonneg_right hle (by positivity)
            _ = |T' ω| ^ 4 := by ring
        have : 0 ≤ (X 0 ω) ^ 4 := by positivity
        linarith [h1, hb]
      · have h1 : |X 0 ω| * |T' ω| ^ 3 ≤ |X 0 ω| ^ 4 := by
          calc
            |X 0 ω| * |T' ω| ^ 3 ≤ |X 0 ω| * |X 0 ω| ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hge 3) (abs_nonneg _)
            _ = |X 0 ω| ^ 4 := by ring
        have : 0 ≤ (T' ω) ^ 4 := by positivity
        linarith [h1, ha]
    have h22_eq : (∫ ω, (X 0 ω) ^ 2 * (T' ω) ^ 2 ∂P) =
        (∫ ω, (X 0 ω) ^ 2 ∂P) * (∫ ω, (T' ω) ^ 2 ∂P) :=
      hind_22.integral_fun_mul_eq_mul_integral hX0_2.aestronglyMeasurable hT'_2.aestronglyMeasurable
    have h13_eq : (∫ ω, X 0 ω * (T' ω) ^ 3 ∂P) = 0 := by
      rw [hind_13.integral_fun_mul_eq_mul_integral hX0_1.aestronglyMeasurable hT'_3.aestronglyMeasurable,
        hzero 0, zero_mul]
    have hpt (ω : Ω) :
        (T ω) ^ 4 ≤ 3 * (X 0 ω) ^ 4 + 8 * ((X 0 ω) ^ 2 * (T' ω) ^ 2) +
          4 * (X 0 ω * (T' ω) ^ 3) + (T' ω) ^ 4 := by
      have hmax : (T ω) ^ 4 ≤ (X 0 ω + T' ω) ^ 4 := by
        change (max (X 0 ω + T' ω) 0) ^ 4 ≤ (X 0 ω + T' ω) ^ 4
        rcases le_total (X 0 ω + T' ω) 0 with hz | hz
        · rw [max_eq_right hz, zero_pow (by decide : 4 ≠ 0)]
          positivity
        · rw [max_eq_left hz]
      have halg : (X 0 ω + T' ω) ^ 4 ≤ 3 * (X 0 ω) ^ 4 + 8 * ((X 0 ω) ^ 2 * (T' ω) ^ 2) +
          4 * (X 0 ω * (T' ω) ^ 3) + (T' ω) ^ 4 := by
        nlinarith [sq_nonneg (X 0 ω * (X 0 ω - T' ω))]
      exact hmax.trans halg
    have hrhs_int1 : Integrable (fun ω => 3 * (X 0 ω) ^ 4 + 8 * ((X 0 ω) ^ 2 * (T' ω) ^ 2)) P :=
      (hX0_4.const_mul 3).add (h22_int.const_mul 8)
    have hrhs_int2 : Integrable (fun ω => (3 * (X 0 ω) ^ 4 + 8 * ((X 0 ω) ^ 2 * (T' ω) ^ 2)) +
        4 * (X 0 ω * (T' ω) ^ 3)) P :=
      hrhs_int1.add (h13_int.const_mul 4)
    have hrhs_int : Integrable (fun ω => ((3 * (X 0 ω) ^ 4 + 8 * ((X 0 ω) ^ 2 * (T' ω) ^ 2)) +
        4 * (X 0 ω * (T' ω) ^ 3)) + (T' ω) ^ 4) P :=
      hrhs_int2.add hT'_4
    have hle := integral_mono hT_4 hrhs_int hpt
    rw [integral_add hrhs_int2 hT'_4, integral_add hrhs_int1 (h13_int.const_mul 4),
      integral_add (hX0_4.const_mul 3) (h22_int.const_mul 8),
      integral_const_mul, integral_const_mul, integral_const_mul, h22_eq, h13_eq] at hle
    have h22_bd : (∫ ω, (X 0 ω) ^ 2 ∂P) * (∫ ω, (T' ω) ^ 2 ∂P) ≤ (n : ℝ) * M := by
      have h1 : 0 ≤ ∫ ω, (X 0 ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
      have h2 : 0 ≤ ∫ ω, (T' ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
      calc
        (∫ ω, (X 0 ω) ^ 2 ∂P) * (∫ ω, (T' ω) ^ 2 ∂P)
            ≤ Real.sqrt M * ((n : ℝ) * Real.sqrt M) :=
              mul_le_mul (hsecond 0) hT'2_bd h2 (Real.sqrt_nonneg M)
        _ = (n : ℝ) * (Real.sqrt M * Real.sqrt M) := by ring
        _ = (n : ℝ) * M := by rw [Real.mul_self_sqrt hM]
    push_cast
    nlinarith [hfourth 0, h22_bd, hT'4_bd, hM]

private theorem abs_partialSum_sq_le_two_sided (n : ℕ) (x : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    (∑ i : Fin k, x ⟨i.1, lt_of_lt_of_le i.2 hk⟩) ^ 2 ≤
      (prefixMaximum n x) ^ 2 + (prefixMaximum n (fun i => -x i)) ^ 2 := by
  let s := ∑ i : Fin k, x ⟨i.1, lt_of_lt_of_le i.2 hk⟩
  have hp : s ≤ prefixMaximum n x := partialSum_le_prefixMaximum n x k hk
  have hn : -s ≤ prefixMaximum n (fun i => -x i) := by
    have := partialSum_le_prefixMaximum n (fun i => -x i) k hk
    simpa [s, Finset.sum_neg_distrib] using this
  have habs : |s| ≤ max (prefixMaximum n x) (prefixMaximum n (fun i => -x i)) :=
    abs_le.mpr ⟨by linarith [le_max_right (prefixMaximum n x) (prefixMaximum n (fun i => -x i))],
      hp.trans (le_max_left _ _)⟩
  have hsq : s ^ 2 ≤ (max (prefixMaximum n x) (prefixMaximum n (fun i => -x i))) ^ 2 := by
    rw [← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg s) habs 2
  rcases le_total (prefixMaximum n x) (prefixMaximum n (fun i => -x i)) with h | h
  · rw [max_eq_right h] at hsq
    linarith [sq_nonneg (prefixMaximum n x)]
  · rw [max_eq_left h] at hsq
    linarith [sq_nonneg (prefixMaximum n (fun i => -x i))]

private theorem two_sided_max_moments (n : ℕ) (ξ : ℕ → Ω → ℝ)
    (hi : iIndepFun ξ P) (hL4 : ∀ i, MemLp (ξ i) 4 P) (hzero : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    (M : ℝ) (hM : 0 ≤ M) (hfourth : ∀ i, ∫ ω, (ξ i ω) ^ 4 ∂P ≤ M) :
    let B := fun ω =>
      (prefixMaximum n (fun i : Fin n => ξ i.1 ω)) ^ 2 +
        (prefixMaximum n (fun i : Fin n => -ξ i.1 ω)) ^ 2
    MemLp B 2 P ∧ (∀ ω, 0 ≤ B ω) ∧
      (∫ ω, B ω ∂P) ≤ 2 * (n : ℝ) * Real.sqrt M ∧
      (∫ ω, (B ω) ^ 2 ∂P) ≤ 16 * M * (n : ℝ) ^ 2 := by
  let X : Fin n → Ω → ℝ := fun i => ξ i.1
  let Y : Fin n → Ω → ℝ := fun i ω => -ξ i.1 ω
  have hX_ind : iIndepFun X P := hi.precomp Fin.val_injective
  have hY_ind : iIndepFun Y P := hX_ind.comp (fun _ x => -x) (fun _ => measurable_neg)
  obtain ⟨hTp4, hTp2_bd, hTp4_bd⟩ := prefixMaximum_fourth_moment n X hX_ind
    (fun i => hL4 i.1) (fun i => hzero i.1) M hM (fun i => hfourth i.1)
  obtain ⟨hTm4, hTm2_bd, hTm4_bd⟩ := prefixMaximum_fourth_moment n Y hY_ind
    (fun i => (hL4 i.1).neg) (fun i => by simp [Y, integral_neg, hzero i.1]) M hM
    (fun i => by
      have heq : (fun ω => (Y i ω) ^ 4) = fun ω => (ξ i.1 ω) ^ 4 := by
        funext ω; dsimp [Y]; ring
      rw [heq]; exact hfourth i.1)
  let Tp := fun ω => prefixMaximum n (fun i : Fin n => ξ i.1 ω)
  let Tm := fun ω => prefixMaximum n (fun i : Fin n => -ξ i.1 ω)
  let B := fun ω => (Tp ω) ^ 2 + (Tm ω) ^ 2
  have hint4 : ∀ {f : Ω → ℝ}, MemLp f 4 P → Integrable (fun ω => (f ω) ^ 4) P := by
    intro f hf
    have h1 := hf.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h1.mono' (hf.aestronglyMeasurable.pow 4) (ae_of_all _ fun ω => ?_)
    have h4 : (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_natCast, norm_pow]
  have hTp4_int : Integrable (fun ω => (Tp ω) ^ 4) P := hint4 hTp4
  have hTm4_int : Integrable (fun ω => (Tm ω) ^ 4) P := hint4 hTm4
  have hTp2_int : Integrable (fun ω => (Tp ω) ^ 2) P := (hTp4.mono_exponent (by norm_num)).integrable_sq
  have hTm2_int : Integrable (fun ω => (Tm ω) ^ 2) P := (hTm4.mono_exponent (by norm_num)).integrable_sq
  have hB2_int : Integrable (fun ω => (B ω) ^ 2) P := by
    refine ((hTp4_int.add hTm4_int).const_mul 2).mono'
      (((hTp4.aestronglyMeasurable.pow 2).add (hTm4.aestronglyMeasurable.pow 2)).pow 2)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp [B]
    nlinarith [sq_nonneg ((Tp ω) ^ 2 - (Tm ω) ^ 2)]
  have hB_mem : MemLp B 2 P :=
    (memLp_two_iff_integrable_sq
      ((hTp4.aestronglyMeasurable.pow 2).add (hTm4.aestronglyMeasurable.pow 2))).mpr hB2_int
  refine ⟨hB_mem, fun ω => add_nonneg (sq_nonneg _) (sq_nonneg _), ?_, ?_⟩
  · rw [integral_add hTp2_int hTm2_int]
    linarith [hTp2_bd, hTm2_bd]
  · calc
      (∫ ω, (B ω) ^ 2 ∂P) ≤ ∫ ω, 2 * ((Tp ω) ^ 4 + (Tm ω) ^ 4) ∂P :=
        integral_mono hB2_int ((hTp4_int.add hTm4_int).const_mul 2) fun ω => by
          dsimp [B]; nlinarith [sq_nonneg ((Tp ω) ^ 2 - (Tm ω) ^ 2)]
      _ = 2 * ((∫ ω, (Tp ω) ^ 4 ∂P) + (∫ ω, (Tm ω) ^ 4 ∂P)) := by
        rw [integral_const_mul, integral_add hTp4_int hTm4_int]
      _ ≤ 16 * M * (n : ℝ) ^ 2 := by linarith [hTp4_bd, hTm4_bd]

omit [IsProbabilityMeasure P] in
private theorem integral_mul_le_sqrt_mul_sqrt {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, f ω * g ω ∂P) ≤
      Real.sqrt ((∫ ω, (f ω) ^ 2 ∂P) * (∫ ω, (g ω) ^ 2 ∂P)) := by
  have hint : Integrable (fun ω => f ω * g ω) P := hf.integrable_mul hg
  have hf2 : 0 ≤ ∫ ω, (f ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have hg2 : 0 ≤ ∫ ω, (g ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  rcases hf2.eq_or_lt with hfz | hfpos
  · have hfae : (fun ω => (f ω) ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (f ω)) hf.integrable_sq).mp hfz.symm
    have hprod0 : (fun ω => f ω * g ω) =ᵐ[P] 0 := by
      filter_upwards [hfae] with ω hω
      have : f ω = 0 := sq_eq_zero_iff.mp hω
      simp [this]
    rw [integral_congr_ae hprod0]
    simp only [Pi.zero_apply, integral_zero]
    exact Real.sqrt_nonneg _
  · rcases hg2.eq_or_lt with hgz | hgpos
    · have hgae : (fun ω => (g ω) ^ 2) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (g ω)) hg.integrable_sq).mp hgz.symm
      have hprod0 : (fun ω => f ω * g ω) =ᵐ[P] 0 := by
        filter_upwards [hgae] with ω hω
        have : g ω = 0 := sq_eq_zero_iff.mp hω
        simp [this]
      rw [integral_congr_ae hprod0]
      simp only [Pi.zero_apply, integral_zero]
      exact Real.sqrt_nonneg _
    · let a := Real.sqrt (∫ ω, (f ω) ^ 2 ∂P)
      let b := Real.sqrt (∫ ω, (g ω) ^ 2 ∂P)
      have ha : 0 < a := Real.sqrt_pos.mpr hfpos
      have hb : 0 < b := Real.sqrt_pos.mpr hgpos
      have hpt (ω : Ω) :
          f ω * g ω / (a * b) ≤
            (1 / 2 : ℝ) * ((f ω) ^ 2 / (∫ z, (f z) ^ 2 ∂P) + (g ω) ^ 2 / (∫ z, (g z) ^ 2 ∂P)) := by
        have hsq : 0 ≤ (f ω / a - g ω / b) ^ 2 := sq_nonneg _
        have ha2 : a ^ 2 = ∫ z, (f z) ^ 2 ∂P := Real.sq_sqrt hfpos.le
        have hb2 : b ^ 2 = ∫ z, (g z) ^ 2 ∂P := Real.sq_sqrt hgpos.le
        rw [← ha2, ← hb2]
        have : (f ω / a - g ω / b) ^ 2 =
            (f ω) ^ 2 / a ^ 2 + (g ω) ^ 2 / b ^ 2 - 2 * (f ω * g ω / (a * b)) := by
          field_simp [ha.ne', hb.ne']; ring
        linarith
      have hle := integral_mono (hint.div_const (a * b))
        (((hf.integrable_sq.div_const _).add (hg.integrable_sq.div_const _)).const_mul (1 / 2 : ℝ))
        hpt
      rw [integral_div, integral_const_mul] at hle
      have hadd_eq :
          (∫ ω, ((f ω) ^ 2 / (∫ z, (f z) ^ 2 ∂P) + (g ω) ^ 2 / (∫ z, (g z) ^ 2 ∂P)) ∂P) = 2 := by
        rw [integral_add (hf.integrable_sq.div_const _) (hg.integrable_sq.div_const _),
          integral_div, integral_div, div_self hfpos.ne', div_self hgpos.ne']
        norm_num
      change (∫ ω, f ω * g ω ∂P) / (a * b) ≤
          (1 / 2 : ℝ) * (∫ ω, ((f ω) ^ 2 / (∫ z, (f z) ^ 2 ∂P) +
            (g ω) ^ 2 / (∫ z, (g z) ^ 2 ∂P)) ∂P) at hle
      rw [hadd_eq] at hle
      have h1 : (∫ ω, f ω * g ω ∂P) / (a * b) ≤ 1 := by linarith
      have h2 : (∫ ω, f ω * g ω ∂P) ≤ a * b := (div_le_one (mul_pos ha hb)).mp h1
      simpa only [a, b, ← Real.sqrt_mul hfpos.le] using h2

/-- Finite-sum form of `bf:lem:walk` (`bf:eq:walk`): for independent centered `ξ_i` with
`𝔼[ξ_i^4] ≤ M` and arbitrary nonnegative random weights `(q_k)_{k < N}` summing to at most `1`
almost surely, `𝔼[∑_{k < N} q_k k^4] ≤ A L^{8/3}` implies
`𝔼[∑_{k < N} q_k S_k^2] ≤ (2 √M + 16 √(A M)) L^{2/3}` and hence the same bound on
`𝔼[(∑_{k < N} q_k |S_k|)^2]`. Covers all `L > 0`, including `0 < L < 1`. -/
theorem integral_weighted_partialSum_sq_finset_le {N : ℕ}
    (ξ q : ℕ → Ω → ℝ) {M A L : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hL : 0 < L)
    (hi : iIndepFun ξ P) (hL4 : ∀ i, MemLp (ξ i) 4 P) (hzero : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    (hfourth : ∀ i, ∫ ω, (ξ i ω) ^ 4 ∂P ≤ M)
    (hq_meas : ∀ k < N, AEMeasurable (q k) P)
    (hq_nonneg : ∀ᵐ ω ∂P, ∀ k < N, 0 ≤ q k ω)
    (hq_sum : ∀ᵐ ω ∂P, (∑ k ∈ Finset.range N, q k ω) ≤ 1)
    (hq_mom : (∫ ω, ∑ k ∈ Finset.range N, q k ω * (k : ℝ) ^ 4 ∂P) ≤ A * L ^ (8 / 3 : ℝ)) :
    let S := fun (k : ℕ) (ω : Ω) => ∑ i ∈ Finset.range k, ξ i ω
    Integrable (fun ω => ∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2) P ∧
      Integrable (fun ω => (∑ k ∈ Finset.range N, q k ω * |S k ω|) ^ 2) P ∧
      (∫ ω, ∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2 ∂P) ≤
        (2 * Real.sqrt M + 16 * Real.sqrt (A * M)) * L ^ (2 / 3 : ℝ) ∧
      (∫ ω, (∑ k ∈ Finset.range N, q k ω * |S k ω|) ^ 2 ∂P) ≤
        (2 * Real.sqrt M + 16 * Real.sqrt (A * M)) * L ^ (2 / 3 : ℝ) := by
  let S := fun (k : ℕ) (ω : Ω) => ∑ i ∈ Finset.range k, ξ i ω
  have hS_eq : ∀ (n k : ℕ) (hk : k ≤ n) (ω : Ω),
      S k ω = ∑ i : Fin k, ξ (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin n).1 ω := fun n k hk ω => by
    dsimp [S]
    rw [← Fin.sum_univ_eq_sum_range]
  have hS_sq_le : ∀ (n k : ℕ) (hk : k ≤ n) (ω : Ω),
      (S k ω) ^ 2 ≤
        (prefixMaximum n (fun i : Fin n => ξ i.1 ω)) ^ 2 +
          (prefixMaximum n (fun i : Fin n => -ξ i.1 ω)) ^ 2 := fun n k hk ω => by
    rw [hS_eq n k hk ω]
    exact abs_partialSum_sq_le_two_sided n (fun i : Fin n => ξ i.1 ω) k hk
  have hS_mem4 : ∀ k, MemLp (S k) 4 P := fun k =>
    memLp_finsetSum (Finset.range k) fun i _ => hL4 i
  have hS_sq_int : ∀ k, Integrable (fun ω => (S k ω) ^ 2) P := fun k =>
    ((hS_mem4 k).mono_exponent (by norm_num)).integrable_sq
  have hq_le_one : ∀ k < N, ∀ᵐ ω ∂P, 0 ≤ q k ω ∧ q k ω ≤ 1 := by
    intro k hk
    filter_upwards [hq_nonneg, hq_sum] with ω hnn hsum
    refine ⟨hnn k hk, ?_⟩
    have hmem : k ∈ Finset.range N := Finset.mem_range.mpr hk
    exact (Finset.single_le_sum (fun j hj => hnn j (Finset.mem_range.mp hj)) hmem).trans hsum
  have hqS2_int : Integrable (fun ω => ∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2) P := by
    refine integrable_finsetSum _ fun k hk => ?_
    have hkN : k < N := Finset.mem_range.mp hk
    refine (hS_sq_int k).bdd_mul (hq_meas k hkN).aestronglyMeasurable (c := 1) ?_
    filter_upwards [hq_le_one k hkN] with ω ⟨h0, h1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hqS_abs_sq_le : ∀ᵐ ω ∂P,
      (∑ k ∈ Finset.range N, q k ω * |S k ω|) ^ 2 ≤
        ∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2 := by
    filter_upwards [hq_nonneg, hq_sum] with ω hnn hsum
    have hcs :
        (∑ k ∈ Finset.range N, q k ω * |S k ω|) ^ 2 ≤
          (∑ k ∈ Finset.range N, q k ω) * (∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2) := by
      have hrewrite :
          (∑ k ∈ Finset.range N, q k ω * |S k ω|) =
            ∑ k ∈ Finset.range N, Real.sqrt (q k ω) * (Real.sqrt (q k ω) * |S k ω|) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hq0 : 0 ≤ q k ω := hnn k (Finset.mem_range.mp hk)
        rw [← mul_assoc, Real.mul_self_sqrt hq0]
      rw [hrewrite]
      calc
        (∑ k ∈ Finset.range N, Real.sqrt (q k ω) * (Real.sqrt (q k ω) * |S k ω|)) ^ 2
            ≤ (∑ k ∈ Finset.range N, (Real.sqrt (q k ω)) ^ 2) *
                (∑ k ∈ Finset.range N, (Real.sqrt (q k ω) * |S k ω|) ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ k ∈ Finset.range N, q k ω) * (∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2) := by
            congr 1
            · refine Finset.sum_congr rfl fun k hk =>
                Real.sq_sqrt (hnn k (Finset.mem_range.mp hk))
            · refine Finset.sum_congr rfl fun k hk => ?_
              rw [mul_pow, Real.sq_sqrt (hnn k (Finset.mem_range.mp hk)), sq_abs]
    have hsum2_nn : 0 ≤ ∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2 :=
      Finset.sum_nonneg fun k hk => mul_nonneg (hnn k (Finset.mem_range.mp hk)) (sq_nonneg _)
    calc
      (∑ k ∈ Finset.range N, q k ω * |S k ω|) ^ 2
          ≤ (∑ k ∈ Finset.range N, q k ω) * (∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2) := hcs
      _ ≤ 1 * (∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2) :=
        mul_le_mul_of_nonneg_right hsum hsum2_nn
      _ = ∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2 := one_mul _
  have hqS_abs_sq_int : Integrable (fun ω => (∑ k ∈ Finset.range N, q k ω * |S k ω|) ^ 2) P := by
    have hmeas_sum : AEStronglyMeasurable (fun ω => ∑ k ∈ Finset.range N, q k ω * |S k ω|) P :=
      Finset.aestronglyMeasurable_fun_sum _ fun k hk =>
        (hq_meas k (Finset.mem_range.mp hk)).aestronglyMeasurable.mul
          (continuous_abs.comp_aestronglyMeasurable (hS_mem4 k).aestronglyMeasurable)
    refine hqS2_int.mono' (hmeas_sum.pow 2) ?_
    filter_upwards [hqS_abs_sq_le] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hω
  suffices hmain :
      (∫ ω, ∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2 ∂P) ≤
        (2 * Real.sqrt M + 16 * Real.sqrt (A * M)) * L ^ (2 / 3 : ℝ) by
    refine ⟨hqS2_int, hqS_abs_sq_int, hmain,
      (integral_mono_ae hqS_abs_sq_int hqS2_int hqS_abs_sq_le).trans hmain⟩
  let R : ℕ := Nat.ceil (L ^ (2 / 3 : ℝ))
  have hL23_pos : 0 < L ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hL (2 / 3 : ℝ)
  have hR_pos : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hL23_pos).ne'
  have hL23_le_R : L ^ (2 / 3 : ℝ) ≤ (R : ℝ) := Nat.le_ceil _
  have hR_sub_le : ((R - 1 : ℕ) : ℝ) ≤ L ^ (2 / 3 : ℝ) := by
    have hlt : (R : ℝ) - 1 < L ^ (2 / 3 : ℝ) := by
      have := Nat.ceil_lt_add_one hL23_pos.le
      linarith
    rw [Nat.cast_sub hR_pos, Nat.cast_one]
    exact hlt.le
  -- Cover `Finset.range N` by `[0, R)` and dyadic blocks `[2^j R, 2^(j+1) R)` for `j < N`.
  let blk : ℕ → Finset ℕ := fun j =>
    (Finset.range N).filter (fun k => 2 ^ j * R ≤ k ∧ k < 2 ^ (j + 1) * R)
  let init : Finset ℕ := (Finset.range N).filter (fun k => k < R)
  have hcover (ω : Ω) :
      (∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2) =
        (∑ k ∈ init, q k ω * (S k ω) ^ 2) +
          ∑ j ∈ Finset.range N, ∑ k ∈ blk j, q k ω * (S k ω) ^ 2 := by
    have hdisj : ∀ j₁ ∈ Finset.range N, ∀ j₂ ∈ Finset.range N, j₁ ≠ j₂ →
        Disjoint (blk j₁) (blk j₂) := by
      intro j₁ _ j₂ _ hne
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [blk, Finset.mem_filter] at hk₁ hk₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) hlt
        have : 2 ^ (j₁ + 1) * R ≤ 2 ^ j₂ * R := Nat.mul_le_mul_right R hpow
        omega
      · have hpow : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) hgt
        have : 2 ^ (j₂ + 1) * R ≤ 2 ^ j₁ * R := Nat.mul_le_mul_right R hpow
        omega
    have hdisj_init : Disjoint init ((Finset.range N).biUnion blk) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [init, Finset.mem_filter] at hk1
      simp only [Finset.mem_biUnion, Finset.mem_range, blk, Finset.mem_filter] at hk2
      rcases hk2 with ⟨j, _, _, hjlo, _⟩
      have : R ≤ 2 ^ j * R := Nat.le_mul_of_pos_left R (by positivity)
      omega
    have hunion : init ∪ (Finset.range N).biUnion blk = Finset.range N := by
      ext k
      simp only [Finset.mem_union, init, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_range, blk]
      constructor
      · rintro (⟨hk, _⟩ | ⟨_, _, hk, _⟩) <;> exact hk
      · intro hkN
        by_cases hkR : k < R
        · exact Or.inl ⟨hkN, hkR⟩
        · right
          have hge : R ≤ k := not_lt.mp hkR
          have hpos : 0 < k / R := Nat.div_pos hge (by omega)
          let j : ℕ := Nat.log 2 (k / R)
          have hj_lo : 2 ^ j ≤ k / R := Nat.pow_log_le_self 2 hpos.ne'
          have hj_hi : k / R < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (k / R)
          have hkj_lo : 2 ^ j * R ≤ k := (Nat.le_div_iff_mul_le (by omega)).mp hj_lo
          have hkj_hi : k < 2 ^ (j + 1) * R := (Nat.div_lt_iff_lt_mul (by omega)).mp hj_hi
          have hj_lt_N : j < N := by
            have h1 : j < 2 ^ j := Nat.lt_two_pow_self
            have h2 : 2 ^ j ≤ 2 ^ j * R := Nat.le_mul_of_pos_right (2 ^ j) (by omega)
            omega
          exact ⟨j, hj_lt_N, hkN, hkj_lo, hkj_hi⟩
    rw [← Finset.sum_biUnion (fun j₁ hj₁ j₂ hj₂ hne => hdisj j₁ hj₁ j₂ hj₂ hne),
      ← Finset.sum_union hdisj_init, hunion]
  -- Integrability of each piece.
  have hsub_int : ∀ (s : Finset ℕ), s ⊆ Finset.range N →
      Integrable (fun ω => ∑ k ∈ s, q k ω * (S k ω) ^ 2) P := by
    intro s hs
    refine integrable_finsetSum _ fun k hk => ?_
    have hkN : k < N := Finset.mem_range.mp (hs hk)
    refine (hS_sq_int k).bdd_mul (hq_meas k hkN).aestronglyMeasurable (c := 1) ?_
    filter_upwards [hq_le_one k hkN] with ω ⟨h0, h1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hinit_int : Integrable (fun ω => ∑ k ∈ init, q k ω * (S k ω) ^ 2) P :=
    hsub_int init (Finset.filter_subset _ _)
  have hblk_int : ∀ j, Integrable (fun ω => ∑ k ∈ blk j, q k ω * (S k ω) ^ 2) P := fun j =>
    hsub_int (blk j) (Finset.filter_subset _ _)
  -- Bound the initial block `k < R`.
  have hinit_bd : (∫ ω, ∑ k ∈ init, q k ω * (S k ω) ^ 2 ∂P) ≤
      2 * Real.sqrt M * L ^ (2 / 3 : ℝ) := by
    obtain ⟨hB_mem, hB_nn, hB_mean, _⟩ :=
      two_sided_max_moments (R - 1) ξ hi hL4 hzero M hM hfourth
    let B := fun ω =>
      (prefixMaximum (R - 1) (fun i : Fin (R - 1) => ξ i.1 ω)) ^ 2 +
        (prefixMaximum (R - 1) (fun i : Fin (R - 1) => -ξ i.1 ω)) ^ 2
    have hpt : ∀ᵐ ω ∂P, (∑ k ∈ init, q k ω * (S k ω) ^ 2) ≤ B ω := by
      filter_upwards [hq_nonneg, hq_sum] with ω hnn hsum
      calc
        (∑ k ∈ init, q k ω * (S k ω) ^ 2)
            ≤ ∑ k ∈ init, q k ω * B ω := by
              refine Finset.sum_le_sum fun k hk => ?_
              simp only [init, Finset.mem_filter, Finset.mem_range] at hk
              exact mul_le_mul_of_nonneg_left (hS_sq_le (R - 1) k (by omega) ω) (hnn k hk.1)
        _ = (∑ k ∈ init, q k ω) * B ω := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * B ω := by
              refine mul_le_mul_of_nonneg_right ?_ (hB_nn ω)
              exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun k hk _ => hnn k (Finset.mem_range.mp hk))).trans hsum
        _ = B ω := one_mul _
    calc
      (∫ ω, ∑ k ∈ init, q k ω * (S k ω) ^ 2 ∂P) ≤ ∫ ω, B ω ∂P :=
        integral_mono_ae hinit_int (hB_mem.integrable (by norm_num)) hpt
      _ ≤ 2 * ((R - 1 : ℕ) : ℝ) * Real.sqrt M := hB_mean
      _ ≤ 2 * Real.sqrt M * L ^ (2 / 3 : ℝ) := by
        have hsqrt_nn : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
        nlinarith [hR_sub_le]
  -- Bound each dyadic block `blk j`.
  have hblk_bd : ∀ j : ℕ,
      (∫ ω, ∑ k ∈ blk j, q k ω * (S k ω) ^ 2 ∂P) ≤
        8 * Real.sqrt (A * M) * ((1 / 2 : ℝ) ^ j) * L ^ (2 / 3 : ℝ) := by
    intro j
    let r : ℕ := 2 ^ j * R
    have hr_pos : (0 : ℝ) < (r : ℝ) := by
      have : 0 < r := Nat.mul_pos (by positivity) (by omega)
      exact_mod_cast this
    let Q := fun ω => ∑ k ∈ blk j, q k ω
    have hQ_ae : ∀ᵐ ω ∂P, 0 ≤ Q ω ∧ Q ω ≤ 1 := by
      filter_upwards [hq_nonneg, hq_sum] with ω hnn hsum
      refine ⟨Finset.sum_nonneg fun k hk => hnn k (Finset.mem_range.mp (Finset.filter_subset _ _ hk)),
        ?_⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun k hk _ => hnn k (Finset.mem_range.mp hk))).trans hsum
    have hQ_meas : AEStronglyMeasurable Q P :=
      Finset.aestronglyMeasurable_fun_sum _ fun k hk =>
        (hq_meas k (Finset.mem_range.mp (Finset.filter_subset _ _ hk))).aestronglyMeasurable
    have hQ_mem2 : MemLp Q 2 P := by
      refine (memLp_const (1 : ℝ)).mono' hQ_meas ?_
      filter_upwards [hQ_ae] with ω ⟨h0, h1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1
    have hQ_int : Integrable Q P := hQ_mem2.integrable (by norm_num)
    have hQ_sq_le_mean : (∫ ω, (Q ω) ^ 2 ∂P) ≤ ∫ ω, Q ω ∂P := by
      refine integral_mono_ae hQ_mem2.integrable_sq hQ_int ?_
      filter_upwards [hQ_ae] with ω ⟨h0, h1⟩
      nlinarith
    have hmom_int : Integrable (fun ω => ∑ k ∈ Finset.range N, q k ω * (k : ℝ) ^ 4) P := by
      refine integrable_finsetSum _ fun k hk => ?_
      have hkN : k < N := Finset.mem_range.mp hk
      refine (integrable_const ((k : ℝ) ^ 4)).bdd_mul (hq_meas k hkN).aestronglyMeasurable (c := 1) ?_
      filter_upwards [hq_le_one k hkN] with ω ⟨h0, h1⟩
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1
    have hQ_mean_bd : (∫ ω, Q ω ∂P) ≤ A * L ^ (8 / 3 : ℝ) / (r : ℝ) ^ 4 := by
      rw [le_div_iff₀ (pow_pos hr_pos 4)]
      have hpt : ∀ᵐ ω ∂P, Q ω * (r : ℝ) ^ 4 ≤ ∑ k ∈ Finset.range N, q k ω * (k : ℝ) ^ 4 := by
        filter_upwards [hq_nonneg] with ω hnn
        calc
          Q ω * (r : ℝ) ^ 4 = ∑ k ∈ blk j, q k ω * (r : ℝ) ^ 4 := Finset.sum_mul _ _ _
          _ ≤ ∑ k ∈ blk j, q k ω * (k : ℝ) ^ 4 := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [blk, Finset.mem_filter, Finset.mem_range] at hk
            refine mul_le_mul_of_nonneg_left ?_ (hnn k hk.1)
            have hrk : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.2.1
            exact pow_le_pow_left₀ hr_pos.le hrk 4
          _ ≤ ∑ k ∈ Finset.range N, q k ω * (k : ℝ) ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ =>
              mul_nonneg (hnn k (Finset.mem_range.mp hk)) (by positivity)
      calc
        (∫ ω, Q ω ∂P) * (r : ℝ) ^ 4 = ∫ ω, Q ω * (r : ℝ) ^ 4 ∂P := (integral_mul_const _ _).symm
        _ ≤ ∫ ω, ∑ k ∈ Finset.range N, q k ω * (k : ℝ) ^ 4 ∂P :=
          integral_mono_ae (hQ_int.mul_const _) hmom_int hpt
        _ ≤ A * L ^ (8 / 3 : ℝ) := hq_mom
    obtain ⟨hB_mem, _, _, hB_sq_bd⟩ :=
      two_sided_max_moments (2 * r) ξ hi hL4 hzero M hM hfourth
    let B := fun ω =>
      (prefixMaximum (2 * r) (fun i : Fin (2 * r) => ξ i.1 ω)) ^ 2 +
        (prefixMaximum (2 * r) (fun i : Fin (2 * r) => -ξ i.1 ω)) ^ 2
    have hpt_blk : ∀ᵐ ω ∂P, (∑ k ∈ blk j, q k ω * (S k ω) ^ 2) ≤ Q ω * B ω := by
      filter_upwards [hq_nonneg] with ω hnn
      calc
        (∑ k ∈ blk j, q k ω * (S k ω) ^ 2)
            ≤ ∑ k ∈ blk j, q k ω * B ω := by
              refine Finset.sum_le_sum fun k hk => ?_
              simp only [blk, Finset.mem_filter, Finset.mem_range] at hk
              have hk_le : k ≤ 2 * r := by
                have : 2 ^ (j + 1) * R = 2 * r := by dsimp [r]; ring
                omega
              exact mul_le_mul_of_nonneg_left (hS_sq_le (2 * r) k hk_le ω) (hnn k hk.1)
        _ = Q ω * B ω := (Finset.sum_mul _ _ _).symm
    have hprod_bd :
        (∫ ω, (Q ω) ^ 2 ∂P) * (∫ ω, (B ω) ^ 2 ∂P) ≤
          (8 * Real.sqrt (A * M) * ((1 / 2 : ℝ) ^ j) * L ^ (2 / 3 : ℝ)) ^ 2 := by
      have hQ2_bd : (∫ ω, (Q ω) ^ 2 ∂P) ≤ A * L ^ (8 / 3 : ℝ) / (r : ℝ) ^ 4 :=
        hQ_sq_le_mean.trans hQ_mean_bd
      have hB2_nn : 0 ≤ ∫ ω, (B ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
      have hQ2_nn : 0 ≤ A * L ^ (8 / 3 : ℝ) / (r : ℝ) ^ 4 := by positivity
      have hmul1 :
          (∫ ω, (Q ω) ^ 2 ∂P) * (∫ ω, (B ω) ^ 2 ∂P) ≤
            (A * L ^ (8 / 3 : ℝ) / (r : ℝ) ^ 4) * (16 * M * ((2 * r : ℕ) : ℝ) ^ 2) :=
        mul_le_mul hQ2_bd hB_sq_bd hB2_nn hQ2_nn
      have hsimp :
          (A * L ^ (8 / 3 : ℝ) / (r : ℝ) ^ 4) * (16 * M * ((2 * r : ℕ) : ℝ) ^ 2) =
            64 * (A * M) * L ^ (8 / 3 : ℝ) / (r : ℝ) ^ 2 := by
        push_cast
        field_simp [hr_pos.ne']
        ring
      have hr_ge : (2 : ℝ) ^ j * L ^ (2 / 3 : ℝ) ≤ (r : ℝ) := by
        have : (r : ℝ) = (2 : ℝ) ^ j * (R : ℝ) := by dsimp [r]; push_cast; ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hL23_le_R (by positivity)
      have hr_sq_ge : ((2 : ℝ) ^ j * L ^ (2 / 3 : ℝ)) ^ 2 ≤ (r : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hr_ge 2
      have hdiv_le :
          64 * (A * M) * L ^ (8 / 3 : ℝ) / (r : ℝ) ^ 2 ≤
            64 * (A * M) * L ^ (8 / 3 : ℝ) / ((2 : ℝ) ^ j * L ^ (2 / 3 : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hr_sq_ge
      have hfinal_eq :
          64 * (A * M) * L ^ (8 / 3 : ℝ) / ((2 : ℝ) ^ j * L ^ (2 / 3 : ℝ)) ^ 2 =
            (8 * Real.sqrt (A * M) * ((1 / 2 : ℝ) ^ j) * L ^ (2 / 3 : ℝ)) ^ 2 := by
        have hAM : (Real.sqrt (A * M)) ^ 2 = A * M := Real.sq_sqrt (mul_nonneg hA hM)
        have hLpow : L ^ (8 / 3 : ℝ) = (L ^ (2 / 3 : ℝ)) ^ 2 * (L ^ (2 / 3 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, ← Real.rpow_add hL]
          norm_num
        rw [mul_pow, mul_pow, mul_pow, mul_pow, hAM, one_div_pow, hLpow]
        have h2j : ((2 : ℝ) ^ j) ≠ 0 := by positivity
        field_simp [h2j, hL23_pos.ne']
        ring
      linarith [hmul1, hsimp, hdiv_le, hfinal_eq]
    calc
      (∫ ω, ∑ k ∈ blk j, q k ω * (S k ω) ^ 2 ∂P) ≤ ∫ ω, Q ω * B ω ∂P :=
        integral_mono_ae (hblk_int j) (hQ_mem2.integrable_mul hB_mem) hpt_blk
      _ ≤ Real.sqrt ((∫ ω, (Q ω) ^ 2 ∂P) * (∫ ω, (B ω) ^ 2 ∂P)) :=
        integral_mul_le_sqrt_mul_sqrt hQ_mem2 hB_mem
      _ ≤ Real.sqrt ((8 * Real.sqrt (A * M) * ((1 / 2 : ℝ) ^ j) * L ^ (2 / 3 : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt hprod_bd
      _ = 8 * Real.sqrt (A * M) * ((1 / 2 : ℝ) ^ j) * L ^ (2 / 3 : ℝ) :=
        Real.sqrt_sq (by positivity)
  -- Sum the initial block and geometric series of dyadic blocks.
  have hgeom : (∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j) ≤ 2 := by
    have hsum := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) N
    rw [hsum]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
    have heq : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by ring
    linarith
  have htotal :
      (∫ ω, ∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2 ∂P) =
        (∫ ω, ∑ k ∈ init, q k ω * (S k ω) ^ 2 ∂P) +
          ∑ j ∈ Finset.range N, ∫ ω, ∑ k ∈ blk j, q k ω * (S k ω) ^ 2 ∂P := by
    simp_rw [hcover]
    rw [integral_add hinit_int (integrable_finsetSum _ fun j _ => hblk_int j),
      integral_finsetSum _ fun j _ => hblk_int j]
  rw [htotal]
  have hdyad_sum :
      (∑ j ∈ Finset.range N, ∫ ω, ∑ k ∈ blk j, q k ω * (S k ω) ^ 2 ∂P) ≤
        16 * Real.sqrt (A * M) * L ^ (2 / 3 : ℝ) := by
    calc
      (∑ j ∈ Finset.range N, ∫ ω, ∑ k ∈ blk j, q k ω * (S k ω) ^ 2 ∂P)
          ≤ ∑ j ∈ Finset.range N, 8 * Real.sqrt (A * M) * ((1 / 2 : ℝ) ^ j) * L ^ (2 / 3 : ℝ) :=
            Finset.sum_le_sum fun j _ => hblk_bd j
      _ = 8 * Real.sqrt (A * M) * L ^ (2 / 3 : ℝ) * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 8 * Real.sqrt (A * M) * L ^ (2 / 3 : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 16 * Real.sqrt (A * M) * L ^ (2 / 3 : ℝ) := by ring
  linarith [hinit_bd, hdyad_sum]

/-- Full infinite-sum version of `bf:lem:walk` (`bf:eq:walk`): for independent centered `ξ_i` with
`𝔼[ξ_i^4] ≤ M` and arbitrary nonnegative random weights `(q_k)_{k ≥ 0}` with `∑' k, q_k ≤ 1`
almost surely, `𝔼[∑' k, q_k k^4] ≤ A L^{8/3}` implies almost-sure summability of `q_k |S_k|` and
`𝔼[(∑' k, q_k |S_k|)^2] ≤ (2 √M + 16 √(A M)) L^{2/3}` for every `L > 0`. -/
theorem integral_weighted_partialSum_tsum_le
    (ξ q : ℕ → Ω → ℝ) {M A L : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hL : 0 < L)
    (hi : iIndepFun ξ P) (hL4 : ∀ i, MemLp (ξ i) 4 P) (hzero : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    (hfourth : ∀ i, ∫ ω, (ξ i ω) ^ 4 ∂P ≤ M)
    (hq_meas : ∀ k, AEMeasurable (q k) P)
    (hq_nonneg : ∀ᵐ ω ∂P, ∀ k, 0 ≤ q k ω)
    (hq_sum : ∀ᵐ ω ∂P, Summable (fun k => q k ω) ∧ (∑' k, q k ω) ≤ 1)
    (hq_mom_summ : ∀ᵐ ω ∂P, Summable (fun k => q k ω * (k : ℝ) ^ 4))
    (hq_mom_int : Integrable (fun ω => ∑' k, q k ω * (k : ℝ) ^ 4) P)
    (hq_mom : (∫ ω, ∑' k, q k ω * (k : ℝ) ^ 4 ∂P) ≤ A * L ^ (8 / 3 : ℝ)) :
    let S := fun (k : ℕ) (ω : Ω) => ∑ i ∈ Finset.range k, ξ i ω
    (∀ᵐ ω ∂P, Summable (fun k => q k ω * |S k ω|)) ∧
      Integrable (fun ω => (∑' k, q k ω * |S k ω|) ^ 2) P ∧
      (∫ ω, (∑' k, q k ω * |S k ω|) ^ 2 ∂P) ≤
        (2 * Real.sqrt M + 16 * Real.sqrt (A * M)) * L ^ (2 / 3 : ℝ) := by
  let S := fun (k : ℕ) (ω : Ω) => ∑ i ∈ Finset.range k, ξ i ω
  let C : ℝ := (2 * Real.sqrt M + 16 * Real.sqrt (A * M)) * L ^ (2 / 3 : ℝ)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hfin (N : ℕ) :
      Integrable (fun ω => ∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2) P ∧
        (∫ ω, ∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2 ∂P) ≤ C := by
    have hsumN : ∀ᵐ ω ∂P, (∑ k ∈ Finset.range N, q k ω) ≤ 1 := by
      filter_upwards [hq_nonneg, hq_sum] with ω hnn ⟨hs, hle⟩
      exact (hs.sum_le_tsum (Finset.range N) (fun k _ => hnn k)).trans hle
    have hmomN : (∫ ω, ∑ k ∈ Finset.range N, q k ω * (k : ℝ) ^ 4 ∂P) ≤ A * L ^ (8 / 3 : ℝ) := by
      have hq_le1 : ∀ k < N, ∀ᵐ ω ∂P, 0 ≤ q k ω ∧ q k ω ≤ 1 := by
        intro k hk
        filter_upwards [hq_nonneg, hsumN] with ω hnn hsum
        exact ⟨hnn k,
          (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_range.mpr hk)).trans hsum⟩
      have hfin_mom_int : Integrable (fun ω => ∑ k ∈ Finset.range N, q k ω * (k : ℝ) ^ 4) P := by
        refine integrable_finsetSum _ fun k hk => ?_
        refine (integrable_const ((k : ℝ) ^ 4)).bdd_mul (hq_meas k).aestronglyMeasurable (c := 1) ?_
        filter_upwards [hq_le1 k (Finset.mem_range.mp hk)] with ω ⟨h0, h1⟩
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact h1
      have hpt : ∀ᵐ ω ∂P,
          (∑ k ∈ Finset.range N, q k ω * (k : ℝ) ^ 4) ≤ ∑' k, q k ω * (k : ℝ) ^ 4 := by
        filter_upwards [hq_nonneg, hq_mom_summ] with ω hnn hs
        exact hs.sum_le_tsum (Finset.range N) fun k _ => mul_nonneg (hnn k) (by positivity)
      exact (integral_mono_ae hfin_mom_int hq_mom_int hpt).trans hq_mom
    have h := integral_weighted_partialSum_sq_finset_le (N := N) ξ q hM hA hL hi hL4 hzero hfourth
      (fun k _ => hq_meas k) (hq_nonneg.mono fun ω h k _ => h k) hsumN hmomN
    exact ⟨h.1, h.2.2.1⟩
  -- Pass to the infinite sum via monotone convergence in `ℝ≥0∞`.
  let f : ℕ → Ω → ENNReal := fun N ω =>
    ∑ k ∈ Finset.range N, ENNReal.ofReal (q k ω * (S k ω) ^ 2)
  have hf_meas : ∀ N, AEMeasurable (f N) P := fun N =>
    Finset.aemeasurable_fun_sum _ fun k _ =>
      ((hq_meas k).mul ((memLp_finsetSum (Finset.range k) fun i _ => hL4 i).aemeasurable.pow_const 2)).ennreal_ofReal
  have hf_mono : ∀ᵐ ω ∂P, Monotone (fun N => f N ω) := ae_of_all _ fun ω m n hmn =>
    Finset.sum_le_sum_of_subset (Finset.range_mono hmn)
  have hf_lint_le : ∀ N, ∫⁻ ω, f N ω ∂P ≤ ENNReal.ofReal C := by
    intro N
    have hEq : f N =ᵐ[P] fun ω => ENNReal.ofReal (∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2) := by
      filter_upwards [hq_nonneg] with ω hnn
      dsimp [f]
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hnn k) (sq_nonneg _)]
    rw [lintegral_congr_ae hEq, ← ofReal_integral_eq_lintegral_ofReal (hfin N).1
      (hq_nonneg.mono fun ω hnn => Finset.sum_nonneg fun k _ => mul_nonneg (hnn k) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hfin N).2
  have hsup_eq : ∀ ω, (⨆ N, f N ω) = ∑' k, ENNReal.ofReal (q k ω * (S k ω) ^ 2) := fun ω =>
    (ENNReal.tsum_eq_iSup_nat (f := fun k => ENNReal.ofReal (q k ω * (S k ω) ^ 2))).symm
  have htsum_lint_le :
      (∫⁻ ω, ∑' k, ENNReal.ofReal (q k ω * (S k ω) ^ 2) ∂P) ≤ ENNReal.ofReal C := by
    simp_rw [← hsup_eq]
    rw [lintegral_iSup' hf_meas hf_mono]
    exact iSup_le hf_lint_le
  have htsum_lt_top : ∀ᵐ ω ∂P, (∑' k, ENNReal.ofReal (q k ω * (S k ω) ^ 2)) < ⊤ :=
    ae_lt_top' (AEMeasurable.iSup hf_meas |>.congr (ae_of_all _ hsup_eq))
      (lt_of_le_of_lt htsum_lint_le ENNReal.ofReal_lt_top).ne
  have hsumm_sq : ∀ᵐ ω ∂P, Summable (fun k => q k ω * (S k ω) ^ 2) := by
    filter_upwards [hq_nonneg, htsum_lt_top] with ω hnn hlt
    have hs := ENNReal.summable_toReal hlt.ne
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (hnn _) (sq_nonneg _))] using hs
  have hsumm_abs : ∀ᵐ ω ∂P, Summable (fun k => q k ω * |S k ω|) := by
    filter_upwards [hq_nonneg, hq_sum, hsumm_sq] with ω hnn ⟨hs1, _⟩ hs2
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hnn k) (abs_nonneg _))
      (fun k => ?_) (hs1.add hs2)
    have hq0 := hnn k
    have habs : |S k ω| ≤ 1 + (S k ω) ^ 2 := by nlinarith [sq_nonneg (|S k ω| - 1), sq_abs (S k ω)]
    have := mul_le_mul_of_nonneg_left habs hq0
    linarith
  have htsum_sq_int : Integrable (fun ω => ∑' k, q k ω * (S k ω) ^ 2) P := by
    have hmeas_tsum : AEStronglyMeasurable (fun ω => ∑' k, q k ω * (S k ω) ^ 2) P := by
      have hlim : ∀ᵐ ω ∂P, Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2)
          Filter.atTop (nhds (∑' k, q k ω * (S k ω) ^ 2)) :=
        hsumm_sq.mono fun ω h => h.hasSum.tendsto_sum_nat
      exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (fun N => (hfin N).1.aestronglyMeasurable) hlim
    have hlt_top : HasFiniteIntegral (fun ω => ∑' k, q k ω * (S k ω) ^ 2) P := by
      rw [hasFiniteIntegral_iff_ofReal (hq_nonneg.mono fun ω hnn =>
        tsum_nonneg fun k => mul_nonneg (hnn k) (sq_nonneg _))]
      have hEq : (fun ω => ENNReal.ofReal (∑' k, q k ω * (S k ω) ^ 2)) =ᵐ[P]
          fun ω => ∑' k, ENNReal.ofReal (q k ω * (S k ω) ^ 2) := by
        filter_upwards [hq_nonneg, hsumm_sq] with ω hnn hs
        exact ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hnn k) (sq_nonneg _)) hs
      rw [lintegral_congr_ae hEq]
      exact lt_of_le_of_lt htsum_lint_le ENNReal.ofReal_lt_top
    exact ⟨hmeas_tsum, hlt_top⟩
  have htsum_sq_le : (∫ ω, ∑' k, q k ω * (S k ω) ^ 2 ∂P) ≤ C := by
    have hEq : (fun ω => ENNReal.ofReal (∑' k, q k ω * (S k ω) ^ 2)) =ᵐ[P]
        fun ω => ∑' k, ENNReal.ofReal (q k ω * (S k ω) ^ 2) := by
      filter_upwards [hq_nonneg, hsumm_sq] with ω hnn hs
      exact ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hnn k) (sq_nonneg _)) hs
    have hof : ENNReal.ofReal (∫ ω, ∑' k, q k ω * (S k ω) ^ 2 ∂P) ≤ ENNReal.ofReal C := by
      rw [ofReal_integral_eq_lintegral_ofReal htsum_sq_int
        (hq_nonneg.mono fun ω hnn => tsum_nonneg fun k => mul_nonneg (hnn k) (sq_nonneg _)),
        lintegral_congr_ae hEq]
      exact htsum_lint_le
    exact (ENNReal.ofReal_le_ofReal_iff hC_nn).mp hof
  have hcs_ae : ∀ᵐ ω ∂P, (∑' k, q k ω * |S k ω|) ^ 2 ≤ ∑' k, q k ω * (S k ω) ^ 2 := by
    filter_upwards [hq_nonneg, hq_sum, hsumm_sq, hsumm_abs] with ω hnn ⟨hs1, hle1⟩ hs2 hsa
    have hlim : Filter.Tendsto (fun N => (∑ k ∈ Finset.range N, q k ω * |S k ω|) ^ 2)
        Filter.atTop (nhds ((∑' k, q k ω * |S k ω|) ^ 2)) :=
      (hsa.hasSum.tendsto_sum_nat).pow 2
    refine le_of_tendsto hlim (Filter.Eventually.of_forall fun N => ?_)
    have hrewrite :
        (∑ k ∈ Finset.range N, q k ω * |S k ω|) =
          ∑ k ∈ Finset.range N, Real.sqrt (q k ω) * (Real.sqrt (q k ω) * |S k ω|) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hnn k)]
    rw [hrewrite]
    calc
      (∑ k ∈ Finset.range N, Real.sqrt (q k ω) * (Real.sqrt (q k ω) * |S k ω|)) ^ 2
          ≤ (∑ k ∈ Finset.range N, (Real.sqrt (q k ω)) ^ 2) *
              (∑ k ∈ Finset.range N, (Real.sqrt (q k ω) * |S k ω|) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ k ∈ Finset.range N, q k ω) * (∑ k ∈ Finset.range N, q k ω * (S k ω) ^ 2) := by
          congr 1
          · exact Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hnn k)
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_pow, Real.sq_sqrt (hnn k), sq_abs]
      _ ≤ 1 * (∑' k, q k ω * (S k ω) ^ 2) := by
          refine mul_le_mul ((hs1.sum_le_tsum (Finset.range N) fun k _ => hnn k).trans hle1)
            (hs2.sum_le_tsum (Finset.range N) fun k _ => mul_nonneg (hnn k) (sq_nonneg _))
            (Finset.sum_nonneg fun k _ => mul_nonneg (hnn k) (sq_nonneg _)) zero_le_one
      _ = ∑' k, q k ω * (S k ω) ^ 2 := one_mul _
  have htsum_abs_sq_int : Integrable (fun ω => (∑' k, q k ω * |S k ω|) ^ 2) P := by
    have hmeas_abs : AEStronglyMeasurable (fun ω => ∑' k, q k ω * |S k ω|) P := by
      have hlim : ∀ᵐ ω ∂P, Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, q k ω * |S k ω|)
          Filter.atTop (nhds (∑' k, q k ω * |S k ω|)) :=
        hsumm_abs.mono fun ω h => h.hasSum.tendsto_sum_nat
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop (fun N => ?_) hlim
      exact Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
        (hq_meas k).aestronglyMeasurable.mul
          (continuous_abs.comp_aestronglyMeasurable
            (memLp_finsetSum (Finset.range k) fun i _ => hL4 i).aestronglyMeasurable)
    refine htsum_sq_int.mono' (hmeas_abs.pow 2) ?_
    filter_upwards [hcs_ae] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hω
  exact ⟨hsumm_abs, htsum_abs_sq_int,
    (integral_mono_ae htsum_abs_sq_int htsum_sq_int hcs_ae).trans htsum_sq_le⟩

/-- Existential form of `bf:lem:walk` (`bf:eq:walk`): for any `M, A ≥ 0`, there is a single
constant `C > 0` depending only on `A` and `M` such that for every `L > 0`, every probability space,
every sequence of independent centered random variables `(ξ_i)` with `𝔼[ξ_i^4] ≤ M`, and every
sequence of nonnegative weights `(q_k)` with `∑' k, q_k ≤ 1` a.s. and
`𝔼[∑' k, q_k k^4] ≤ A L^{8/3}`, the series `∑' k, q_k |S_k|` converges almost surely and
`𝔼[(∑' k, q_k |S_k|)^2] ≤ C L^{2/3}`. -/
theorem exists_weighted_partialSum_sq_le {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ C > 0, ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      (ξ q : ℕ → Ω' → ℝ) {L : ℝ}, 0 < L →
      iIndepFun ξ P' → (∀ i, MemLp (ξ i) 4 P') → (∀ i, ∫ ω, ξ i ω ∂P' = 0) →
      (∀ i, ∫ ω, (ξ i ω) ^ 4 ∂P' ≤ M) →
      (∀ k, AEMeasurable (q k) P') →
      (∀ᵐ ω ∂P', ∀ k, 0 ≤ q k ω) →
      (∀ᵐ ω ∂P', Summable (fun k => q k ω) ∧ (∑' k, q k ω) ≤ 1) →
      (∀ᵐ ω ∂P', Summable (fun k => q k ω * (k : ℝ) ^ 4)) →
      Integrable (fun ω => ∑' k, q k ω * (k : ℝ) ^ 4) P' →
      (∫ ω, ∑' k, q k ω * (k : ℝ) ^ 4 ∂P') ≤ A * L ^ (8 / 3 : ℝ) →
      let S := fun (k : ℕ) (ω : Ω') => ∑ i ∈ Finset.range k, ξ i ω
      (∀ᵐ ω ∂P', Summable (fun k => q k ω * |S k ω|)) ∧
        Integrable (fun ω => (∑' k, q k ω * |S k ω|) ^ 2) P' ∧
        (∫ ω, (∑' k, q k ω * |S k ω|) ^ 2 ∂P') ≤ C * L ^ (2 / 3 : ℝ) := by
  refine ⟨2 * Real.sqrt M + 16 * Real.sqrt (A * M) + 1, by positivity, ?_⟩
  intro Ω' _ P' _ ξ q L hL hi hL4 hzero hfourth hqm hqnn hqsum hqms hqmi hqmb
  obtain ⟨h1, h2, h3⟩ := integral_weighted_partialSum_tsum_le ξ q hM hA hL hi hL4 hzero hfourth
    hqm hqnn hqsum hqms hqmi hqmb
  refine ⟨h1, h2, h3.trans ?_⟩
  have hLpos : 0 ≤ L ^ (2 / 3 : ℝ) := (Real.rpow_pos_of_pos hL _).le
  nlinarith

end LatticeGrowth
