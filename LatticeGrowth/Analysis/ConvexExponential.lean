module

public import LatticeGrowth.Analysis.ConvexMonotonicity
public import Mathlib.Probability.Moments.IntegrableExpMul
import LatticeGrowth.Analysis.GapEvents
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! # Exponential moments from microscopic convexity

To bound a conditional probability, we show that the event forces the uniform
level into a short interval. This works even if a conditional law has atoms.
The resulting bounds hold for every bounded nonnegative weight on a low
enough gap tail, in particular for truncated exponential weights. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace LatticeGrowth.ConditionalUpdate

/-! ## Truncation of the Laplace transform

We shift the truncated exponential so that its excess over one vanishes
outside the low gap tail. If the truncated mean reached two, independence
and the two event estimates would bound it strictly below two. Fatou’s lemma
then removes the truncation. -/

section
open Real

private noncomputable def truncExp (s t x : ℝ) : ℝ :=
  exp (s * min (max x 0) t)

private theorem truncExp_pos (s t x : ℝ) : 0 < truncExp s t x :=
  exp_pos _

private theorem truncExp_le {s t x : ℝ} (hs : 0 ≤ s) :
    truncExp s t x ≤ exp (s * t) :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right ..) hs)

private theorem truncExp_one_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ℝ) :
    1 ≤ truncExp s t x :=
  one_le_exp_iff.mpr (mul_nonneg hs (le_min (le_max_right ..) ht))

private theorem truncExp_pair {s t x y z : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hz : z ≤ x + y) :
    truncExp s t z ≤ truncExp s t x * truncExp s t y := by
  unfold truncExp
  rw [← exp_add, ← mul_add, exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ hs
  have hx : 0 ≤ max x 0 := le_max_right ..
  have hy : 0 ≤ max y 0 := le_max_right ..
  rw [add_min, min_add, min_add]
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · exact (min_le_left ..).trans (max_le
      (hz.trans (add_le_add (le_max_left ..) (le_max_left ..))) (add_nonneg hx hy))
  · exact (min_le_right ..).trans (le_add_of_nonneg_right hy)
  · exact (min_le_right ..).trans (le_add_of_nonneg_left hx)
  · exact (min_le_right ..).trans (le_add_of_nonneg_left ht)

private theorem truncExp_shift {s t x y C : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hC : 0 ≤ C) (h : x ≤ C + y) :
    truncExp s t x ≤ exp (s * C) * truncExp s t y := by
  apply (truncExp_pair hs ht h).trans
  refine mul_le_mul_of_nonneg_right ?_ (truncExp_pos ..).le
  unfold truncExp
  rw [max_eq_left hC, exp_le_exp]
  exact mul_le_mul_of_nonneg_left (min_le_left ..) hs

private theorem truncExp_meas {s t : ℝ} : Measurable (truncExp s t) := by
  unfold truncExp
  fun_prop

private theorem truncExp_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {s : ℝ} (hs : 0 ≤ s) (t : ℝ)
    {f : Ω → ℝ} (hf : Measurable f) :
    Integrable (fun x => truncExp s t (f x)) P := by
  refine Integrable.of_bound (truncExp_meas.comp hf).aestronglyMeasurable (exp (s * t)) ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (truncExp_pos ..).le]
    exact truncExp_le hs

/-- Continuity of the truncated mean rules out a first crossing of two. -/
private theorem truncExp_mean_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {s : ℝ} (hs : 0 ≤ s) (T : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → (∫ v, truncExp s t (T - v) ∂ρ) ≠ 2) :
    ∀ t : ℝ, 0 ≤ t → (∫ v, truncExp s t (T - v) ∂ρ) ≤ 2 := by
  intro t ht
  have hc : ContinuousOn (fun u => ∫ v, truncExp s u (T - v) ∂ρ) (Icc 0 t) := by
    refine continuousOn_of_dominated (bound := fun _ => exp (s * t))
      (fun u _ => (truncExp_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · intro u hu
      exact ae_of_all _ fun v => by
        rw [Real.norm_of_nonneg (truncExp_pos ..).le]
        exact (truncExp_le hs).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hs))
    · exact ae_of_all _ fun _ => by unfold truncExp; fun_prop
  by_contra! hgt
  have hzero : (∫ v, truncExp s 0 (T - v) ∂ρ) ≤ 2 := by
    simp [truncExp]
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc ht hc (show (2 : ℝ) ∈ _ from ⟨hzero, hgt.le⟩)
  exact h u hu.1 he

/-- Fatou's lemma passes a uniform bound through the truncation. -/
private theorem exp_integrable_of_truncExp_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) {s C : ℝ} (hs : 0 ≤ s)
    (hb : ∀ t : ℝ, 0 ≤ t → (∫ x, truncExp s t (f x) ∂μ) ≤ C) :
    Integrable (fun x => exp (s * f x)) μ := by
  let G (n : ℕ) (x : ℝ) := truncExp s n (f x)
  have hi (n : ℕ) : Integrable (G n) μ := truncExp_integrable hs _ hf
  have h : Integrable (fun x => exp (s * max (f x) 0)) μ := by
    apply integrable_of_tendsto (G := G) _ (fun n => (hi n).aestronglyMeasurable)
    · apply ne_of_lt
      refine lt_of_le_of_lt (liminf_le_of_frequently_le' ?_) (ENNReal.ofReal_lt_top (r := C))
      refine .of_forall fun n => ?_
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
      apply ENNReal.ofReal_le_ofReal
      simpa only [G, Real.norm_of_nonneg (truncExp_pos ..).le] using hb n (Nat.cast_nonneg n)
    · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max (f x) 0))]
        with n hn
      simp only [G, truncExp, min_eq_left hn]
  refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left ..) hs)

/-- An event in the opposite coordinate controls the truncated moment of a
coordinate. The two integral identities express independence and the event mass. -/
private theorem truncExp_event_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f z c : Ω → ℝ} {A : Set ℝ}
    {s t C m a δ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hC : 0 ≤ C) (ha : 0 < a)
    (hf : Measurable f) (hz : Measurable z) (hc : Measurable c) (hA : MeasurableSet A)
    (hshift : ∀ p, c p ∈ A → f p ≤ C + z p)
    (hind : (∫ p, truncExp s t (f p) * A.indicator (fun _ => (1 : ℝ)) (c p) ∂P) = m * a)
    (hmass : (∫ p, A.indicator (fun _ => (1 : ℝ)) (c p) ∂P) = a)
    (hbound : (∫ p, (truncExp s t (z p) - 1) * A.indicator (fun _ => (1 : ℝ)) (c p) ∂P) ≤ δ) :
    m ≤ exp (s * C) * (1 + δ / a) := by
  let I (p : Ω) := A.indicator (fun _ => (1 : ℝ)) (c p)
  have hI : Measurable I := (measurable_const.indicator hA).comp hc
  have hI' : ∀ᵐ p ∂P, ‖I p‖ ≤ 1 := ae_of_all _ fun p => by
    by_cases h : c p ∈ A <;> simp [I, h]
  have hi : Integrable I P := Integrable.of_bound hI.aestronglyMeasurable _ hI'
  have hf' := (truncExp_integrable hs t hf).mul_bdd hI.aestronglyMeasurable hI'
  have hz' : Integrable (fun p => (truncExp s t (z p) - 1) * I p) P :=
    ((truncExp_integrable hs t hz).sub (integrable_const 1)).mul_bdd
      hI.aestronglyMeasurable hI'
  apply le_of_mul_le_mul_right _ ha
  calc
    m * a = ∫ p, truncExp s t (f p) * I p ∂P := hind.symm
    _ ≤ ∫ p, exp (s * C) * (I p + (truncExp s t (z p) - 1) * I p) ∂P := by
      refine integral_mono hf' ((hi.add hz').const_mul _) fun p => ?_
      by_cases hp : c p ∈ A
      · simpa [I, hp] using truncExp_shift hs ht hC (hshift p hp)
      · simp [I, hp]
    _ = exp (s * C) * (a + ∫ p, (truncExp s t (z p) - 1) * I p ∂P) := by
      rw [integral_const_mul, integral_add hi hz', show (∫ p, I p ∂P) = a from hmass]
    _ ≤ exp (s * C) * (a + δ) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_right hbound _) (exp_pos _).le
    _ = exp (s * C) * (1 + δ / a) * a := by
      rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ ha.ne']

private theorem truncExp_gap_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s t q : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hq : q ≤ 0) :
    (∫ v, truncExp s t (q - v) ∂gapLaw μ ν) ≤
      (∫ x, truncExp s t (-x) ∂μ) * ∫ y, truncExp s t y ∂ν := by
  have hm : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
  have hg : Measurable (fun v => truncExp s t (q - v)) :=
    truncExp_meas.comp (measurable_const.sub measurable_id)
  rw [gapLaw_eq_map, integral_map hm.aemeasurable hg.aestronglyMeasurable,
    ← integral_prod_mul (f := fun x => truncExp s t (-x)) (g := truncExp s t)]
  refine integral_mono (truncExp_integrable hs _ (measurable_const.sub hm))
    ((truncExp_integrable hs _ measurable_id.neg).mul_prod (truncExp_integrable hs _ measurable_id)) ?_
  intro p
  apply truncExp_pair hs ht
  linarith

/-- Two weighted bounds in a left tail of the gap imply one-sided exponential
moments. The first event restricts the second coordinate and vice versa.
This is the truncation argument of `lem:convexity-implies-exponential-moments`. -/
private theorem exp_integrable_of_gap_weights {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A B : Set ℝ} {L δ r T : ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (ha : 0 < ν.real A) (hb : 0 < μ.real B)
    (hLA : ∀ y ∈ A, -L ≤ y) (hLB : ∀ x ∈ B, x ≤ L) (hδ : 0 ≤ δ) (hr : 0 ≤ r)
    (hlt : (1 + δ / ν.real A) * (1 + r / μ.real B) < 2)
    (hw : ∀ W : ℝ → ℝ, Measurable W → (∀ v, 0 ≤ W v) → (∃ C, ∀ v, W v ≤ C) →
      (∀ v, T < v → W v = 0) →
      (∫ p, W (p.1 - p.2) * A.indicator (fun _ => (1 : ℝ)) p.2 ∂μ.prod ν) ≤
        δ * (∫ v, W v ∂gapLaw μ ν) ∧
      (∫ p, W (p.1 - p.2) * B.indicator (fun _ => (1 : ℝ)) p.1 ∂μ.prod ν) ≤
        r * ∫ v, W v ∂gapLaw μ ν) :
    ∃ s : ℝ, 0 < s ∧ Integrable (fun x : ℝ => exp (-s * x)) μ ∧
      Integrable (fun y : ℝ => exp (s * y)) ν := by
  let q := min T 0
  let C := |L - q|
  have hC : 0 ≤ C := abs_nonneg _
  have hL : L - q ≤ C := le_abs_self _
  let M (s p a : ℝ) := exp (s * C) * (1 + p / a)
  have hc : Continuous (fun s => M s δ (ν.real A) * M s r (μ.real B)) := by
    unfold M
    fun_prop
  obtain ⟨s, hs, hsmall⟩ := (hc.continuousAt (x := 0)).eventually_lt_const
    (show M 0 δ (ν.real A) * M 0 r (μ.real B) < 2 by simpa [M] using hlt)
    |>.exists_gt
  -- As long as the truncated gap moment is at most two, the excess over one
  -- is an admissible weight of mass at most one.
  have bounds (t : ℝ) (ht : 0 ≤ t) (hgap : (∫ v, truncExp s t (q - v) ∂gapLaw μ ν) ≤ 2) :
      (∫ x, truncExp s t (-x) ∂μ) ≤ M s δ (ν.real A) ∧
      (∫ y, truncExp s t y ∂ν) ≤ M s r (μ.real B) := by
    let W (v : ℝ) := truncExp s t (q - v) - 1
    have hWm : Measurable W :=
      (truncExp_meas.comp (measurable_const.sub measurable_id)).sub measurable_const
    have hW0 (v : ℝ) : 0 ≤ W v := sub_nonneg.mpr (truncExp_one_le hs.le ht _)
    have hWC : ∃ c, ∀ v, W v ≤ c :=
      ⟨exp (s * t) - 1, fun _ => sub_le_sub_right (truncExp_le hs.le) _⟩
    have hWT (v : ℝ) (hv : T < v) : W v = 0 := by
      have hv' : q - v ≤ 0 := sub_nonpos.mpr ((min_le_left ..).trans hv.le)
      simp [W, truncExp, max_eq_right hv', min_eq_left ht]
    have hmass : (∫ v, W v ∂gapLaw μ ν) ≤ 1 := by
      have hi : Integrable (fun v => truncExp s t (q - v)) (gapLaw μ ν) :=
        truncExp_integrable hs.le _ (measurable_const.sub measurable_id)
      unfold W
      rw [integral_sub hi (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul]
      linarith
    obtain ⟨hwA, hwB⟩ := hw W hWm hW0 hWC hWT
    constructor
    · refine truncExp_event_bound (P := μ.prod ν) (f := fun p => -p.1)
        (z := fun p => q - (p.1 - p.2)) (c := Prod.snd) hs.le ht hC ha
        measurable_fst.neg (by fun_prop) measurable_snd hA ?_ ?_ ?_
        (hwA.trans (mul_le_of_le_one_right hδ hmass))
      · intro p hp
        linarith [hLA _ hp]
      · rw [integral_prod_mul (f := fun x => truncExp s t (-x))
          (g := A.indicator (fun _ => (1 : ℝ))), integral_indicator_const _ hA]
        simp
      · simpa [integral_indicator_const _ hA] using
          (integral_prod_mul (μ := μ) (ν := ν) (fun _ => (1 : ℝ)) (A.indicator (fun _ => 1)))
    · refine truncExp_event_bound (P := μ.prod ν) (f := Prod.snd)
        (z := fun p => q - (p.1 - p.2)) (c := Prod.fst) hs.le ht hC hb
        measurable_snd (by fun_prop) measurable_fst hB ?_ ?_ ?_
        (hwB.trans (mul_le_of_le_one_right hr hmass))
      · intro p hp
        linarith [hLB _ hp]
      · simpa [integral_indicator_const _ hB, mul_comm] using
          (integral_prod_mul (μ := μ) (ν := ν) (B.indicator (fun _ => 1)) (truncExp s t))
      · simpa [integral_indicator_const _ hB] using
          (integral_prod_mul (μ := μ) (ν := ν) (B.indicator (fun _ => (1 : ℝ))) (fun _ => 1))
  have uniform := truncExp_mean_le (ρ := gapLaw μ ν) hs.le q (by
    intro t ht he
    obtain ⟨hx, hy⟩ := bounds t ht he.le
    have hx0 : 0 ≤ ∫ x, truncExp s t (-x) ∂μ :=
      integral_nonneg fun _ => (truncExp_pos ..).le
    have hy0 : 0 ≤ ∫ y, truncExp s t y ∂ν :=
      integral_nonneg fun _ => (truncExp_pos ..).le
    apply hsmall.not_ge
    rw [← he]
    exact (truncExp_gap_le hs.le ht (min_le_right T 0)).trans
      (mul_le_mul hx hy hy0 (hx0.trans hx)))
  refine ⟨s, hs, ?_, ?_⟩
  · simpa only [Pi.neg_apply, id_eq, mul_neg, neg_mul] using
      exp_integrable_of_truncExp_le (μ := μ) measurable_id.neg hs.le
        (fun t ht => (bounds t ht (uniform t ht)).1)
  · exact exp_integrable_of_truncExp_le (μ := ν) measurable_id hs.le
      (fun t ht => (bounds t ht (uniform t ht)).2)

end

/-! ## Concentration of the uniform level at low gaps -/

local notation "𝒰" => (volume.restrict (Ioo (0 : ℝ) 1))
local instance : IsProbabilityMeasure 𝒰 := ⟨by simp [Real.volume_Ioo]⟩

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ConditionalUpdate μ ν}

local notation "S" => gapSet μ.support ν.support

/-- An event confined to a set of uniform levels has at most that fraction
of the mass under any weighting of the gap supported on the specified tail. -/
private theorem weight_bound (D : ConditionalUpdate μ ν) {T r : ℝ}
    {W : ℝ → ℝ} (hm : Measurable W) (hn : ∀ v, 0 ≤ W v)
    (hb : ∃ C, ∀ v, W v ≤ C) (ht : ∀ v, T < v → W v = 0)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) {E J : Set ℝ}
    (hE : MeasurableSet E) (hJ : MeasurableSet J) (hr : (𝒰).real J ≤ r)
    (h : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ S, v ≤ T → f (D.pair (u, v)) ∈ E → u ∈ J) :
    (∫ p, W (p.1 - p.2) * E.indicator (fun _ => (1 : ℝ)) (f p) ∂μ.prod ν) ≤
      r * ∫ v, W v ∂gapLaw μ ν := by
  obtain ⟨C, hC⟩ := hb
  have hW : Integrable W (gapLaw μ ν) :=
    (integrable_const C).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (hn v)]; exact hC v)
  have he : Measurable (fun p : ℝ × ℝ =>
      W (p.1 - p.2) * E.indicator (fun _ => (1 : ℝ)) (f p)) :=
    (hm.comp (measurable_fst.sub measurable_snd)).mul
      ((measurable_const.indicator hE).comp hf)
  rw [← D.map_pair, integral_map D.measurable_pair.aemeasurable he.aestronglyMeasurable]
  let g : ℝ → ℝ := J.indicator (fun _ => 1)
  have hg : Integrable g 𝒰 := (integrable_const _).indicator hJ
  calc
    _ ≤ ∫ p, g p.1 * W p.2 ∂(𝒰).prod (gapLaw μ ν) := by
      apply integral_mono_of_nonneg _ (hg.mul_prod hW)
      · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
            (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))),
          Measure.quasiMeasurePreserving_snd.ae (gapSet_mem_ae_gapLaw μ ν)] with p hu hv
        simp only [pair, localPair_gap, g, mul_comm _ (W _)]
        by_cases hv' : T < p.2
        · simp [ht _ hv']
        apply mul_le_mul_of_nonneg_left _ (hn _)
        by_cases hx : f (D.pair p) ∈ E
        · rw [indicator_of_mem (h p.1 hu p.2 hv (not_lt.mp hv') hx)]
          exact le_of_eq (indicator_of_mem hx _)
        · rw [indicator_of_notMem (show f (localPair (D.theta p.1) p.2) ∉ E from hx)]
          exact indicator_nonneg (fun _ _ => zero_le_one) _
      · exact ae_of_all _ fun p => mul_nonneg (hn _) (indicator_nonneg (fun _ _ => zero_le_one) _)
    _ = (𝒰).real J * ∫ v, W v ∂gapLaw μ ν := by
      rw [integral_prod_mul, show (∫ u, g u ∂𝒰) = (𝒰).real J from integral_indicator_one hJ]
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (integral_nonneg hn)

/-- A strictly falling secant of a convex function forces unbounded growth
to the left if the gap domain extends that far. -/
private theorem left_growth {s : Set ℝ} {g : ℝ → ℝ} (hc : ConvexOn ℝ s g)
    {a b : ℝ} (hvB : b ∈ s) (hab : a < b) (h : g b < g a) (L : ℝ) :
    ∃ T : ℝ, ∀ v ∈ s, v ≤ T → L < g v := by
  let k := (g a - g b) / (b - a)
  have hk : 0 < k := div_pos (sub_pos.mpr h) (sub_pos.mpr hab)
  refine ⟨min (a - 1) (a - (L - g a) / k - 1), fun v hv hvt => ?_⟩
  have hv' : v < a := by linarith [(le_min_iff.mp hvt).1]
  have hs : (g a - g v) / (a - v) ≤ -k := by
    rw [show -k = (g b - g a) / (b - a) by unfold k; rw [← neg_div, neg_sub]]
    exact hc.slope_mono_adjacent hv hvB hv' hab
  have h₁ := (div_le_iff₀ (sub_pos.mpr hv')).mp hs
  have h₂ : L - g a < (a - v) * k :=
    (div_lt_iff₀ hk).mp (by linarith [(le_min_iff.mp hvt).2])
  linarith

/-- At sufficiently low gaps the event `y < Y ≤ L` forces the level into
an interval of arbitrarily small length (`eq:py0`). -/
private theorem thin_strip (hC : D.ConvexOnGaps)
    {y a b w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) (ha : a ∈ S) (hb : b ∈ S)
    (hwb : D.theta w b - b ≤ y) (hwa : y < D.theta w a - a)
    (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (T : ℝ) (J : Set ℝ), MeasurableSet J ∧ (𝒰).real J ≤ δ ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ S, v ≤ T → D.theta u v - v ∈ Ioc y L → u ∈ J := by
  let B := {u | u ∈ Ioo (0 : ℝ) 1 ∧ ∃ v ∈ S, y < D.theta u v - v}
  have hwB : w ∈ B := ⟨hw, a, ha, hwa⟩
  have hB : BddBelow B := ⟨0, fun _ hu => hu.1.1.le⟩
  obtain ⟨u, hu, hsmall, huw⟩ : ∃ u ∈ B, u < sInf B + δ ∧ u ≤ w := by
    obtain ⟨u, hu, hu'⟩ := exists_lt_of_csInf_lt (nonempty_of_mem hwB)
      (lt_add_of_pos_right _ hδ)
    rcases le_total u w with h | h
    · exact ⟨u, hu, hu', h⟩
    exact ⟨w, hwB, h.trans_lt hu', le_rfl⟩
  obtain ⟨hu, a', ha', ha''⟩ := hu
  have hb' : D.theta u b - b ≤ y :=
    (sub_le_sub_right (monotoneOn_lowerQuantile (D.kernel b) hu hw huw) b).trans hwb
  have hab : a' < b := by
    rcases lt_trichotomy a' b with h | h | h
    · exact h
    · subst b; exact (ha''.not_ge hb').elim
    · linarith [(hC.monotoneOnGaps u hu b hb a' ha' h).2]
  have hc : ConvexOn ℝ S (fun v => D.theta u v - v) :=
    (hC u hu).1.sub (concaveOn_id (hC u hu).1.1)
  obtain ⟨T, hT⟩ := left_growth hc hb hab (hb'.trans_lt ha'') L
  refine ⟨T, Ioo (u - δ) u, measurableSet_Ioo,
    (level_mass_Ioo (by linarith)).trans (by linarith), ?_⟩
  intro l hl v hv hvT hp
  have hlB : l ∈ B := ⟨hl, v, hv, hp.1⟩
  refine ⟨by linarith [csInf_le hB hlB], lt_of_not_ge fun hul => ?_⟩
  exact (hT v hv hvT).not_ge
    ((sub_le_sub_right (monotoneOn_lowerQuantile (D.kernel v) hu hl hul) v).trans hp.2)

private theorem exists_interval_mass (η : Measure ℝ) [IsProbabilityMeasure η]
    {x r : ℝ} (h : r < η.real (Ioi x)) : ∃ L, r < η.real (Ioc x L) := by
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic] at h
  obtain ⟨L, hL, hL'⟩ := ((eventually_ge_atTop x).and
    ((tendsto_cdf_atTop η).eventually_const_lt (show r + η.real (Iic x) < 1 by linarith))).exists
  rw [cdf_eq_real] at hL'
  refine ⟨L, ?_⟩
  rw [← Iic_sdiff_Iic, measureReal_sdiff (Iic_subset_Iic.mpr hL) measurableSet_Iic]
  linarith

private theorem small_factor (a : ℝ) {b r : ℝ} (hr : 0 ≤ r) (hb : r < b) :
    ∃ δ > 0, (1 + δ / a) * (1 + r / b) < 2 := by
  have hb' := hr.trans_lt hb
  have h : (1 + (0 : ℝ) / a) * (1 + r / b) < 2 := by
    rw [zero_div, add_zero, one_mul]
    linarith [(div_lt_one hb').mpr hb]
  have hc : Continuous (fun d : ℝ => (1 + d / a) * (1 + r / b)) := by fun_prop
  have ht : Tendsto (fun d : ℝ => (1 + d / a) * (1 + r / b)) (𝓝[>] 0)
      (𝓝 ((1 + (0 : ℝ) / a) * (1 + r / b))) := hc.continuousWithinAt
  obtain ⟨d, hd', hd⟩ := ((ht.eventually_lt_const h).and self_mem_nhdsWithin).exists
  exact ⟨d, hd, hd'⟩

/-- Control the left tail of X and the right tail of Y simultaneously.
The strict gain for X leaves room for the small strip error for Y. -/
private theorem one_sided_moments (hC : D.ConvexOnGaps)
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y) :
    ∃ s : ℝ, 0 < s ∧ -s ∈ integrableExpSet id μ ∧ s ∈ integrableExpSet id ν := by
  obtain ⟨x, u, v₀, hu, hv₀, hx, hr⟩ := D.exists_gap_threshold hnμ
  obtain ⟨y, w, a, b, hw, ha, hb, hwb, hwa, hmass⟩ := D.exists_vertical_drop hnν
  obtain ⟨L, hB⟩ := exists_interval_mass μ hr
  obtain ⟨K, hA⟩ := exists_interval_mass ν ((sub_pos.mpr hw.2).trans hmass)
  have hr' := sub_pos.mpr hu.2
  obtain ⟨δ, hδ, hlt⟩ := small_factor (ν.real (Ioc y K)) hr'.le hB
  obtain ⟨T, J, hJ, hlen, hstrip⟩ := thin_strip hC hw ha hb hwb hwa K hδ
  refine exp_integrable_of_gap_weights (L := max L (-y)) (T := min T v₀)
    measurableSet_Ioc measurableSet_Ioc hA (hr'.trans hB) ?_ ?_ hδ.le hr'.le hlt ?_
  · intro z hz
    exact (neg_le.mpr (le_max_right L (-y))).trans hz.1.le
  · exact fun z hz => hz.2.trans (le_max_left ..)
  intro W hm hn hbnd ht
  constructor
  · exact D.weight_bound hm hn hbnd ht Prod.snd measurable_snd measurableSet_Ioc hJ hlen
      (fun l hl v hv hv' => hstrip l hl v hv (le_min_iff.mp hv').1)
  · apply D.weight_bound hm hn hbnd ht Prod.fst measurable_fst measurableSet_Ioc
      measurableSet_Ioo (level_mass_Ioo hu.2.le)
    intro l hl v hv hv' hp
    refine ⟨lt_of_not_ge (fun hlu => ?_), hl.2⟩
    have hvv : D.theta u v ≤ D.theta u v₀ := by
      rcases (le_min_iff.mp hv').2.eq_or_lt with rfl | hvv
      · exact le_rfl
      exact sub_nonneg.mp (hC.monotoneOnGaps u hu v hv v₀ hv₀ hvv).1
    exact (show x < D.theta l v from hp.1).not_ge
      ((monotoneOn_lowerQuantile (D.kernel v) hl hu hlu).trans (hvv.trans hx))

/-- Under microscopic convexity both nondegenerate boundary laws have
exponential moments in a common neighborhood of zero (v7, Lemma 5.4,
`lem:convexity-implies-exponential-moments`). -/
theorem ConvexOnGaps.exponential_moments (hC : D.ConvexOnGaps)
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y) :
    (0 : ℝ) ∈ interior (integrableExpSet id μ ∩ integrableExpSet id ν) := by
  obtain ⟨s, hs, hμ, hν⟩ := one_sided_moments hC hnμ hnν
  obtain ⟨t, ht, hν', hμ'⟩ := one_sided_moments hC.swap hnν hnμ
  rw [interior_inter]
  exact ⟨interior_of_two_exp_moments hs ht hμ hμ', interior_of_two_exp_moments ht hs hν' hν⟩

end LatticeGrowth.ConditionalUpdate
