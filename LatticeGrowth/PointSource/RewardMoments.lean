module

public import LatticeGrowth.Analysis.ConvexExponential
public import LatticeGrowth.Analysis.PolymerConvexity
public import LatticeGrowth.PointSource.Field
import LatticeGrowth.Analysis.GapEvents
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Polymer convexity gives exponential moments of the boundary rewards

Work first with the extended infimum, including its possible mass at minus
infinity. The same strip estimate rules out this mass and then controls
the lower tail of the real reward. Reflection gives the second reward.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology

namespace LatticeGrowth.ConditionalUpdate

/-! ## A geometric bound for the lower tail of an extended infimum -/

section

variable {σ : Measure ℝ} [IsProbabilityMeasure σ] {f : ℝ → EReal}
  {F : ℝ → ℝ} {z q T : ℝ}

/-- Let the lower cutoff go to minus infinity first and then let the upper cutoff
do the same. The remaining atom has mass at most `q` times its own mass. -/
private theorem ae_ne_bot_of_reward_tail (hf : Measurable f) (hF : ∀ t, 0 < F t)
    (hq : q ∈ Ioo (0 : ℝ) 1)
    (htail : ∀ t ≤ T, ∀ s ≤ t, σ.real {u | f u ≤ (s : EReal)} * (F t - F s) ≤
      q * (σ.real {u | f u ≤ ((t + z : ℝ) : EReal)} * F t))
    (hzero : Tendsto F atBot (𝓝 0)) : ∀ᵐ u ∂σ, f u ≠ ⊥ := by
  let B (s : ℝ) := {u | f u ≤ (s : EReal)}
  let δ := σ.real (⋂ s, B s)
  have lim : Tendsto (fun s => σ.real (B s)) atBot (𝓝 δ) := by
    refine (ENNReal.tendsto_toReal (measure_ne_top σ (⋂ s, B s))).comp
      (tendsto_measure_iInter_atBot (s := B) (fun s => ?_) ?_ ⟨0, measure_ne_top σ _⟩)
    · exact (measurableSet_le hf measurable_const).nullMeasurableSet
    · exact fun a b hab _ h => le_trans h (EReal.coe_le_coe_iff.mpr hab)
  have hδ : δ ≤ q * δ := by
    apply ge_of_tendsto ((lim.comp (tendsto_atBot_add_const_right atBot z tendsto_id)).const_mul q)
    filter_upwards [eventually_le_atBot T] with t ht
    have est : δ * (F t - 0) ≤ q * (σ.real (B (t + z)) * F t) :=
      le_of_tendsto (lim.mul (tendsto_const_nhds.sub hzero))
        ((eventually_le_atBot t).mono (htail t ht))
    rw [sub_zero, ← mul_assoc] at est
    exact (mul_le_mul_iff_left₀ (hF t)).mp est
  have hnull : δ = 0 := by
    by_contra hn
    have hp : 0 < δ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    exact (mul_lt_of_lt_one_left hp hq.2).not_ge hδ
  apply ae_iff.mpr
  refine measure_mono_null ?_ ((measureReal_eq_zero_iff (measure_ne_top σ (⋂ s, B s))).mp hnull)
  intro u hu
  have heq : f u = ⊥ := not_ne_iff.mp hu
  exact mem_iInter.mpr fun s => heq.le.trans bot_le

private theorem iterate_tail {G : ℝ → ℝ} {d r t₀ : ℝ}
    (hd : 0 < d) (hr : 0 ≤ r) (h : ∀ t ≤ t₀, G (t - d) ≤ r * G t)
    {t : ℝ} (ht : t ≤ t₀) (n : ℕ) : G (t - n * d) ≤ r ^ n * G t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub, pow_succ', mul_assoc]
    exact (h _ ((sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) hd.le)).trans ht)).trans
      (mul_le_mul_of_nonneg_left ih hr)

/-- Iterating the gap comparison far enough makes the probability of the intervening
strip exceed `q`. This yields a strict contraction of the reward tail. -/
private theorem geometric_of_strip_comparison {A : ℝ → ℝ}
    (ha : ∀ s, 0 ≤ A s) (hF : ∀ t, 0 < F t) (hq : q ∈ Ioo (0 : ℝ) 1)
    (htail : ∀ t ≤ T, ∀ s ≤ t, A s * (F t - F s) ≤ q * (A (t + z) * F t))
    (hz : 0 < z)
    (hdec : ∃ d > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∃ T' : ℝ, ∀ t ≤ T', F (t - d) ≤ r * F t) :
    ∃ D > 0, ∃ p ∈ Ioo (0 : ℝ) 1, ∃ b < (0 : ℝ), ∀ n : ℕ, A (b - n * D) ≤ p ^ n * A b := by
  obtain ⟨d, hd, r, hr, T', h⟩ := hdec
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hq.2) hr.2
  have hq' : q < 1 - r ^ k := by linarith
  have hden := hq.1.trans hq'
  have hkd := mul_nonneg (Nat.cast_nonneg k) hd.le
  let b := min (min T T') (-1)
  have hb : b < 0 := (min_le_right _ _).trans_lt (by norm_num)
  have hD : 0 < z + k * d := add_pos_of_pos_of_nonneg hz hkd
  refine ⟨z + k * d, hD, q / (1 - r ^ k), ⟨div_pos hq.1 hden, (div_lt_one hden).mpr hq'⟩,
    b, hb, iterate_tail hD (div_pos hq.1 hden).le ?_ (le_refl b)⟩
  intro x hx
  let t := x - z
  have ht : t ≤ min T T' := (sub_le_self x hz.le).trans (hx.trans (min_le_left _ _))
  have hstrip : (1 - r ^ k) * F t ≤ F t - F (t - k * d) := by
    rw [sub_mul, one_mul]
    exact sub_le_sub_left (iterate_tail hd hr.1.le h (ht.trans (min_le_right ..)) k) _
  have est := (mul_le_mul_of_nonneg_left hstrip (ha (t - k * d))).trans
    (htail t (ht.trans (min_le_left ..)) _ (sub_le_self t hkd))
  rw [← mul_assoc, ← mul_assoc, show t + z = x from sub_add_cancel _ _] at est
  rw [div_mul_eq_mul_div, le_div_iff₀ hden, ← sub_sub]
  exact (mul_le_mul_iff_left₀ (hF t)).mp est

/-- Bound the exponential on each strip of width `D` by its value at the
left endpoint. The bounds on the integrals form a summable geometric series. -/
private theorem integrable_exp_neg_of_geometric (hf : Measurable f)
    {D p b C : ℝ} (hD : 0 < D) (hp : p ∈ Ioo (0 : ℝ) 1) (hb : b < 0)
    (htail : ∀ n : ℕ, σ.real {u | f u ≤ ((b - n * D : ℝ) : EReal)} ≤ p ^ n * C) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun u => Real.exp (-c * (f u).toReal)) σ := by
  have hc0 : Tendsto (fun c : ℝ => exp (c * D) * p) (𝓝[>] 0) (𝓝 p) := by
    have hc : Continuous (fun c : ℝ => exp (c * D) * p) := by fun_prop
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using hc.tendsto 0
  obtain ⟨c, hc, hcp⟩ :=
    ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin).and
      (hc0.eventually_lt_const hp.2)).exists
  let g (u : ℝ) := exp (-c * (f u).toReal)
  have hg : Measurable g := (hf.ereal_toReal.const_mul _).exp
  have hbnd (t u : ℝ) (hu : t ≤ (f u).toReal) : ‖g u‖ ≤ exp (-c * t) := by
    rw [norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu (neg_nonpos.mpr hc.le))
  have hi (t : ℝ) : IntegrableOn g {u | t ≤ (f u).toReal} σ := by
    refine IntegrableOn.of_bound (measure_lt_top _ _) hg.aestronglyMeasurable (exp (-c * t)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_le measurable_const hf.ereal_toReal)] with u hu
    exact hbnd t u hu
  let S (n : ℕ) := {u | b - (n + 1 : ℝ) * D ≤ (f u).toReal ∧ (f u).toReal ≤ b - n * D}
  have mass (n : ℕ) : σ.real (S n) ≤ p ^ n * C := by
    refine (measureReal_mono ?_).trans (htail n)
    intro u hu
    have htop : f u ≠ ⊤ := by
      have hlu := hu.2.trans_lt ((sub_le_self b (mul_nonneg (Nat.cast_nonneg n) hD.le)).trans_lt hb)
      exact fun he => by simp [he] at hlu
    exact (EReal.le_coe_toReal htop).trans (EReal.coe_le_coe_iff.mpr hu.2)
  have hsum : Summable (fun n : ℕ => ∫ u in S n, ‖g u‖ ∂σ) := by
    have hgeom := summable_geometric_of_lt_one (mul_pos (exp_pos _) hp.1).le hcp
    refine Summable.of_norm_bounded (hgeom.mul_left (exp (-c * (b - D)) * C)) ?_
    intro n
    calc
      _ ≤ exp (-c * (b - (n + 1 : ℝ) * D)) * σ.real (S n) :=
        norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun u hu => by
          rw [norm_norm]
          exact hbnd _ _ hu.1
      _ ≤ exp (-c * (b - (n + 1 : ℝ) * D)) * (p ^ n * C) :=
        mul_le_mul_of_nonneg_left (mass n) (exp_pos _).le
      _ = exp (-c * (b - D)) * C * (exp (c * D) * p) ^ n := by
        rw [show -c * (b - (n + 1 : ℝ) * D) = -c * (b - D) + n * (c * D) by ring,
          exp_add, exp_nat_mul, mul_pow]
        ring
  have hS : IntegrableOn g (⋃ n, S n) σ :=
    integrableOn_iUnion_of_summable_integral_norm
      (fun n => (hi _).mono_set (fun _ hu => hu.1)) hsum
  refine ⟨c, hc, integrableOn_univ.mp (((hi b).union hS).mono_set ?_)⟩
  intro u _
  rcases le_total b (f u).toReal with h | h
  · exact Or.inl h
  right
  let y := (b - (f u).toReal) / D
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr h) hD.le
  refine mem_iUnion.mpr ⟨⌊y⌋₊, ?_, ?_⟩
  · linarith [(div_lt_iff₀ hD).mp (Nat.lt_floor_add_one y)]
  · linarith [(le_div_iff₀ hD).mp (Nat.floor_le hy)]

/-- The strip comparison of `lem:pc-implies-bi` and geometric decay of the gap
tail imply a finite negative exponential moment for the reward. -/
private theorem integrable_exp_neg_of_reward_tail (hf : Measurable f) (hF : ∀ t, 0 < F t)
    (hq : q ∈ Ioo (0 : ℝ) 1)
    (htail : ∀ t ≤ T, ∀ s ≤ t, σ.real {u | f u ≤ (s : EReal)} * (F t - F s) ≤
      q * (σ.real {u | f u ≤ ((t + z : ℝ) : EReal)} * F t))
    (hz : 0 < z)
    (hdec : ∃ d > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∃ T' : ℝ, ∀ t ≤ T', F (t - d) ≤ r * F t) :
    ∃ c : ℝ, 0 < c ∧ Integrable (fun u => Real.exp (-c * (f u).toReal)) σ := by
  obtain ⟨D, hD, p, hp, b, hb, h⟩ :=
    geometric_of_strip_comparison (A := fun s => σ.real {u | f u ≤ (s : EReal)})
      (fun _ => measureReal_nonneg) hF hq htail hz hdec
  exact integrable_exp_neg_of_geometric hf hD hp hb h

end

/-! ## The pointwise polymer bound and a finite lower bound at one level -/

local notation "𝒰" => (volume.restrict (Ioo (0 : ℝ) 1))
local instance : IsProbabilityMeasure 𝒰 := ⟨by simp [Real.volume_Ioo]⟩

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ConditionalUpdate μ ν} {γ : ℝ}

local notation "S" => gapSet μ.support ν.support

/-- A pointwise form of `eq:bi-local`, prior to taking either boundary
infimum. The two comparison gaps may be chosen independently. -/
private def ExpEnvelope (D : ConditionalUpdate μ ν) (γ : ℝ) : Prop :=
  ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ gapSet μ.support ν.support, ∀ w ∈ gapSet μ.support ν.support,
    ∀ z ∈ gapSet μ.support ν.support,
      exp (γ * D.theta u v) ≤ exp (γ * D.theta u w) + exp (γ * (v + (D.theta u z - z)))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- On the exponentiated domain, the secant on `[w,v]` is bounded above by
the one on `[v,z]`. Monotonicity of the second output bounds this last slope
by `exp (γ * (θ_u(z) - z))`. -/
private theorem PolymerConvexWith.expEnvelope (hPC : D.PolymerConvexWith γ) : D.ExpEnvelope γ := by
  intro u hu v hv w hw z hz
  have hγ := hPC.pos
  have hM := hPC.monotoneOnGaps u hu
  rcases le_or_gt v w with hvw | hwv
  · have h : D.theta u v ≤ D.theta u w := by
      rcases hvw.eq_or_lt with rfl | hvw
      · exact le_rfl
      exact sub_nonneg.mp (hM v hv w hw hvw).1
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hγ.le)).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  rcases le_or_gt z v with hzv | hvz
  · have h : D.theta u v ≤ v + (D.theta u z - z) := by
      rcases hzv.eq_or_lt with rfl | hzv
      · exact le_of_eq (by ring)
      linarith [(hM z hz v hv hzv).2]
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hγ.le)).trans
      (le_add_of_nonneg_left (exp_pos _).le)
  have hwv' := exp_lt_exp.mpr (mul_lt_mul_of_pos_left hwv hγ)
  have hvz' := exp_lt_exp.mpr (mul_lt_mul_of_pos_left hvz hγ)
  have hsec := (hPC.2.2 u hu).1.slope_mono_adjacent ⟨w, hw, rfl⟩ ⟨z, hz, rfl⟩ hwv' hvz'
  simp only [D.polymerPhi_exp hγ.ne'] at hsec
  let k := exp (γ * (D.theta u z - z))
  have hk (x : ℝ) : k * exp (γ * x) = exp (γ * (x + (D.theta u z - z))) := by
    rw [← exp_add, ← mul_add, add_comm]
  have hkv : k * exp (γ * v) ≤ exp (γ * D.theta u v) := by
    rw [hk]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [(hM v hv z hz hvz).2]) hγ.le)
  have hkz : k * exp (γ * z) = exp (γ * D.theta u z) := by
    rw [hk, show z + (D.theta u z - z) = D.theta u z by ring]
  have hs : (exp (γ * D.theta u z) - exp (γ * D.theta u v)) /
      (exp (γ * z) - exp (γ * v)) ≤ k := by
    rw [div_le_iff₀ (sub_pos.mpr hvz'), mul_sub, hkz]
    exact sub_le_sub_left hkv _
  have h := (div_le_iff₀ (sub_pos.mpr hwv')).mp (hsec.trans hs)
  rw [← hk]
  exact sub_le_iff_le_add'.mp (h.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (exp_pos _).le) (exp_pos _).le))

private theorem ExpEnvelope.swap (h : D.ExpEnvelope γ) : D.swap.ExpEnvelope γ := by
  intro u hu v hv w hw z hz
  simp only [D.swap_theta hu]
  have hv' := h u hu (-v) (gapSet_swap hv) (-z) (gapSet_swap hz) (-w) (gapSet_swap hw)
  have hmul := mul_le_mul_of_nonneg_right hv' (exp_pos (γ * v)).le
  rw [add_mul, ← exp_add, ← exp_add, ← exp_add, add_comm (exp _) (exp _)] at hmul
  convert! hmul using 1
  · ring_nf
  · ring_nf

/-- At a level with two distinct vertical values, the strict difference of
their exponentials yields a uniform lower bound for the horizontal values. -/
private theorem ExpEnvelope.exists_floor (hen : D.ExpEnvelope γ) (hγ : 0 < γ)
    (hnν : ∀ x : ℝ, ν ≠ Measure.dirac x) :
    ∃ u₀ c : ℝ, u₀ ∈ Ioo (0 : ℝ) 1 ∧ ∀ v ∈ S, c ≤ D.theta u₀ v := by
  obtain ⟨y, u, a, b, hu, ha, hb, hby, hya, -⟩ := D.exists_vertical_drop hnν
  have hp : 0 < exp (γ * D.theta u a) - exp (γ * (a + (D.theta u b - b))) :=
    sub_pos.mpr (exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) hγ))
  refine ⟨u, log (exp (γ * D.theta u a) - exp (γ * (a + (D.theta u b - b)))) / γ, hu, ?_⟩
  intro v hv
  rw [div_le_iff₀' hγ, log_le_iff_le_exp hp, sub_le_iff_le_add]
  exact hen u hu a ha v hv b hb

/-- If the horizontal infimum is below the gap, the level is below `u₀`.
A gap approximating the infimum and one fixed comparison gap then give a
uniform upper bound on the vertical increment (`eq:bi-local`). -/
private theorem ExpEnvelope.exists_reward_cut (hen : D.ExpEnvelope γ) (hγ : 0 < γ) {u₀ c : ℝ}
    (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) (hc : ∀ v ∈ S, c ≤ D.theta u₀ v) :
    ∃ y : ℝ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ S,
      v < c → D.rewardA_ereal u ≤ (v : EReal) → D.theta u v - v ≤ y := by
  obtain ⟨z, hz⟩ := (show ∀ᵐ v ∂gapLaw μ ν, v ∈ S from gapSet_mem_ae_gapLaw μ ν).exists
  refine ⟨log (exp γ + exp (γ * (D.theta u₀ z - z))) / γ, ?_⟩
  intro u hu v hv hvc hr
  have hnear : ∃ w ∈ S, D.theta u w < min c (v + 1) := by
    by_contra! h
    have hl : (↑(min c (v + 1)) : EReal) ≤ D.rewardA_ereal u :=
      le_iInf₂ fun w hw => EReal.coe_le_coe_iff.mpr (h w hw)
    exact (lt_min hvc (lt_add_one v)).not_ge (EReal.coe_le_coe_iff.mp (hl.trans hr))
  obtain ⟨w, hw, hwc⟩ := hnear
  have huu : u < u₀ := by
    by_contra! hu'
    have hmono : D.theta u₀ w ≤ D.theta u w := monotoneOn_lowerQuantile (D.kernel w) hu₀ hu hu'
    exact (lt_min_iff.mp hwc).1.not_ge ((hc w hw).trans hmono)
  have hz' : D.theta u z ≤ D.theta u₀ z := monotoneOn_lowerQuantile (D.kernel z) hu hu₀ huu.le
  rw [le_div_iff₀' hγ, le_log_iff_exp_le (add_pos (exp_pos _) (exp_pos _)),
    mul_sub, exp_sub, div_le_iff₀ (exp_pos _), add_mul, ← exp_add, ← exp_add]
  refine (hen u hu v hv w hw z hz).trans (add_le_add (exp_le_exp.mpr ?_) (exp_le_exp.mpr ?_))
  · linarith only [mul_lt_mul_of_pos_left (lt_min_iff.mp hwc).2 hγ]
  · rw [add_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (sub_le_sub_right hz' _) _) hγ.le

/-! ## Lower tails of the gap and the vertical increment -/

/-- The probability ratio of two nested vertical rays cannot increase upon
conditioning on a lower gap tail. The comparison in `lem:pc-implies-bi` follows
by using the same horizontal cutoff on both sides of the vertical split. -/
private theorem gap_left_tail_ratio (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {y z : ℝ} (hy : 0 < ν.real (Iic y)) (hz : ν.real (Iic y) < ν.real (Iic z)) (t : ℝ) :
    (μ.prod ν).real {p | p.1 - p.2 ≤ t ∧ p.2 ≤ y} ≤
      ν.real (Iic y) / ν.real (Iic z) * (μ.prod ν).real {p | p.1 - p.2 ≤ t ∧ p.2 ≤ z} := by
  let E (w : ℝ) := {p : ℝ × ℝ | p.1 - p.2 ≤ t ∧ p.2 ≤ w}
  have hyz : y ≤ z := le_of_not_gt fun h =>
    hz.not_ge (measureReal_mono (Iic_subset_Iic.mpr h.le))
  have small : (μ.prod ν).real (E y) ≤ μ.real (Iic (t + y)) * ν.real (Iic y) := by
    rw [← measureReal_prod_prod]
    refine measureReal_mono fun p hp => ⟨?_, hp.2⟩
    exact (sub_le_iff_le_add.mp hp.1).trans (add_le_add_right hp.2 _)
  have strip : μ.real (Iic (t + y)) * (ν.real (Iic z) - ν.real (Iic y)) ≤
      (μ.prod ν).real (E z) - (μ.prod ν).real (E y) := by
    have hm : MeasurableSet (E y) :=
      (measurableSet_le (measurable_fst.sub measurable_snd) measurable_const).inter
        (measurableSet_le measurable_snd measurable_const)
    have hsub : E y ⊆ E z := fun _ h => ⟨h.1, h.2.trans hyz⟩
    rw [← measureReal_sdiff (Iic_subset_Iic.mpr hyz) measurableSet_Iic, Iic_sdiff_Iic,
      ← measureReal_prod_prod, ← measureReal_sdiff hsub hm]
    refine measureReal_mono fun p hp => ⟨⟨?_, hp.2.2⟩, fun h => hp.2.1.not_ge h.2⟩
    exact sub_le_iff_le_add.mpr (hp.1.trans (add_le_add_right hp.2.1.le _))
  change (μ.prod ν).real (E y) ≤ ν.real (Iic y) / ν.real (Iic z) * (μ.prod ν).real (E z)
  rw [div_mul_eq_mul_div, le_div_iff₀ (hy.trans hz)]
  linarith only [mul_le_mul_of_nonneg_right small (sub_nonneg.mpr hz.le),
    mul_le_mul_of_nonneg_left strip hy.le]

omit [IsProbabilityMeasure ν] in
private theorem exists_gap_decay_cutoff {x u : ℝ} (D : ConditionalUpdate μ ν)
    (hx : 1 - u < μ.real (Ioi x)) :
    ∃ L > 0, 1 - u < (𝒰).real {w | -L ≤ D.rewardA w} * μ.real (Ioc x L) := by
  let A (L : ℝ) := {w | -L ≤ D.rewardA w}
  have ha : Monotone A := fun _ _ hab _ h => (neg_le_neg hab).trans h
  have ha' : ⋃ L, A L = univ := eq_univ_of_forall fun w =>
    mem_iUnion.mpr ⟨-D.rewardA w, by simp [A]⟩
  have h1 : Tendsto (fun L => (𝒰).real (A L)) atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal (measure_ne_top 𝒰 _)).comp
      (tendsto_measure_iUnion_atTop (μ := 𝒰) ha)
    rw [ha', measure_univ, ENNReal.toReal_one] at h
    exact h
  have hb : Monotone (Ioc x) := fun _ _ hab => Ioc_subset_Ioc le_rfl hab
  have hb' : (⋃ L, Ioc x L) = Ioi x := by
    ext y
    exact ⟨fun h => by obtain ⟨_, hy⟩ := mem_iUnion.mp h; exact hy.1,
      fun h => mem_iUnion.mpr ⟨y, h, le_rfl⟩⟩
  have h2 : Tendsto (fun L => μ.real (Ioc x L)) atTop (𝓝 (μ.real (Ioi x))) := by
    have h := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop (μ := μ) hb)
    rw [hb'] at h
    exact h
  exact ((eventually_gt_atTop 0).and
    ((h1.mul h2).eventually_const_lt (by rwa [one_mul]))).exists

/-- Almost sure finiteness of the first reward and strict attenuation of the
horizontal upper tail force geometric decay of the lower gap tail
(`eq:bi-rho-tail` in `lem:pc-implies-bi`). -/
private theorem gap_decay_of_reward_finite (hM : D.MonotoneOnGaps)
    (hfin : ∀ᵐ u ∂𝒰, D.rewardA_ereal u ≠ ⊥)
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) :
    ∃ d > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∃ T' : ℝ, ∀ t ≤ T',
      (gapLaw μ ν).real (Iic (t - d)) ≤ r * (gapLaw μ ν).real (Iic t) := by
  obtain ⟨x, u, v, hu, hv, hθ, hx⟩ := D.exists_gap_threshold hnμ
  obtain ⟨L, hL, hlarge⟩ := exists_gap_decay_cutoff D hx
  let A := {w | -L ≤ D.rewardA w ∧ D.rewardA_ereal w ≠ ⊥}
  have hmass : (𝒰).real A = (𝒰).real {w | -L ≤ D.rewardA w} := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hfin] with w hw
    exact propext (and_iff_left hw)
  let p := (𝒰).real A * μ.real (Ioc x L)
  have hp : 1 - u < p := by simpa only [p, hmass] using hlarge
  have hu' := sub_pos.mpr hu.2
  have hp' := hu'.trans hp
  refine ⟨2 * L, by linarith, (1 - u) / p, ⟨div_pos hu' hp', (div_lt_one hp').mpr hp⟩, v, ?_⟩
  intro t ht
  -- A sufficiently negative gap together with a moderate reward forces a large Y.
  have lower : (𝒰).real A * (gapLaw μ ν).real (Iic (t - 2 * L)) ≤ ν.real (Ici (L - t)) := by
    have h := D.rect_le_pair_event (A := A) (B := Iic (t - 2 * L))
      (E := univ ×ˢ Ici (L - t)) (MeasurableSet.univ.prod measurableSet_Ici) (by
        intro w _ b hb hw hbt
        refine ⟨mem_univ _, ?_⟩
        change L - t ≤ D.theta w b - b
        have hlo : -L ≤ D.theta w b :=
          hw.1.trans (D.rewardA_le_theta hw.2 (D.rewardA_ereal_ne_top w) hb)
        linarith [show b ≤ t - 2 * L from hbt])
    rw [measureReal_prod_prod, show μ.real univ = 1 by simp [Measure.real_def], one_mul] at h
    exact h
  -- Independence pairs this Y with x < X ≤ L, which forces the level above u.
  have upper : μ.real (Ioc x L) * ν.real (Ici (L - t)) ≤
      (1 - u) * (gapLaw μ ν).real (Iic t) := by
    rw [← measureReal_prod_prod]
    refine (D.pair_event_le_rect (A := Ioo u 1) (B := Iic t)
      (measurableSet_Ioc.prod measurableSet_Ici) ?_).trans
      (mul_le_mul_of_nonneg_right (level_mass_Ioo hu.2.le) measureReal_nonneg)
    intro w hw b hb he
    have hb' : b ≤ t := by
      have h₁ : D.theta w b ≤ L := he.1.2
      have h₂ : L - t ≤ D.theta w b - b := he.2
      linarith
    refine ⟨⟨lt_of_not_ge ?_, hw.2⟩, hb'⟩
    intro hwu
    have h₁ : D.theta w b ≤ D.theta u b := monotoneOn_lowerQuantile (D.kernel b) hw hu hwu
    have h₂ : D.theta u b ≤ D.theta u v := by
      rcases (hb'.trans ht).eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact sub_nonneg.mp (hM u hu b hb v hv hlt).1
    exact (show x < D.theta w b from he.1.1).not_ge (h₁.trans (h₂.trans hθ))
  rw [div_mul_eq_mul_div, le_div_iff₀ hp']
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left lower
    (measureReal_nonneg (μ := μ) (s := Ioc x L))).trans upper)
  unfold p
  exact le_of_eq (by ring)

/-! ## The two reward laws -/

/-- A level with a uniform lower bound for X and arbitrarily low gaps
give positive probability to every upper tail of Y. -/
private theorem vertical_tail_pos {u₀ c : ℝ} (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1)
    (hc : ∀ v ∈ S, c ≤ D.theta u₀ v)
    (hF : ∀ t, 0 < (gapLaw μ ν).real (Iic t)) (y : ℝ) :
    0 < ν.real (Ioi y) := by
  have hU : 0 < (𝒰).real (Ioo u₀ 1) := by
    rw [measureReal_restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo hu₀.1.le le_rfl), volume_real_Ioo]
    exact lt_max_of_lt_left (sub_pos.mpr hu₀.2)
  have he := D.rect_le_pair_event (A := Ioo u₀ 1) (B := Iic (c - y - 1))
    (E := univ ×ˢ Ioi y) (MeasurableSet.univ.prod measurableSet_Ioi) (by
      intro u hu v hv hlu hv'
      have hmono : D.theta u₀ v ≤ D.theta u v :=
        monotoneOn_lowerQuantile (D.kernel v) hu₀ hu hlu.1.le
      exact ⟨mem_univ _, show y < D.theta u v - v by
        linarith [hc v hv, show v ≤ c - y - 1 from hv']⟩)
  rw [measureReal_prod_prod, probReal_univ, one_mul] at he
  exact (mul_pos hU (hF _)).trans_le he

/-- The strip version of `eq:bi-tail` avoids division by a gap probability.
The first inclusion uses the polymer envelope, and the last uses `𝔞_U ≤ X`. -/
private theorem reward_strip {c y z : ℝ}
    (hy : 0 < ν.real (Iic y)) (hz : ν.real (Iic y) < ν.real (Iic z))
    (hcut : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ S, v < c →
      D.rewardA_ereal u ≤ (v : EReal) → D.theta u v - v ≤ y)
    (t : ℝ) (ht : t ≤ c - 1) (s : ℝ) (hs : s ≤ t) :
    (𝒰).real {u | D.rewardA_ereal u ≤ (s : EReal)} *
        ((gapLaw μ ν).real (Iic t) - (gapLaw μ ν).real (Iic s)) ≤
      ν.real (Iic y) / ν.real (Iic z) *
        ((𝒰).real {u | D.rewardA_ereal u ≤ ((t + z : ℝ) : EReal)} *
          (gapLaw μ ν).real (Iic t)) := by
  have hm (r : ℝ) : MeasurableSet {p : ℝ × ℝ | p.1 - p.2 ≤ t ∧ p.2 ≤ r} :=
    (measurableSet_le (measurable_fst.sub measurable_snd) measurable_const).inter
      (measurableSet_le measurable_snd measurable_const)
  rw [← measureReal_sdiff (Iic_subset_Iic.mpr hs) measurableSet_Iic, Iic_sdiff_Iic]
  refine (D.rect_le_pair_event (hm y) ?_).trans ((gap_left_tail_ratio μ ν hy hz t).trans
    (mul_le_mul_of_nonneg_left (D.pair_event_le_rect (hm z) ?_)
      (div_nonneg hy.le (hy.trans hz).le)))
  · intro u hu v hv ha hv'
    have hle : D.rewardA_ereal u ≤ (v : EReal) := ha.trans (EReal.coe_le_coe_iff.mpr hv'.1.le)
    exact ⟨by simpa only [pair, localPair_gap] using hv'.2,
      hcut u hu v hv (hv'.2.trans_lt (by linarith)) hle⟩
  · intro u _ v hv hp
    have hvt : v ≤ t := by simpa only [pair, localPair_gap] using hp.1
    have hvz : D.theta u v - v ≤ z := hp.2
    have hle : D.rewardA_ereal u ≤ (D.theta u v : EReal) :=
      iInf₂_le (f := fun w (_ : w ∈ S) => (D.theta u w : EReal)) v hv
    exact ⟨hle.trans (EReal.coe_le_coe_iff.mpr (by linarith)), hvt⟩

/-- A missing lower gap tail gives a deterministic lower bound on the
entire horizontal support, hence also on every admissible reward. -/
private theorem bounded_reward (D : ConditionalUpdate μ ν) (hM : D.MonotoneOnGaps)
    {t : ℝ} (ht : ¬ 0 < (gapLaw μ ν).real (Iic t)) :
    (∀ᵐ u ∂𝒰, D.rewardA_ereal u ≠ ⊥) ∧ -1 ∈ integrableExpSet D.rewardA 𝒰 := by
  obtain ⟨y,hy⟩ := Measure.nonempty_support (NeZero.ne ν)
  have hlo : ∀ᵐ u ∂𝒰, ((t + y : ℝ) : EReal) ≤ D.rewardA_ereal u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    refine le_iInf₂ fun v hv => EReal.coe_le_coe_iff.mpr (le_of_not_gt fun h => ?_)
    have hx : D.theta u v ∈ μ.support := (D.pair_mem_supports hu hv).1
    have hg : D.theta u v - y ∈ S := by
      rw [gapSet_eq_image_sub]
      exact ⟨(D.theta u v,y), ⟨hx,hy⟩, rfl⟩
    have hs := gapSet_subset_support_gapLaw μ ν hg
    exact ht (ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hs _
      (Iic_mem_nhds (sub_lt_iff_lt_add.mpr h))).ne' (measure_ne_top _ _))
  have hfin : ∀ᵐ u ∂𝒰, D.rewardA_ereal u ≠ ⊥ :=
    hlo.mono fun _ h => ((EReal.bot_lt_coe _).trans_le h).ne'
  refine ⟨hfin, ?_⟩
  change Integrable (fun u => exp (-1 * D.rewardA u)) 𝒰
  refine (integrable_const (exp (-(t + y)))).mono'
    (measurable_exp.comp (measurable_const.mul (D.measurable_rewardA hM))).aestronglyMeasurable ?_
  filter_upwards [hlo, hfin] with u hu hbot
  rw [← D.coe_rewardA hbot (D.rewardA_ereal_ne_top u), EReal.coe_le_coe_iff] at hu
  rw [Real.norm_of_nonneg (exp_pos _).le, neg_one_mul]
  exact exp_le_exp.mpr (neg_le_neg hu)

/-- First exclude mass at minus infinity. Only then can we use the
real reward to prove contraction of the lower gap tail. -/
private theorem negative_reward_moment (hM : D.MonotoneOnGaps)
    (hen : D.ExpEnvelope γ) (hγ : 0 < γ)
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y) :
    (∀ᵐ u ∂𝒰, D.rewardA_ereal u ≠ ⊥) ∧
      ∃ s : ℝ, 0 < s ∧ -s ∈ integrableExpSet D.rewardA 𝒰 := by
  let F (t : ℝ) := (gapLaw μ ν).real (Iic t)
  by_cases hF : ∀ t, 0 < F t
  · obtain ⟨w, c, hw, hc⟩ := hen.exists_floor hγ hnν
    obtain ⟨y₀, hcut⟩ := hen.exists_reward_cut hγ hw hc
    obtain ⟨y, hyy, hy⟩ := ((eventually_ge_atTop y₀).and
      ((tendsto_cdf_atTop ν).eventually_const_lt zero_lt_one)).exists
    rw [cdf_eq_real] at hy
    have hy' := vertical_tail_pos hw hc hF y
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic] at hy'
    obtain ⟨z, hz, hz'⟩ := ((eventually_gt_atTop 0).and
      ((tendsto_cdf_atTop ν).eventually_const_lt (sub_pos.mp hy'))).exists
    rw [cdf_eq_real] at hz'
    have hq : ν.real (Iic y) / ν.real (Iic z) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hy (hy.trans hz'), (div_lt_one (hy.trans hz')).mpr hz'⟩
    have htail := reward_strip (D := D) (c := c) hy hz'
      (fun u hu v hv hvc hr => (hcut u hu v hv hvc hr).trans hyy)
    have hlim : Tendsto F atBot (𝓝 0) := by
      simpa only [F, cdf_eq_real] using
        (show Tendsto (fun t => cdf (gapLaw μ ν) t) atBot (𝓝 0) from tendsto_cdf_atBot _)
    have hm := D.measurable_rewardA_ereal hM
    have hfin := ae_ne_bot_of_reward_tail hm hF hq htail hlim
    have hdec := gap_decay_of_reward_finite hM hfin hnμ
    exact ⟨hfin, integrable_exp_neg_of_reward_tail hm hF hq htail hz hdec⟩
  obtain ⟨t, ht⟩ := not_forall.mp hF
  obtain ⟨hfin, hm⟩ := bounded_reward D hM ht
  exact ⟨hfin, 1, zero_lt_one, hm⟩

/-- The upper tail is inherited from X on the product space of independent
uniform levels and gaps. -/
private theorem positive_reward_moment (hM : D.MonotoneOnGaps)
    (hfin : ∀ᵐ u ∂𝒰, D.rewardA_ereal u ≠ ⊥)
    {s : ℝ} (hs : 0 < s) (hm : s ∈ integrableExpSet id μ) :
    s ∈ integrableExpSet D.rewardA 𝒰 := by
  have hw : Integrable (fun x => exp (s * x)) μ := hm
  have hp : MeasurePreserving D.pair ((𝒰).prod (gapLaw μ ν)) (μ.prod ν) :=
    ⟨D.measurable_pair, D.map_pair⟩
  have hi := hp.integrable_comp_of_integrable (hw.comp_fst ν)
  have he : Measurable (fun u => exp (s * D.rewardA u)) :=
    measurable_exp.comp (measurable_const.mul (D.measurable_rewardA hM))
  have hf : MeasurePreserving Prod.fst ((𝒰).prod (gapLaw μ ν)) 𝒰 := measurePreserving_fst
  refine (hf.integrable_comp he.aestronglyMeasurable).mp
    (hi.mono' (he.comp measurable_fst).aestronglyMeasurable ?_)
  filter_upwards [hf.quasiMeasurePreserving.ae hfin,
    Measure.quasiMeasurePreserving_snd.ae (gapSet_mem_ae_gapLaw μ ν)] with p hu hv
  change ‖exp (s * D.rewardA p.1)‖ ≤ exp (s * D.theta p.1 p.2)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (D.rewardA_le_theta hu (D.rewardA_ereal_ne_top _) hv) hs.le)

private theorem horizontal_reward_moments (hC : D.ConvexOnGaps)
    (hen : D.ExpEnvelope γ) (hγ : 0 < γ)
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y)
    (hμ : 0 ∈ interior (integrableExpSet id μ)) :
    (∀ᵐ u ∂𝒰, D.rewardA_ereal u ≠ ⊥ ∧ D.rewardA_ereal u ≠ ⊤) ∧
      0 ∈ interior (integrableExpSet D.rewardA 𝒰) := by
  have hM := hC.monotoneOnGaps
  obtain ⟨hfin, t, ht, ht'⟩ := negative_reward_moment hM hen hγ hnμ hnν
  have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ integrableExpSet id μ :=
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hμ)
  obtain ⟨s, hs', hs0⟩ := (hs.and self_mem_nhdsWithin).exists
  exact ⟨hfin.mono (fun u hu => ⟨hu, D.rewardA_ereal_ne_top u⟩),
    interior_of_two_exp_moments ht hs0 ht' (positive_reward_moment hM hfin hs0 hs')⟩

private theorem swap_reward (D : ConditionalUpdate μ ν) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : D.swap.rewardA_ereal u = D.rewardB_ereal u := by
  apply le_antisymm
  · refine le_iInf₂ fun v hv => ?_
    have h : D.swap.rewardA_ereal u ≤ (D.swap.theta u (-v) : EReal) :=
      iInf₂_le (f := fun w (_ : w ∈ gapSet ν.support μ.support) =>
        (D.swap.theta u w : EReal)) (-v) (gapSet_swap hv)
    simpa only [D.swap_theta hu, neg_neg, sub_eq_add_neg] using h
  · refine le_iInf₂ fun v hv => ?_
    have h : D.rewardB_ereal u ≤ ((D.theta u (-v) - -v : ℝ) : EReal) :=
      iInf₂_le (f := fun w (_ : w ∈ S) => ((D.theta u w - w : ℝ) : EReal))
        (-v) (gapSet_swap hv)
    simpa only [D.swap_theta hu, sub_neg_eq_add] using h

/-- Under polymer convexity both extended boundary infima are almost
surely finite, and both rewards have exponential moments in a common
neighborhood of zero. In particular BI holds (v7, Lemma 11.5,
`lem:pc-implies-bi`). -/
theorem PolymerConvexOnGaps.reward_exponential_moments (hPC : D.PolymerConvexOnGaps)
    (hnμ : ∀ x : ℝ, μ ≠ Measure.dirac x) (hnν : ∀ y : ℝ, ν ≠ Measure.dirac y) :
    (0 : ℝ) ∈ interior (integrableExpSet D.rewardA 𝒰 ∩ integrableExpSet D.rewardB 𝒰) ∧
      D.BoundaryIntegrable := by
  have hC := hPC.convexOnGaps
  have hdom := hC.exponential_moments hnμ hnν
  rw [interior_inter] at hdom
  obtain ⟨γ, hγ⟩ := hPC
  obtain ⟨hfa, ha⟩ := horizontal_reward_moments hC hγ.expEnvelope hγ.pos hnμ hnν hdom.1
  obtain ⟨hfb, hb⟩ := horizontal_reward_moments hC.swap hγ.expEnvelope.swap hγ.pos hnν hnμ hdom.2
  have he : D.swap.rewardA_ereal =ᵐ[𝒰] D.rewardB_ereal :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hu => D.swap_reward hu
  have heq : integrableExpSet D.swap.rewardA 𝒰 = integrableExpSet D.rewardB 𝒰 := by
    ext t
    apply integrable_congr
    filter_upwards [he] with u hu
    exact congrArg (fun x : EReal => exp (t * x.toReal)) hu
  rw [heq] at hb
  rw [interior_inter]
  refine ⟨⟨ha, hb⟩, hfa, ?_, memLp_of_mem_interior_integrableExpSet ha 2,
    memLp_of_mem_interior_integrableExpSet hb 2⟩
  filter_upwards [he, hfb] with u hu h
  rwa [← hu]

end LatticeGrowth.ConditionalUpdate
