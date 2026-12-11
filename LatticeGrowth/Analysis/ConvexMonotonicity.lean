module

public import LatticeGrowth.Analysis.ConvexTail
public import LatticeGrowth.Model.RegularVersion
public import Mathlib.Analysis.Convex.Slope

/-! # Microscopic convexity implies monotonicity on all attainable gaps -/

public section

open Set MeasureTheory

namespace LatticeGrowth.ConditionalUpdate

variable {μ ν : Measure ℝ} {D : ConditionalUpdate μ ν}

/-- Assumption C of the manuscript. Convexity on the full attainable gap set
includes the requirement that this set be an interval. -/
@[expose] def ConvexOnGaps (D : ConditionalUpdate μ ν) : Prop :=
  ∀ u ∈ Ioo (0 : ℝ) 1, ConvexOn ℝ (gapSet μ.support ν.support) (D.theta u) ∧
    ContinuousOn (D.theta u) (gapSet μ.support ν.support)

/-- A rising secant forces linear growth to the right. Recombining two
supported outputs gives a new attainable point at least one secant rise
farther to the right. Thus the growth contradicts a bounded value in each
nonempty right tail, even if the original set might be bounded. -/
private theorem antitoneOn_of_tail {S : Set ℝ} {f : ℝ → ℝ} (hc : ConvexOn ℝ S f)
    (hrecombine : ∀ a ∈ S, ∀ v ∈ S, v + f v - f a ∈ S)
    (htail : ∃ c : ℝ, ∀ t : ℝ, (∃ v ∈ S, t < v) → ∃ v ∈ S, t < v ∧ f v ≤ c) :
    AntitoneOn f S := by
  intro a ha b hb hab
  by_contra! hrise
  have hab' : a < b := hab.lt_of_ne (fun h => hrise.ne (congrArg f h))
  let d := f b - f a
  let k := d / (b - a)
  have hd : 0 < d := sub_pos.mpr hrise
  have hk : 0 < k := div_pos hd (sub_pos.mpr hab')
  have growth {v : ℝ} (hv : v ∈ S) (hv' : b ≤ v) :
      k * (v - b) ≤ f v - f b := by
    rcases hv'.eq_or_lt with rfl | hv'
    · simp
    · exact (le_div_iff₀ (sub_pos.mpr hv')).mp (hc.slope_mono_adjacent ha hv hab' hv')
  have extend (n : ℕ) : ∃ v ∈ S, b + n * d ≤ v := by
    induction n with
    | zero => exact ⟨b, hb, by simp⟩
    | succ n ih =>
      obtain ⟨v, hv, hl⟩ := ih
      have hbv : b ≤ v := le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)) hl
      have hfv : f b ≤ f v := sub_nonneg.mp
        ((mul_nonneg hk.le (sub_nonneg.mpr hbv)).trans (growth hv hbv))
      refine ⟨v + f v - f a, hrecombine a ha v hv, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      dsimp [d] at hl ⊢
      linarith
  obtain ⟨c, htail⟩ := htail
  let t := b + max 0 ((c - f b) / k)
  have hbt : b ≤ t := le_add_of_nonneg_right (le_max_left ..)
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - b) / d)
  obtain ⟨v, hv, hnv⟩ := extend n
  have htv : t < v := by linarith [(div_lt_iff₀ hd).mp hn]
  obtain ⟨w, hw, htw, hwc⟩ := htail t ⟨v, hv, htv⟩
  have hkw : c - f b < (w - b) * k := (div_lt_iff₀ hk).mp <| by
    have := le_max_right 0 ((c - f b) / k)
    dsimp [t] at htw
    linarith
  linarith [growth hw (hbt.trans htw.le), mul_comm k (w-b)]

private theorem bounds_of_tail_witnesses {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hc : ConvexOn ℝ (gapSet μ.support ν.support) (D.theta u))
    (hr : ∃ c : ℝ, ∀ t : ℝ, (∃ v ∈ gapSet μ.support ν.support, t < v) →
      ∃ v ∈ gapSet μ.support ν.support, t < v ∧ D.theta u v - v ≤ c)
    (hl : ∃ c : ℝ, ∀ t : ℝ, (∃ v ∈ gapSet μ.support ν.support, v < t) →
      ∃ v ∈ gapSet μ.support ν.support, v < t ∧ D.theta u v ≤ c)
    {a b : ℝ} (ha : a ∈ gapSet μ.support ν.support) (hb : b ∈ gapSet μ.support ν.support)
    (hab : a ≤ b) : 0 ≤ D.theta u b - D.theta u a ∧ D.theta u b - D.theta u a ≤ b - a := by
  let S := gapSet μ.support ν.support
  have supp {v : ℝ} (hv : v ∈ S) : D.theta u v ∈ μ.support ∧ D.theta u v - v ∈ ν.support :=
    D.pair_mem_supports hu hv
  have hrconv : ConvexOn ℝ S (fun v => D.theta u v - v) := hc.sub (concaveOn_id hc.1)
  have antir := antitoneOn_of_tail hrconv (fun a ha v hv => by
    change _ ∈ gapSet μ.support ν.support
    rw [gapSet_eq_image_sub]
    exact ⟨(D.theta u v, D.theta u a - a), ⟨(supp hv).1, (supp ha).2⟩, by dsimp; ring⟩) hr
  have hlconv : ConvexOn ℝ ((fun w : ℝ => -w) ⁻¹' S) (fun w => D.theta u (-w)) :=
    hc.comp_linearMap (-LinearMap.id)
  obtain ⟨c, hleft⟩ := hl
  have antil := antitoneOn_of_tail hlconv (fun a ha v hv => by
    change _ ∈ gapSet μ.support ν.support
    rw [gapSet_eq_image_sub]
    exact ⟨(D.theta u (-a), D.theta u (-v) - -v), ⟨(supp ha).1, (supp hv).2⟩, by dsimp; ring⟩) (by
      refine ⟨c, fun t ht => ?_⟩
      obtain ⟨v, hv, htv⟩ := ht
      obtain ⟨w, hw, hwt, hcw⟩ := hleft (-t) ⟨-v, hv, neg_lt_neg htv⟩
      refine ⟨-w, ?_, by linarith, by simpa using hcw⟩
      simpa only [mem_preimage, neg_neg] using hw)
  have h₁ := antir ha hb hab
  have hmb : -(-b) ∈ S := by simpa using hb
  have hma : -(-a) ∈ S := by simpa using ha
  have h₂ := antil hmb hma (neg_le_neg hab)
  simp only [neg_neg] at h₂
  exact ⟨sub_nonneg.mpr h₂, by linarith⟩

/-- Microscopic convexity implies the pair of monotonicity inequalities on
every attainable gap, including exceptional fibers
(`lem:convexity-implies-monotonicity`). -/
theorem ConvexOnGaps.monotoneOnGaps [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hC : D.ConvexOnGaps) : D.MonotoneOnGaps := by
  intro u hu a ha b hb hab
  exact bounds_of_tail_witnesses hu (hC u hu).1 (D.exists_gap_tail_le hu)
    (D.exists_gap_left_tail_le hu) ha hb hab.le

end LatticeGrowth.ConditionalUpdate
