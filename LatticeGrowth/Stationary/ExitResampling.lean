module

public import LatticeGrowth.Analysis.CoordinateCovariance
public import LatticeGrowth.Analysis.ExitWeights
public import LatticeGrowth.Stationary.BoundaryComparison
public import LatticeGrowth.Stationary.Moments
import Mathlib.MeasureTheory.Integral.Prod

/-! # Single-coordinate covariance bounds from boundary exits -/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth

private theorem secant_weight_bounds {d h p r : ℝ} (hl : d*p ≤ h) (hr : h ≤ d*r) :
    p * (max d 0)^2 + r * (max (-d) 0)^2 ≤ h*d ∧
      h*d ≤ p * (max (-d) 0)^2 + r * (max d 0)^2 := by
  rcases le_total 0 d with hd | hd
  · simp only [max_eq_left hd, max_eq_right (neg_nonpos.mpr hd), zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero, zero_add]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_right hl hd,
      mul_le_mul_of_nonneg_right hr hd]
  · simp only [max_eq_right hd, max_eq_left (neg_nonneg.mpr hd), zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero, zero_add]
    constructor <;> nlinarith only [mul_le_mul_of_nonpos_right hl hd,
      mul_le_mul_of_nonpos_right hr hd]

/-- A signed secant comparison for one resampled coordinate gives two
covariance bounds involving the original environment only (`eq:Cov_up_lbd`).
Exchanging the original and replacement inputs pairs the two signs of their
difference. Integrating out the replacement gives the one-sided weights. -/
theorem covariance_resampling_sandwich (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : InputSite)
    {f q : (InputSite → ℝ) → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 (inputMeasure μ ν))
    (hs₂ : MemLp id 2 (inputMarginal μ ν s)) (hq : Measurable q)
    (hq01 : ∀ ω, q ω ∈ Icc 0 1)
    (hsec : ∀ᵐ p ∂(inputMeasure μ ν).prod (inputMarginal μ ν s),
      let η := Function.update p.1 s p.2
      (p.2-p.1 s)*q p.1 ≤ f η - f p.1 ∧ f η - f p.1 ≤ (p.2-p.1 s)*q η) :
    (∫ ω, q ω * exitWeightMinus (inputMarginal μ ν s) (ω s) ∂inputMeasure μ ν) ≤
        cov[f, fun ω => ω s; inputMeasure μ ν] ∧
      cov[f, fun ω => ω s; inputMeasure μ ν] ≤
        ∫ ω, q ω * exitWeightPlus (inputMarginal μ ν s) (ω s) ∂inputMeasure μ ν := by
  let P := inputMeasure μ ν
  let σ := inputMarginal μ ν s
  let Q := P.prod σ
  let d (p : (InputSite → ℝ) × ℝ) := p.2-p.1 s
  let F (p : (InputSite → ℝ) × ℝ) := f p.1
  let e := exchangeInput s
  let G (p : (InputSite → ℝ) × ℝ) := (F (e p) - F p)*d p
  let L (p : (InputSite → ℝ) × ℝ) := q p.1 * (max (d p) 0)^2
  let R (p : (InputSite → ℝ) × ℝ) := q p.1 * (max (-d p) 0)^2
  have he : MeasurePreserving e Q Q := measurePreserving_exchangeInput μ ν s
  have hfst : HasLaw Prod.fst P Q := measurePreserving_fst.hasLaw
  have hz : MemLp (fun p : (InputSite → ℝ) × ℝ => p.2) 2 Q :=
    measurePreserving_snd.hasLaw.memLp hs₂
  have hx : MemLp (fun p : (InputSite → ℝ) × ℝ => p.1 s) 2 Q :=
    hfst.memLp_comp ((inputCoordinate_hasLaw μ ν s).memLp hs₂)
  have hd : MemLp d 2 Q := hz.sub hx
  have hF : MemLp F 2 Q := hfst.memLp_comp hf₂
  have iG : Integrable G Q := ((he.hasLaw.memLp_comp hF).sub hF).integrable_mul hd
  have hq' : Measurable (fun p : (InputSite → ℝ) × ℝ => q p.1) := hq.comp measurable_fst
  have bq : ∀ᵐ p ∂Q, ‖q p.1‖ ≤ 1 :=
    ae_of_all _ fun p => by simp only [Real.norm_eq_abs, abs_of_nonneg (hq01 p.1).1]; exact (hq01 p.1).2
  have iL : Integrable L Q := hd.pos_part.integrable_sq.bdd_mul hq'.aestronglyMeasurable bq
  have iR : Integrable R Q := hd.neg_part.integrable_sq.bdd_mul hq'.aestronglyMeasurable bq
  have hbounds : ∀ᵐ p ∂Q, L p + L (e p) ≤ G p ∧ G p ≤ R p + R (e p) := by
    filter_upwards [hsec] with p hp
    simpa only [L, R, G, d, F, e, exchangeInput, Function.update_self, neg_sub] using secant_weight_bounds hp.1 hp.2
  have twice (T : ((InputSite → ℝ) × ℝ) → ℝ) (hi : Integrable T Q) :
      (∫ p, T p + T (e p) ∂Q) = 2 * ∫ p, T p ∂Q := by
    change (∫ p, T p + (T ∘ e) p ∂Q) = _
    rw [integral_add hi (he.hasLaw.integrable_comp hi), he.hasLaw.integral_comp hi.aestronglyMeasurable]
    ring
  have lo := integral_mono_ae (iL.add (he.hasLaw.integrable_comp iL)) iG (hbounds.mono fun _ => And.left)
  have hi := integral_mono_ae iG (iR.add (he.hasLaw.integrable_comp iR)) (hbounds.mono fun _ => And.right)
  change (∫ p, L p + L (e p) ∂Q) ≤ ∫ p, G p ∂Q at lo
  change (∫ p, G p ∂Q) ≤ ∫ p, R p + R (e p) ∂Q at hi
  rw [twice L iL] at lo
  rw [twice R iR] at hi
  have covG : (∫ p, G p ∂Q) = 2 * cov[f, fun ω => ω s; P] := by
    convert integral_resampling_eq_two_mul_covariance μ ν s hf hf₂ hs₂ using 1
    apply integral_congr_ae
    exact ae_of_all _ fun p => by dsimp [G,F,d,e,exchangeInput]; ring
  rw [covG] at lo hi
  have meanL : (∫ p, L p ∂Q) = ∫ ω, q ω * exitWeightMinus σ (ω s) ∂P := by
    rw [integral_prod _ iL]
    simp only [L, d, integral_const_mul, exitWeightMinus]
  have meanR : (∫ p, R p ∂Q) = ∫ ω, q ω * exitWeightPlus σ (ω s) ∂P := by
    rw [integral_prod _ iR]
    simp only [R, d, neg_sub, integral_const_mul, exitWeightPlus]
  rw [meanL] at lo
  rw [meanR] at hi
  exact ⟨le_of_mul_le_mul_left lo (by norm_num), le_of_mul_le_mul_left hi (by norm_num)⟩

namespace ConditionalUpdate

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : ConditionalUpdate μ ν)

/-- Probability that the horizontal exit includes the bottom increment with
zero-based coordinate index `k` (the manuscript's `q_{k+1}`). -/
@[expose] noncomputable def bottomExitTail (hD : D.MonotoneOnGaps) (m n k : ℕ)
    (ω : InputSite → ℝ) : ℝ :=
  (quenchedPathMeasure (D.transitionField (D.diniRoute hD) ω) m n).real {π | k < π.exit.1}

/-- Probability that the vertical exit includes left increment `k`. -/
@[expose] noncomputable def leftExitTail (hD : D.MonotoneOnGaps) (m n k : ℕ)
    (ω : InputSite → ℝ) : ℝ :=
  (quenchedPathMeasure (D.transitionField (D.diniRoute hD) ω) m n).real {π | k < π.exit.2}

theorem measurable_bottomExitTail (hD : D.MonotoneOnGaps) (m n k : ℕ) :
    Measurable (D.bottomExitTail hD m n k) :=
  (measurable_real_quenchedPathMeasure {π : UpRightPath m n | k < π.exit.1}).comp
    (D.measurable_transitionField (measurable_diniRoute hD))

theorem measurable_leftExitTail (hD : D.MonotoneOnGaps) (m n k : ℕ) :
    Measurable (D.leftExitTail hD m n k) :=
  (measurable_real_quenchedPathMeasure {π : UpRightPath m n | k < π.exit.2}).comp
    (D.measurable_transitionField (measurable_diniRoute hD))

variable {D}

private theorem exit_on_axis {m n : ℕ} (π : UpRightPath m n) : π.exit.1 = 0 ∨ π.exit.2 = 0 := by
  induction π with
  | origin => exact Or.inl rfl
  | @east m n π ih => cases n <;> simp_all [UpRightPath.exit]
  | @north m n π ih => cases m <;> simp_all [UpRightPath.exit]

private theorem boundary_sum_update (ω : InputSite → ℝ) (s : ℕ → InputSite)
    (hs : Function.Injective s) (k l : ℕ) (z : ℝ) :
    (∑ i ∈ Finset.range l, Function.update ω (s k) z (s i)) - (∑ i ∈ Finset.range l, ω (s i)) =
      if k < l then z-ω (s k) else 0 := by
  rw [← Finset.sum_sub_distrib]
  have term (i : ℕ) : Function.update ω (s k) z (s i) - ω (s i) =
      if k = i then z-ω (s k) else 0 := by
    by_cases h : k = i
    · subst i; simp
    · simp [h, Function.update_of_ne (fun he => h (hs he.symm))]
  simp [term]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem boundary_exit_difference (ω : InputSite → ℝ) (z : ℝ) (k : ℕ) {m n : ℕ}
    (π : UpRightPath m n) :
    (D.inputHeight (Function.update ω (.bottom k) z) π.exit.1 π.exit.2 -
        D.inputHeight ω π.exit.1 π.exit.2 = if k < π.exit.1 then z-ω (.bottom k) else 0) ∧
    (D.inputHeight (Function.update ω (.left k) z) π.exit.1 π.exit.2 -
        D.inputHeight ω π.exit.1 π.exit.2 = if k < π.exit.2 then z-ω (.left k) else 0) := by
  rcases exit_on_axis π with hx | hy
  · rw [hx, D.inputHeight_left, D.inputHeight_left, D.inputHeight_left]
    constructor
    · simp [Function.update_of_ne]
    · exact boundary_sum_update ω InputSite.left (fun _ _ h => InputSite.left.inj h) k _ z
  · rw [hy, D.inputHeight_bottom, D.inputHeight_bottom, D.inputHeight_bottom]
    constructor
    · exact boundary_sum_update ω InputSite.bottom (fun _ _ h => InputSite.bottom.inj h) k _ z
    · simp [Function.update_of_ne]

private theorem covariance_boundary_exit_sandwich (hC : D.ConvexOnGaps) (hμ : MemLp id 2 μ)
    (hν : MemLp id 2 ν) (m n : ℕ) (s : InputSite) (S : Set (UpRightPath m n))
    (hbulk : ∀ i j, InputSite.bulk i j ≠ s)
    (hs₂ : MemLp id 2 (inputMarginal μ ν s))
    (hdiff : ∀ (ω : InputSite → ℝ) (z : ℝ) (π : UpRightPath m n),
      D.inputHeight (Function.update ω s z) π.exit.1 π.exit.2 - D.inputHeight ω π.exit.1 π.exit.2 =
        S.indicator (fun _ => z-ω s) π) :
    let q := fun ω => (quenchedPathMeasure (D.transitionField (D.diniRoute hC.monotoneOnGaps) ω) m n).real S
    (∫ ω, q ω * exitWeightMinus (inputMarginal μ ν s) (ω s) ∂inputMeasure μ ν) ≤
        cov[fun ω => D.inputHeight ω m n, fun ω => ω s; inputMeasure μ ν] ∧
      cov[fun ω => D.inputHeight ω m n, fun ω => ω s; inputMeasure μ ν] ≤
        ∫ ω, q ω * exitWeightPlus (inputMarginal μ ν s) (ω s) ∂inputMeasure μ ν := by
  apply covariance_resampling_sandwich μ ν s (D.measurable_inputHeight m n)
    (D.height_covariance hμ hν m n).1 hs₂
    ((measurable_real_quenchedPathMeasure S).comp (D.measurable_transitionField
      (measurable_diniRoute hC.monotoneOnGaps))) (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩)
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (ae_input_mem_domains μ ν),
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_mem_inputDomain μ ν s)] with p hω hz
  let η := Function.update p.1 s p.2
  have hη : ∀ t, η t ∈ inputDomain μ ν t := by
    intro t
    by_cases ht : t = s
    · subst t; simpa [η] using hz
    · simpa [η, Function.update_of_ne ht] using hω t
  have h := path_boundary_comparison hC hω hη
    (fun i j => (Function.update_of_ne (hbulk i j) p.2 p.1).symm) m n
  dsimp only [η] at h
  simp only [hdiff p.1 p.2, integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul] at h
  simpa only [Function.comp_apply, mul_comm] using h

/-- The covariance with bottom boundary coordinate `k` lies between the mean
quenched exit tail times the two one-sided resampling weights (`prop:varbound`). -/
theorem covariance_bottom_exit_sandwich (hC : D.ConvexOnGaps) (hμ : MemLp id 2 μ)
    (hν : MemLp id 2 ν) (m n k : ℕ) :
    (∫ ω, D.bottomExitTail hC.monotoneOnGaps m n k ω * exitWeightMinus μ (ω (.bottom k))
        ∂inputMeasure μ ν) ≤ cov[fun ω => D.inputHeight ω m n, fun ω => ω (.bottom k); inputMeasure μ ν] ∧
    cov[fun ω => D.inputHeight ω m n, fun ω => ω (.bottom k); inputMeasure μ ν] ≤
      ∫ ω, D.bottomExitTail hC.monotoneOnGaps m n k ω * exitWeightPlus μ (ω (.bottom k))
        ∂inputMeasure μ ν := by
  classical
  exact covariance_boundary_exit_sandwich hC hμ hν m n (.bottom k) {π | k < π.exit.1}
    (fun _ _ => by simp) hμ (fun ω z π => by simpa [Set.indicator] using
      (boundary_exit_difference (D := D) ω z k π).1)

/-- The analogous covariance bounds for the vertical exit and left coordinate. -/
theorem covariance_left_exit_sandwich (hC : D.ConvexOnGaps) (hμ : MemLp id 2 μ)
    (hν : MemLp id 2 ν) (m n k : ℕ) :
    (∫ ω, D.leftExitTail hC.monotoneOnGaps m n k ω * exitWeightMinus ν (ω (.left k))
        ∂inputMeasure μ ν) ≤ cov[fun ω => D.inputHeight ω m n, fun ω => ω (.left k); inputMeasure μ ν] ∧
    cov[fun ω => D.inputHeight ω m n, fun ω => ω (.left k); inputMeasure μ ν] ≤
      ∫ ω, D.leftExitTail hC.monotoneOnGaps m n k ω * exitWeightPlus ν (ω (.left k))
        ∂inputMeasure μ ν := by
  classical
  exact covariance_boundary_exit_sandwich hC hμ hν m n (.left k) {π | k < π.exit.2}
    (fun _ _ => by simp) hν (fun ω z π => by simpa [Set.indicator] using
      (boundary_exit_difference (D := D) ω z k π).2)

end ConditionalUpdate
end LatticeGrowth
