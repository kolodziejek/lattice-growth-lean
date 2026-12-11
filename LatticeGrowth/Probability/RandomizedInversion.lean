module

public import LatticeGrowth.Probability.GapKernel
public import LatticeGrowth.Probability.RandomizedTransform
public import Mathlib.Probability.HasLaw

/-! # Randomized inversion of the local resampling step -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped MeasureTheory ProbabilityTheory

namespace LatticeGrowth

private abbrev NoiseInput := (ℝ × ℝ) × ℝ
private abbrev FiberInput := ℝ × (ℝ × ℝ)

private def toFiber (z : NoiseInput) : FiberInput :=
  (z.1.1 - z.1.2, z.1.1, z.2)

private theorem measurable_toFiber : Measurable toFiber :=
  (measurable_fst.fst.sub measurable_fst.snd).prodMk (measurable_fst.fst.prodMk measurable_snd)

private noncomputable def fiberNoise (K : Kernel ℝ ℝ) (U : Measure ℝ) :
    Kernel ℝ (ℝ × ℝ) := K ⊗ₖ Kernel.const (ℝ × ℝ) U

private instance (K : Kernel ℝ ℝ) [IsMarkovKernel K] (U : Measure ℝ) [SFinite U] :
    IsSFiniteKernel (fiberNoise K U) := by unfold fiberNoise; infer_instance

private theorem fiberNoise_apply (K : Kernel ℝ ℝ) [IsMarkovKernel K] (U : Measure ℝ)
    [SFinite U] (v : ℝ) : fiberNoise K U v = (K v).prod U := by
  ext s hs
  rw [fiberNoise, Kernel.compProd_apply hs, Measure.prod_apply hs]
  rfl

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {K : Kernel ℝ ℝ} [IsMarkovKernel K]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsMarkovKernel K] in
private theorem map_toFiber (hK : IsGapKernel μ ν K) (U : Measure ℝ) [SFinite U] :
    ((μ.prod ν).prod U).map toFiber = gapLaw μ ν ⊗ₘ fiberNoise K U := by
  let F (p : ℝ × ℝ) := (p.1 - p.2, p.1)
  have hF : Measurable F := (measurable_fst.sub measurable_snd).prodMk measurable_fst
  have hbase : ((μ.prod ν).prod U).map (Prod.map F id) = (gapLaw μ ν ⊗ₘ K).prod U := by
    rw [← Measure.map_prod_map _ _ hF measurable_id, Measure.map_id, ← hK]
  calc
    _ = (((μ.prod ν).prod U).map (Prod.map F id)).map MeasurableEquiv.prodAssoc := by
      rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable (hF.prodMap measurable_id)]
      rfl
    _ = _ := by rw [hbase, ← Measure.compProd_const, Measure.compProd_assoc']; rfl

private theorem map_rank_gap (hK : IsGapKernel μ ν K) (U : Measure ℝ) [SFinite U]
    (r : FiberInput → ℝ) (hr : Measurable r)
    (hu : ∀ v, ((K v).prod U).map (fun p => r (v,p)) = U) :
    ((μ.prod ν).prod U).map (fun z : NoiseInput => (r (toFiber z), z.1.1 - z.1.2)) =
      U.prod (gapLaw μ ν) := by
  have hrank : Measurable fun p : FiberInput => (p.1, r p) := measurable_fst.prodMk hr
  have hbase :
      (gapLaw μ ν ⊗ₘ fiberNoise K U).map (fun p : FiberInput => (p.1, r p)) =
        (gapLaw μ ν).prod U := by
    ext s hs
    rw [Measure.map_apply hrank hs, Measure.compProd_apply (hrank hs), Measure.prod_apply hs]
    refine lintegral_congr fun v => ?_
    rw [fiberNoise_apply]
    conv_rhs => rw [← hu v]
    rw [Measure.map_apply (show Measurable (fun p => r (v,p)) from hr.comp measurable_prodMk_left)
      (measurable_prodMk_left hs)]
    rfl
  calc
    _ = (((((μ.prod ν).prod U).map toFiber).map
      (fun p : FiberInput => (p.1, r p))).map Prod.swap) := by
      rw [Measure.map_map measurable_swap hrank,
        Measure.map_map (measurable_swap.comp hrank) measurable_toFiber]
      rfl
    _ = _ := by rw [map_toFiber hK, hbase, Measure.prod_swap]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem ae_recover_gap (hK : IsGapKernel μ ν K) (U : Measure ℝ) [SFinite U]
    (r : FiberInput → ℝ) (hr : Measurable r)
    (hrec : ∀ v, ∀ᵐ p ∂(K v).prod U, lowerQuantile (K v) (r (v,p)) = p.1) :
    ∀ᵐ z ∂(μ.prod ν).prod U,
      let v := z.1.1 - z.1.2
      let x := lowerQuantile (K v) (r (toFiber z))
      (x, x-v) = z.1 := by
  let P (p : FiberInput) := lowerQuantile (K p.1) (r p) = p.2.1
  have hP : MeasurableSet {p | P p} :=
    measurableSet_eq_fun ((measurable_kernelLowerQuantile K).comp (hr.prodMk measurable_fst))
      measurable_snd.fst
  have hall : ∀ᵐ p ∂(gapLaw μ ν ⊗ₘ fiberNoise K U), P p := by
    refine Measure.ae_compProd_of_ae_ae hP (ae_of_all _ fun v => ?_)
    rw [fiberNoise_apply]
    exact hrec v
  rw [← map_toFiber hK] at hall
  filter_upwards [ae_of_ae_map measurable_toFiber.aemeasurable hall] with z hz
  change lowerQuantile (K (z.1.1 - z.1.2)) (r (toFiber z)) = z.1.1 at hz
  dsimp only
  rw [hz]
  simp

/-- The randomized rank is jointly measurable in the conditioning gap, increment
and auxiliary uniform, including for conditional distributions with atoms. -/
theorem measurable_kernelRandomizedRank (K : Kernel ℝ ℝ) [IsMarkovKernel K] :
    Measurable (fun p : ℝ × (ℝ × ℝ) => randomizedRank (K p.1) p.2.1 p.2.2) := by
  let L := Kernel.prodMkRight (ℝ × ℝ) K
  have hlo : Measurable (fun p : FiberInput => (K p.1).real (Iio p.2.1)) := by
    have hg : MeasurableSet {z : FiberInput × ℝ | z.2 < z.1.2.1} :=
      measurableSet_lt measurable_snd measurable_fst.snd.fst
    exact (Kernel.measurable_kernel_prodMk_left (κ := L) hg).ennreal_toReal
  have hhi : Measurable (fun p : FiberInput => (K p.1).real (Iic p.2.1)) := by
    have hg : MeasurableSet {z : FiberInput × ℝ | z.2 ≤ z.1.2.1} :=
      measurableSet_le measurable_snd measurable_fst.snd.fst
    exact (Kernel.measurable_kernel_prodMk_left (κ := L) hg).ennreal_toReal
  exact hlo.add (measurable_snd.snd.mul (hhi.sub hlo))

/-- Starting with the two increments and fresh uniform randomness, output the
randomized rank and the original gap in that order (`prop:resampling`(ii)). -/
@[expose] noncomputable def randomizedInverse (K : Kernel ℝ ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  let v := z.1.1 - z.1.2
  (randomizedRank (K v) z.1.1 z.2, v)

theorem measurable_randomizedInverse (K : Kernel ℝ ℝ) [IsMarkovKernel K] :
    Measurable (randomizedInverse K) :=
  ((measurable_kernelRandomizedRank K).comp measurable_toFiber).prodMk
    (measurable_fst.fst.sub measurable_fst.snd)

local notation "𝒰" => (volume.restrict (Ioo (0 : ℝ) 1))
local instance : IsProbabilityMeasure 𝒰 := ⟨by simp [Real.volume_Ioo]⟩

/-- On the canonical product space, the inverse produces independent uniform and
gap coordinates, and applying the paired conditional quantile recovers the input
increments almost surely (`prop:resampling`(ii)). -/
theorem IsGapKernel.randomized_inverse (hK : IsGapKernel μ ν K) :
    HasLaw (randomizedInverse K) (Measure.prod 𝒰 (gapLaw μ ν)) ((μ.prod ν).prod 𝒰) ∧
    ∀ᵐ z ∂(μ.prod ν).prod 𝒰,
      let q := randomizedInverse K z
      let x := lowerQuantile (K q.2) q.1
      (x, x - q.2) = z.1 := by
  let r (p : FiberInput) := randomizedRank (K p.1) p.2.1 p.2.2
  have hr : Measurable r := measurable_kernelRandomizedRank K
  exact ⟨⟨(measurable_randomizedInverse K).aemeasurable,
    map_rank_gap hK 𝒰 r hr (fun v => map_randomizedRank (K v))⟩,
    ae_recover_gap hK 𝒰 r hr (fun v => ae_lowerQuantile_randomizedRank (K v))⟩

/-- Randomized inversion on an arbitrary probability space carrying the product-law
pair and an independent uniform random variable (`prop:resampling`(ii)). -/
theorem IsGapKernel.randomized_inverse_of_indepFun (hK : IsGapKernel μ ν K)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {XY : Ω → ℝ × ℝ} {ξ : Ω → ℝ} (hXY : HasLaw XY (μ.prod ν) P)
    (hξ : HasLaw ξ 𝒰 P) (hind : IndepFun XY ξ P) :
    HasLaw (fun ω => randomizedInverse K (XY ω, ξ ω)) (Measure.prod 𝒰 (gapLaw μ ν)) P ∧
    ∀ᵐ ω ∂P,
      let q := randomizedInverse K (XY ω, ξ ω)
      let x := lowerQuantile (K q.2) q.1
      (x, x - q.2) = XY ω := by
  have hinput := hind.hasLaw_prod hXY hξ
  obtain ⟨hlaw, hrec⟩ := hK.randomized_inverse
  refine ⟨hlaw.fun_comp hinput, ?_⟩
  rw [← hinput.map_eq] at hrec
  exact ae_of_ae_map hinput.aemeasurable hrec

end LatticeGrowth
