module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.HasLaw

/-! # Covariance of an update with its predecessor height

In the variance recursion, the fresh uniform is independent of the *pair* formed by
the west height and the incoming gap. Fubini's theorem therefore permits averaging
the update over the uniform while retaining the west height as a multiplier.
-/

public section

open MeasureTheory ProbabilityTheory

namespace LatticeGrowth

/-- An affine average of the fresh cell update determines its covariance with a
predecessor observable, as in the proof of `prop:EW-variance`. -/
theorem covariance_cell_of_affine_average {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U W V : Ω → ℝ} {σ ρ : Measure ℝ} {θ : ℝ → ℝ → ℝ} {c p : ℝ}
    (hθ : Measurable (fun z : ℝ × ℝ => θ z.1 z.2)) (hU : HasLaw U σ P) (hV : HasLaw V ρ P)
    (hind : IndepFun U (fun ω => (W ω, V ω)) P)
    (hW : MemLp W 2 P) (hV₂ : MemLp V 2 P) (hX : MemLp (fun ω => θ (U ω) (V ω)) 2 P)
    (havg : ∀ᵐ v ∂ρ, (∫ u, θ u v ∂σ) = c + p*v) :
    cov[W, fun ω => θ (U ω) (V ω); P] = p * cov[W, V; P] := by
  let Z (ω : Ω) := (W ω, V ω)
  let η := P.map Z
  have hZ : HasLaw Z η P := hasLaw_map (hW.aestronglyMeasurable.aemeasurable.prodMk hV.aemeasurable)
  have hZU := hind.symm.hasLaw_prod hZ hU
  have : IsProbabilityMeasure σ := hU.isProbabilityMeasure_iff.mp inferInstance
  have hη : η.map Prod.snd = ρ := by
    change (P.map Z).map Prod.snd = ρ
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hZ.aemeasurable]
    exact hV.map_eq
  have hmean : ∀ᵐ z : ℝ × ℝ ∂η, (∫ u, θ u z.2 ∂σ) = c + p * z.2 := by
    apply ae_of_ae_map (f := Prod.snd) (p := fun v => (∫ u, θ u v ∂σ) = c + p*v)
      measurable_snd.aemeasurable
    rwa [hη]
  have avg (g : ℝ → ℝ) (hg : Measurable g)
      (hi : Integrable (fun ω => g (W ω) * θ (U ω) (V ω)) P) :
      (∫ ω, g (W ω) * θ (U ω) (V ω) ∂P) = ∫ ω, g (W ω) * (c+p*V ω) ∂P := by
    let F (z : (ℝ × ℝ) × ℝ) := g z.1.1 * θ z.2 z.1.2
    have hm : Measurable F := (hg.comp measurable_fst.fst).mul
      (hθ.comp (measurable_snd.prodMk measurable_fst.snd))
    have hiF : Integrable F (η.prod σ) := by
      rw [← hZU.map_eq]
      exact (integrable_map_measure hm.aestronglyMeasurable hZU.aemeasurable).mpr hi
    calc
      _ = ∫ z, F z ∂η.prod σ := hZU.integral_comp hm.aestronglyMeasurable
      _ = ∫ z, g z.1 * (c+p*z.2) ∂η := by
        rw [integral_prod F hiF]
        apply integral_congr_ae
        filter_upwards [hmean] with z hz
        simp only [F, integral_const_mul, hz]
      _ = _ := (hZ.integral_comp ((hg.comp measurable_fst).mul
        (measurable_const.add (measurable_const.mul measurable_snd))).aestronglyMeasurable).symm
  have hE := avg (fun _ => 1) measurable_const (by simpa using hX.integrable (by simp))
  simp only [one_mul] at hE
  have hA : MemLp (fun ω => c+p*V ω) 2 P := (memLp_const c).add (hV₂.const_mul p)
  calc
    _ = cov[W, fun ω => c+p*V ω; P] := by
      rw [covariance_eq_sub hW hX, covariance_eq_sub hW hA, hE]
      exact congrArg (· - _) (avg id measurable_id (hW.integrable_mul hX))
    _ = _ := by
      rw [covariance_const_add_right ((hV₂.const_mul p).integrable (by simp)), covariance_const_mul_right]

end LatticeGrowth
