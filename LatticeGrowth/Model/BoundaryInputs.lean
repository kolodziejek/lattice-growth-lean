module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Boundary and bulk input law

Definition `def:field` requests mutually independent boundary increments and
bulk uniforms indexed by an infinite quadrant. A tagged coordinate space realizes
all of them at once, including independence of the full family.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth

/-- Input coordinates are indexed by the starting edge of each boundary increment.
The uniform at `bulk i j` belongs to the cell with upper-right corner `(i+1,j+1)`. -/
inductive InputSite where
  | bottom (i : ℕ)
  | left (j : ℕ)
  | bulk (i j : ℕ)
  deriving DecidableEq

instance : Countable InputSite := by
  let f : ℕ ⊕ (ℕ ⊕ ℕ × ℕ) → InputSite
    | .inl i => .bottom i
    | .inr (.inl j) => .left j
    | .inr (.inr (i,j)) => .bulk i j
  apply Function.Surjective.countable (f := f)
  intro s
  cases s with
  | bottom i => exact ⟨.inl i, rfl⟩
  | left j => exact ⟨.inr (.inl j), rfl⟩
  | bulk i j => exact ⟨.inr (.inr (i,j)), rfl⟩

/-- The prescribed one-coordinate marginal in `def:field`. -/
@[expose] noncomputable def inputMarginal (μ ν : Measure ℝ) : InputSite → Measure ℝ
  | .bottom _ => μ
  | .left _ => ν
  | .bulk _ _ => volume.restrict (Ioo (0 : ℝ) 1)

instance (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i : InputSite) :
    IsProbabilityMeasure (inputMarginal μ ν i) := by
  cases i with
  | bottom _ => exact inferInstanceAs (IsProbabilityMeasure μ)
  | left _ => exact inferInstanceAs (IsProbabilityMeasure ν)
  | bulk _ _ => exact ⟨by simp [inputMarginal, Real.volume_Ioo]⟩

/-- Joint probability law of all inputs in the first quadrant. -/
@[expose] noncomputable def inputMeasure (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : Measure (InputSite → ℝ) :=
  Measure.infinitePi (inputMarginal μ ν)

instance (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (inputMeasure μ ν) := by unfold inputMeasure; infer_instance

variable (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Every coordinate has the specified law, including a uniform law in each bulk cell. -/
theorem inputCoordinate_hasLaw (i : InputSite) :
    HasLaw (fun ω : InputSite → ℝ ↦ ω i) (inputMarginal μ ν i) (inputMeasure μ ν) :=
  (measurePreserving_eval_infinitePi (inputMarginal μ ν) i).hasLaw

/-- The entire family of coordinates is mutually independent. -/
theorem iIndepFun_inputCoordinate :
    iIndepFun (fun (i : InputSite) (ω : InputSite → ℝ) ↦ ω i) (inputMeasure μ ν) := by
  unfold inputMeasure
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ ↦ measurable_pi_apply _), Measure.map_id']
  congr
  funext i
  exact ((measurePreserving_eval_infinitePi (inputMarginal μ ν) i).map_eq).symm

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- The bulk uniform and the two boundary increments at any fixed pair of indices have
the joint law required for the local boundary-decoupling test. -/
theorem cellInput_hasLaw_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : InputSite → Ω → ℝ} (hZ : iIndepFun Z P)
    (hLaw : ∀ i, HasLaw (Z i) (inputMarginal μ ν i) P) (i j : ℕ) :
    HasLaw (fun ω ↦ (Z (.bulk i j) ω, (Z (.bottom i) ω, Z (.left j) ω)))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (μ.prod ν)) P := by
  have hxy := (hZ.indepFun (show InputSite.bottom i ≠ .left j by simp)).hasLaw_prod
    (hLaw (.bottom i)) (hLaw (.left j))
  exact (hZ.indepFun_prodMk₀ (fun k ↦ (hLaw k).aemeasurable) (.bottom i) (.left j)
    (.bulk i j) (by simp) (by simp)).symm.hasLaw_prod (hLaw (.bulk i j)) hxy

/-- Concrete one-cell boundary-input law in the canonical independent environment. -/
theorem canonical_cell_hasLaw (i j : ℕ) :
    HasLaw (fun ω : InputSite → ℝ ↦ (ω (.bulk i j), (ω (.bottom i), ω (.left j))))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (μ.prod ν)) (inputMeasure μ ν) :=
  cellInput_hasLaw_of_iIndepFun μ ν (iIndepFun_inputCoordinate μ ν) (inputCoordinate_hasLaw μ ν) i j

end LatticeGrowth
