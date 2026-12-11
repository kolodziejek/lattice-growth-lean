module

public import LatticeGrowth.Path.Finite
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi

/-! # Coupling the exits of two quenched paths

One independent uniform per backward step samples the complete path. Using the
same sequence for two ordered transition fields keeps the walkers in southeast
order on every antidiagonal (`lem:monotone-tauY`).
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace LatticeGrowth

private noncomputable abbrev uniformStep := volume.restrict (Ioo (0 : ℝ) 1)

private local instance : IsProbabilityMeasure uniformStep := ⟨by simp [uniformStep, Real.volume_Ioo]⟩

/-- Independent uniforms, read in order from the endpoint towards the origin. -/
@[expose] noncomputable def pathUniforms : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => volume.restrict (Ioo (0 : ℝ) 1))

instance : IsProbabilityMeasure pathUniforms := by unfold pathUniforms; infer_instance

private abbrev tail (u : ℕ → ℝ) := fun k : ℕ => u (k+1)

private theorem measurable_tail : Measurable tail := Measurable.of_eval fun _ => measurable_pi_apply _

private theorem split_uniforms (S : Set ℝ) (T : Set (ℕ → ℝ)) (hS : MeasurableSet S)
    (hT : MeasurableSet T) :
    pathUniforms ((fun u => u 0) ⁻¹' S ∩ tail ⁻¹' T) = uniformStep S * pathUniforms T := by
  let P := fun _ : ℕ => uniformStep
  have hi : iIndepFun (fun (i : ℕ) (u : ℕ → ℝ) => u i) pathUniforms :=
    iIndepFun_infinitePi (P := P) (X := fun _ x => x) (fun _ => measurable_id)
  let Z : Set ℕ := {0}
  have hd := hi.indepFun_set Z Zᶜ disjoint_compl_right (fun k => measurable_pi_apply k)
  have h : IndepFun (fun u : ℕ → ℝ => u 0) tail pathUniforms :=
    hd.comp (measurable_pi_apply (⟨0,rfl⟩ : Z))
      (Measurable.of_eval fun k : ℕ => measurable_pi_apply (⟨k+1, by simp [Z]⟩ : ↥(Zᶜ)))
  rw [h.measure_inter_preimage_eq_mul S T hS hT]
  rw [← Measure.map_apply (measurable_pi_apply 0) hS, ← Measure.map_apply measurable_tail hT]
  rw [show pathUniforms.map (fun u => u 0) = uniformStep from Measure.infinitePi_map_eval P 0,
    show pathUniforms.map tail = pathUniforms from Measure.map_infinitePi_infinitePi_of_inj
      (P := P) Nat.succ_injective]

private theorem uniformStep_lt (p : unitInterval) : uniformStep (Iio p.val) = ENNReal.ofReal p.val := by
  rw [Measure.restrict_apply measurableSet_Iio]
  have heq : Iio p.val ∩ Ioo (0:ℝ) 1 = Ioo 0 p.val := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans_le p.property.2⟩⟩
  simp [heq, Real.volume_Ioo]

private theorem uniformStep_ge (p : unitInterval) : uniformStep (Iio p.val)ᶜ = ENNReal.ofReal (1-p.val) := by
  rw [measure_compl measurableSet_Iio (measure_ne_top uniformStep _), measure_univ, uniformStep_lt,
    ENNReal.ofReal_sub _ p.property.1, ENNReal.ofReal_one]

/-- Draw the full path in `def:Q` from a stream of uniform thresholds. -/
@[expose] noncomputable def drawPath (q : TransitionField) : (m n : ℕ) → (ℕ → ℝ) → UpRightPath m n
  | 0, n, _ => UpRightPath.left n
  | m+1, 0, _ => UpRightPath.bottom (m+1)
  | m+1, n+1, u => if u 0 < (q m n).val then (drawPath q (m+1) n (fun k => u (k+1))).north
      else (drawPath q m (n+1) (fun k => u (k+1))).east
termination_by m n _ => m+n

theorem measurable_drawPath (q : TransitionField) (m n : ℕ) : Measurable (drawPath q m n) := by
  change Measurable (fun u => drawPath q m n u)
  induction m generalizing n with
  | zero => simpa only [drawPath] using (measurable_const (a := UpRightPath.left n) (β := ℕ → ℝ))
  | succ i west =>
    induction n with
    | zero => simpa only [drawPath] using (measurable_const (a := UpRightPath.bottom (i+1)) (β := ℕ → ℝ))
    | succ j south =>
      simp only [drawPath]
      exact Measurable.ite (measurableSet_lt (measurable_pi_apply 0) measurable_const)
        (Measurable.of_discrete.comp (south.comp measurable_tail))
        (Measurable.of_discrete.comp ((west _).comp measurable_tail))

private theorem axis_singleton {α : Type*} [Subsingleton α] (π : α) : ({π} : Set α) = univ :=
  eq_univ_of_forall fun x => Subsingleton.elim x π

private theorem path_preimage (q : TransitionField) {m n : ℕ} (π : UpRightPath m n) :
    pathUniforms (drawPath q m n ⁻¹' {π}) = ENNReal.ofReal (π.weight q) := by
  induction π with
  | origin => simp [axis_singleton, UpRightPath.weight, UpRightPath.edgeWeights]
  | @east m n π ih =>
    cases n with
    | zero =>
      rw [Subsingleton.elim π.east (UpRightPath.bottom (m+1)), UpRightPath.weight_bottom]
      simp [axis_singleton]
    | succ j =>
      have heq : drawPath q (m+1) (j+1) ⁻¹' {π.east} =
          (fun u => u 0) ⁻¹' (Iio (q m j).val)ᶜ ∩ tail ⁻¹' (drawPath q m (j+1) ⁻¹' {π}) := by
        ext u
        by_cases hu : u 0 < (q m j).val
        · simp [drawPath, hu, Set.preimage]
        · simp [drawPath, hu, Set.preimage, le_of_not_gt hu]
      rw [heq, split_uniforms _ _ measurableSet_Iio.compl ((measurable_drawPath ..) (measurableSet_singleton _)),
        uniformStep_ge, ih, ← ENNReal.ofReal_mul (sub_nonneg.mpr (q m j).property.2)]
      rfl
  | @north m n π ih =>
    cases m with
    | zero =>
      rw [Subsingleton.elim π.north (UpRightPath.left (n+1)), UpRightPath.weight_left]
      simp [axis_singleton]
    | succ i =>
      have heq : drawPath q (i+1) (n+1) ⁻¹' {π.north} =
          (fun u => u 0) ⁻¹' (Iio (q i n).val) ∩ tail ⁻¹' (drawPath q (i+1) n ⁻¹' {π}) := by
        ext u
        by_cases hu : u 0 < (q i n).val
        · simp [drawPath, hu, Set.preimage]
        · simp [drawPath, hu, Set.preimage]
      rw [heq, split_uniforms _ _ measurableSet_Iio ((measurable_drawPath ..) (measurableSet_singleton _)),
        uniformStep_lt, ih, ← ENNReal.ofReal_mul (q i n).property.1]
      rfl

/-- Sampling one threshold per backward step has exactly the quenched law on full paths. -/
theorem drawPath_hasLaw (q : TransitionField) (m n : ℕ) :
    HasLaw (drawPath q m n) (quenchedPathMeasure q m n) pathUniforms := by
  refine ⟨(measurable_drawPath ..).aemeasurable, Measure.ext_of_singleton fun π => ?_⟩
  rw [Measure.map_apply (measurable_drawPath ..) (measurableSet_singleton _), path_preimage,
    quenchedPathMeasure_singleton]
  rfl

private theorem exit_bounds {m n : ℕ} (π : UpRightPath m n) : π.exit.1 ≤ m ∧ π.exit.2 ≤ n := by
  induction π with
  | origin => decide
  | @east m n π ih => cases n <;> simp_all [UpRightPath.exit]; omega
  | @north m n π ih => cases m <;> simp_all [UpRightPath.exit]; omega

/-- Two walkers on the same antidiagonal stay ordered all the way to their exits.
When the endpoints differ, each horizontal coordinate changes by at most one.
At a common interior endpoint, the ordered thresholds preserve the order. -/
theorem drawPath_exit_order {q r : TransitionField} (hqr : ∀ i j, q i j ≤ r i j)
    (m n a b : ℕ) (hdiag : m+n = a+b) (hm : m ≤ a) (u : ℕ → ℝ) :
    (drawPath q m n u).exit.1 ≤ (drawPath r a b u).exit.1 ∧
    (drawPath r a b u).exit.2 ≤ (drawPath q m n u).exit.2 := by
  cases m with
  | zero =>
    simp only [drawPath, UpRightPath.exit_left, Nat.zero_le, true_and]
    exact (exit_bounds (drawPath r a b u)).2.trans (by omega)
  | succ i =>
    cases b with
    | zero =>
      obtain ⟨a, rfl⟩ : ∃ a₀, a = a₀+1 := ⟨a-1, by omega⟩
      simp only [drawPath, UpRightPath.exit_bottom, Nat.zero_le, and_true]
      exact (exit_bounds (drawPath q (i+1) n u)).1.trans hm
    | succ l =>
      cases a with
      | zero => omega
      | succ k =>
        cases n with
        | zero => omega
        | succ j =>
          by_cases hq : u 0 < (q i j).val <;> by_cases hr : u 0 < (r k l).val
          · simp only [drawPath, ite_eq_left hq, ite_eq_left hr, UpRightPath.exit]
            exact drawPath_exit_order hqr (i+1) j (k+1) l (by omega) hm (tail u)
          · have hlt : i < k := by
              by_contra! h
              obtain rfl : i = k := by omega
              obtain rfl : j = l := by omega
              exact hr (hq.trans_le (hqr i j))
            simp only [drawPath, ite_eq_left hq, ite_eq_right hr, UpRightPath.exit]
            exact drawPath_exit_order hqr (i+1) j k (l+1) (by omega) (by omega) (tail u)
          · simp only [drawPath, ite_eq_right hq, ite_eq_left hr, UpRightPath.exit]
            exact drawPath_exit_order hqr i (j+1) (k+1) l (by omega) (by omega) (tail u)
          · simp only [drawPath, ite_eq_right hq, ite_eq_right hr, UpRightPath.exit]
            exact drawPath_exit_order hqr i (j+1) k (l+1) (by omega) (by omega) (tail u)
termination_by m+n

/-- The coupling in `lem:monotone-tauY` has the prescribed marginal laws on
the entire paths and orders both exit coordinates for every draw. -/
theorem exists_ordered_path_coupling {q r : TransitionField} (hqr : ∀ i j, q i j ≤ r i j)
    (m n : ℕ) : ∃ X Y : (ℕ → ℝ) → UpRightPath m n,
    HasLaw X (quenchedPathMeasure q m n) pathUniforms ∧
    HasLaw Y (quenchedPathMeasure r m n) pathUniforms ∧
    ∀ u, (X u).exit.1 ≤ (Y u).exit.1 ∧ (Y u).exit.2 ≤ (X u).exit.2 :=
  ⟨drawPath q m n, drawPath r m n, drawPath_hasLaw .., drawPath_hasLaw ..,
    drawPath_exit_order hqr m n m n rfl le_rfl⟩

/-- Both stochastic exit inequalities of `lem:monotone-tauY`, for every real threshold. -/
theorem quenched_exit_tail_order {q r : TransitionField} (hqr : ∀ i j, q i j ≤ r i j)
    (m n : ℕ) (v : ℝ) :
    (quenchedPathMeasure q m n).real {π | v ≤ (π.exit.1 : ℝ)} ≤
      (quenchedPathMeasure r m n).real {π | v ≤ (π.exit.1 : ℝ)} ∧
    (quenchedPathMeasure r m n).real {π | v ≤ (π.exit.2 : ℝ)} ≤
      (quenchedPathMeasure q m n).real {π | v ≤ (π.exit.2 : ℝ)} := by
  obtain ⟨X,Y,hX,hY,hXY⟩ := exists_ordered_path_coupling hqr m n
  constructor
  · rw [← hX.measureReal_eq MeasurableSet.of_discrete, ← hY.measureReal_eq MeasurableSet.of_discrete]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro u hu
    exact le_trans (show v ≤ ((X u).exit.1 : ℝ) from hu) (by exact_mod_cast (hXY u).1)
  · rw [← hY.measureReal_eq MeasurableSet.of_discrete, ← hX.measureReal_eq MeasurableSet.of_discrete]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro u hu
    exact le_trans (show v ≤ ((Y u).exit.2 : ℝ) from hu) (by exact_mod_cast (hXY u).2)

end LatticeGrowth
