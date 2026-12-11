module

public import LatticeGrowth.Model.Update

/-! # Finite dependence and measurability of the height in a random environment -/

public section

open MeasureTheory

namespace LatticeGrowth

/-- Finite dependence in `def:field`: the endpoint uses just the first `m` bottom increments,
the first `n` left increments and the `m × n` rectangle of cell rules. -/
theorem height_eq_of_eq_on_rectangle {bottom left bottom' left' : ℕ → ℝ}
    {rule rule' : ℕ → ℕ → ℝ → ℝ} (m n : ℕ)
    (hb : ∀ i < m, bottom i = bottom' i)
    (hl : ∀ j < n, left j = left' j)
    (hc : ∀ i < m, ∀ j < n, rule i j = rule' i j) :
    height bottom left rule m n = height bottom' left' rule' m n := by
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [height_left_succ, height_left_succ, hl n n.lt_succ_self]
      exact congrArg (· + left' n)
        (ih (fun j hj => hl j (Nat.lt_succ_of_lt hj)) (by simp))
  | succ m west =>
    induction n with
    | zero =>
      rw [height_bottom_succ, height_bottom_succ, hb m m.lt_succ_self]
      exact congrArg (· + bottom' m)
        (west 0 (fun i hi => hb i (Nat.lt_succ_of_lt hi)) (by simp) (by simp))
    | succ n south =>
      have hw := west (n+1) (fun i hi => hb i (Nat.lt_succ_of_lt hi)) hl
        (fun i hi => hc i (Nat.lt_succ_of_lt hi))
      have hs := south (fun j hj => hl j (Nat.lt_succ_of_lt hj))
        (fun i hi j hj => hc i hi j (Nat.lt_succ_of_lt hj))
      rw [height_cell_succ, height_cell_succ bottom' left' rule', hw, hs, hc m m.lt_succ_self n n.lt_succ_self]

/-- Jointly measurable random cell rules and measurable boundary increments give a
measurable height at each lattice endpoint (`def:field`, `eq:bulk_recursion`). -/
theorem measurable_height {Ω : Type*} [MeasurableSpace Ω]
    {bottom left : ℕ → Ω → ℝ} {rule : ℕ → ℕ → Ω → ℝ → ℝ}
    (hb : ∀ i, Measurable (bottom i)) (hl : ∀ j, Measurable (left j))
    (hc : ∀ i j, Measurable (fun z : Ω × ℝ => rule i j z.1 z.2)) (m n : ℕ) :
    Measurable (fun ω => height (fun i => bottom i ω) (fun j => left j ω)
      (fun i j => rule i j ω) m n) := by
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => simpa only [height_origin] using (measurable_const (a := (0 : ℝ)))
    | succ n ih =>
      simp only [height_left_succ]
      exact ih.add (hl n)
  | succ m west =>
    induction n with
    | zero =>
      simp only [height_bottom_succ]
      exact (west 0).add (hb m)
    | succ n south =>
      simp only [height_cell_succ]
      exact (west (n+1)).add ((hc m n).comp (measurable_id.prodMk (south.sub (west (n+1)))))

/-- Each coordinate of the conditional-quantile field is measurable in the sampled
boundary increments and bulk uniform levels. The measurability statement also applies
to dependent inputs, as in common-uniform couplings (`def:field`). -/
theorem ConditionalUpdate.measurable_height {μ ν : Measure ℝ} (D : ConditionalUpdate μ ν)
    {Ω : Type*} [MeasurableSpace Ω] {bottom left : ℕ → Ω → ℝ} {U : ℕ → ℕ → Ω → ℝ}
    (hb : ∀ i, Measurable (bottom i)) (hl : ∀ j, Measurable (left j))
    (hU : ∀ i j, Measurable (U i j)) (m n : ℕ) :
    Measurable (fun ω => height (fun i => bottom i ω) (fun j => left j ω)
      (fun i j => D.theta (U i j ω)) m n) :=
  LatticeGrowth.measurable_height hb hl (fun i j =>
    D.measurable_theta.comp (((hU i j).comp measurable_fst).prodMk measurable_snd)) m n

end LatticeGrowth
