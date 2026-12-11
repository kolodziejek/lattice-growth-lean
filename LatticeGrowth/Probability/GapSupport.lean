module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Order.Compact

/-!
# Measurable selection on attainable gaps

For the supported conditional kernel in `eq:sigma-v`, a gap on an exceptional fiber
still needs an admissible horizontal increment. Compact truncations of the first
support give closed sets of attainable gaps. On each truncation choose the least
admissible increment and use the first feasible truncation.
-/

public section

open Set MeasureTheory
open scoped Pointwise

namespace LatticeGrowth

/-- The gap support in `eq:sigma-v`, before taking a closure. -/
def gapSet (A B : Set ℝ) : Set ℝ := {v | ∃ x ∈ A, x - v ∈ B}

/-- The gap set is the exact image of the product supports under subtraction. -/
theorem gapSet_eq_image_sub (A B : Set ℝ) :
    gapSet A B = (fun p : ℝ × ℝ => p.1 - p.2) '' (A ×ˢ B) := by
  ext v
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨(x, x - v), ⟨hx, hy⟩, by simp⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨x, hx, by simpa using hy⟩

private theorem isClosed_gapSet_of_isCompact {K B : Set ℝ} (hK : IsCompact K)
    (hB : IsClosed B) : IsClosed (gapSet K B) := by
  have heq : gapSet K B = K + (-B) := by
    ext v
    constructor
    · rintro ⟨x, hx, hy⟩
      exact ⟨x, hx, -(x - v), by simpa using hy, by simp⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, hx, by simpa using hy⟩
  rw [heq]
  exact hB.neg.add_left_of_isCompact hK

private def truncate (A : Set ℝ) (n : ℕ) : Set ℝ := Icc (-(n : ℝ)) (n : ℝ) ∩ A

private theorem isCompact_truncate {A : Set ℝ} (hA : IsClosed A) (n : ℕ) :
    IsCompact (truncate A n) := isCompact_Icc.inter_right hA

private theorem gapSet_eq_iUnion (A B : Set ℝ) :
    gapSet A B = ⋃ n : ℕ, gapSet (truncate A n) B := by
  ext v
  constructor
  · rintro ⟨x, hx, hy⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.mpr ⟨n, x, ⟨abs_le.mp hn, hx⟩, hy⟩
  · intro h
    obtain ⟨n, x, hx, hy⟩ := mem_iUnion.mp h
    exact ⟨x, hx.2, hy⟩

/-- Attainable differences of two closed real sets form a Borel set. -/
theorem measurableSet_gapSet {A B : Set ℝ} (hA : IsClosed A) (hB : IsClosed B) :
    MeasurableSet (gapSet A B) := by
  rw [gapSet_eq_iUnion]
  exact MeasurableSet.iUnion fun n =>
    (isClosed_gapSet_of_isCompact (isCompact_truncate hA n) hB).measurableSet

private def fiber (K B : Set ℝ) (v : ℝ) : Set ℝ := K ∩ (fun x => x - v) ⁻¹' B

private noncomputable def compactSelector (K B : Set ℝ) (v : ℝ) : ℝ :=
  open Classical in if v ∈ gapSet K B then sInf (fiber K B v) else 0

private theorem compactSelector_isLeast {K B : Set ℝ} (hK : IsCompact K) (hB : IsClosed B)
    {v : ℝ} (hv : v ∈ gapSet K B) :
    IsLeast (fiber K B v) (compactSelector K B v) := by
  classical
  simp only [compactSelector, hv, ↓reduceIte]
  obtain ⟨x, hx, hy⟩ := hv
  exact (hK.inter_right (hB.preimage (continuous_id.sub continuous_const))).isLeast_sInf
    ⟨x, hx, hy⟩

private theorem measurable_compactSelector {K B : Set ℝ} (hK : IsCompact K) (hB : IsClosed B) :
    Measurable (compactSelector K B) := by
  classical
  apply measurable_of_Iic
  intro t
  have ht : compactSelector K B ⁻¹' Iic t = gapSet (K ∩ Iic t) B ∪
      (if 0 ≤ t then (gapSet K B)ᶜ else ∅) := by
    ext v
    change compactSelector K B v ≤ t ↔ _
    by_cases hv : v ∈ gapSet K B
    · have hmin := compactSelector_isLeast hK hB hv
      constructor
      · intro h
        exact Or.inl ⟨_, ⟨hmin.1.1, h⟩, hmin.1.2⟩
      · rintro (⟨x, ⟨hx, hxt⟩, hy⟩ | he)
        · exact (hmin.2 ⟨hx, hy⟩).trans hxt
        · split at he <;> simp_all
    · have hnone : v ∉ gapSet (K ∩ Iic t) B := by
        rintro ⟨x, hx, hy⟩
        exact hv ⟨x, hx.1, hy⟩
      by_cases ht : 0 ≤ t <;> simp [compactSelector, hv, ht, hnone]
  rw [ht]
  apply (isClosed_gapSet_of_isCompact (hK.inter_right isClosed_Iic) hB).measurableSet.union
  split
  · exact (isClosed_gapSet_of_isCompact hK hB).measurableSet.compl
  · exact MeasurableSet.empty

/-- A Borel horizontal increment on every attainable fiber of the gap map (`eq:sigma-v`). -/
theorem exists_measurable_gapSelector {A B : Set ℝ} (hA : IsClosed A) (hB : IsClosed B) :
    ∃ f : ℝ → ℝ, Measurable f ∧ ∀ v ∈ gapSet A B, f v ∈ A ∧ f v - v ∈ B := by
  classical
  let p := fun (n : ℕ) (v : ℝ) => v ∈ gapSet (truncate A n) B ∨ v ∉ gapSet A B
  have hex (v : ℝ) : ∃ n, p n v := by
    by_cases h : v ∈ gapSet A B
    · rw [gapSet_eq_iUnion] at h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr h⟩
  refine ⟨fun v => compactSelector (truncate A (Nat.find (hex v))) B v, ?_, ?_⟩
  · apply Measurable.find (f := fun n => compactSelector (truncate A n) B) (p := p) (h := hex)
    · exact fun n => measurable_compactSelector (isCompact_truncate hA n) hB
    · exact fun n => (isClosed_gapSet_of_isCompact (isCompact_truncate hA n) hB).measurableSet.union
        (measurableSet_gapSet hA hB).compl
  · intro v hv
    have hn : v ∈ gapSet (truncate A (Nat.find (hex v))) B :=
      (Nat.find_spec (hex v)).resolve_right (not_not_intro hv)
    have hmem := (compactSelector_isLeast (isCompact_truncate hA _) hB hn).1
    exact ⟨hmem.1.2, hmem.2⟩

end LatticeGrowth
