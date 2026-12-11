module

public import LatticeGrowth.Model.BoundaryInputs
public import LatticeGrowth.Model.CellIdeal
import Mathlib.Order.Monotone.Basic

/-! # Down-right paths and finite frontiers

The indices of an edge refer to its left or lower endpoint. A path can be finite,
one-sided or two-sided. The separation of earlier and later edges also describes
subcollections with gaps. Any finite subcollection lies on the frontier of the
union of the rectangles southwest of its edges.
-/

public section

namespace LatticeGrowth

/-- Edges traversed eastward or southward in `prop:down-right`. Vertical increments
always have their positive (northward) orientation when evaluated on a height field. -/
inductive DownRightEdge where
  | east (i j : ℕ)
  | down (i j : ℕ)
  deriving DecidableEq

namespace DownRightEdge

@[expose] def start : DownRightEdge → ℕ × ℕ
  | .east i j => (i,j)
  | .down i j => (i,j+1)

@[expose] def finish : DownRightEdge → ℕ × ℕ
  | .east i j => (i+1,j)
  | .down i j => (i,j)

/-- Every horizontal frontier edge is indexed by its column, and every vertical
frontier edge by its row. -/
@[expose] def site : DownRightEdge → InputSite
  | .east i _ => .bottom i
  | .down _ j => .left j

@[expose] def OnFrontier (S : Finset (ℕ × ℕ)) : DownRightEdge → Prop
  | .east i j => j = colHeight S i
  | .down i j => i = rowWidth S j

/-- The second edge starts weakly southeast of the first edge's endpoint. -/
@[expose] def Before (a b : DownRightEdge) : Prop :=
  a.finish.1 ≤ b.start.1 ∧ b.start.2 ≤ a.finish.2

private theorem start_finish (e : DownRightEdge) :
    e.start.1 ≤ e.finish.1 ∧ e.finish.2 ≤ e.start.2 := by
  cases e <;> simp [start, finish]

theorem Before.trans {a b c : DownRightEdge} (hab : a.Before b) (hbc : b.Before c) :
    a.Before c :=
  ⟨le_trans hab.1 (le_trans (start_finish b).1 hbc.1),
   le_trans hbc.2 (le_trans (start_finish b).2 hab.2)⟩

private instance : IsTrans DownRightEdge Before := ⟨fun _ _ _ => Before.trans⟩

theorem before_of_join {a b : DownRightEdge} (h : a.finish = b.start) : a.Before b := by
  simp [Before, h]

private theorem Before.site_ne {a b : DownRightEdge} (h : a.Before b) : a.site ≠ b.site := by
  cases a <;> cases b <;> simp_all [Before, start, finish, site] <;> omega

private def rectangle (e : DownRightEdge) : Finset (ℕ × ℕ) :=
  Finset.range e.finish.1 ×ˢ Finset.range e.start.2

private theorem mem_rectangle (e : DownRightEdge) (i j : ℕ) :
    (i,j) ∈ e.rectangle ↔ i < e.finish.1 ∧ j < e.start.2 := by
  simp [rectangle]

end DownRightEdge

variable {ι : Type*} [LinearOrder ι] {e : ι → DownRightEdge}

/-- An ordered family along a deterministic down-right path (`prop:down-right`).
It may contain only a subsequence of the path's edges. -/
@[expose] def IsDownRightFamily (e : ι → DownRightEdge) : Prop :=
  ∀ a b, a < b → (e a).Before (e b)

namespace IsDownRightFamily

/-- Consecutive nearest-neighbor edges give a down-right family along an infinite ray. -/
theorem of_nat_adjacent {e : ℕ → DownRightEdge} (h : ∀ a, (e a).finish = (e (a+1)).start) :
    IsDownRightFamily e :=
  fun _ _ hab => Nat.rel_of_forall_rel_succ_of_lt DownRightEdge.Before
    (fun n => DownRightEdge.before_of_join (h n)) hab

/-- The same criterion applies to paths indexed in both directions. -/
theorem of_int_adjacent {e : ℤ → DownRightEdge} (h : ∀ a, (e a).finish = (e (a+1)).start) :
    IsDownRightFamily e :=
  fun _ _ hab => Int.rel_of_forall_rel_succ_of_lt DownRightEdge.Before
    (fun n => DownRightEdge.before_of_join (h n)) hab

/-- A finite sequence of joined nearest-neighbor edges satisfies the separation property. -/
theorem of_fin_adjacent {n : ℕ} {e : Fin n → DownRightEdge}
    (h : ∀ a b : Fin n, b.val = a.val + 1 → (e a).finish = (e b).start) :
    IsDownRightFamily e := by
  have aux (i j : ℕ) (hij : i < j) : ∀ hj : j < n,
      (e ⟨i, by omega⟩).Before (e ⟨j,hj⟩) := by
    induction hij with
    | refl => exact fun _ => DownRightEdge.before_of_join (h _ _ rfl)
    | step hij ih => exact fun hj => (ih (by omega)).trans (DownRightEdge.before_of_join (h _ _ rfl))
  exact fun a b hab => aux a.val b.val hab b.isLt

theorem injective_site (h : IsDownRightFamily e) : Function.Injective (fun a => (e a).site) := by
  intro a b hab
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact ((h a b hlt).site_ne hab).elim
  · exact heq
  · exact ((h b a hgt).site_ne hab.symm).elim

/-- A finite set of edges selected from any down-right path fits on a single frontier.
The ideal is the union of the southwest rectangles of the selected edges. -/
theorem exists_frontier (h : IsDownRightFamily e) (t : Finset ι) :
    ∃ S, IsCellIdeal S ∧ ∀ a ∈ t, (e a).OnFrontier S := by
  classical
  let S := t.biUnion (fun a => (e a).rectangle)
  have mem (i j : ℕ) : (i,j) ∈ S ↔ ∃ a ∈ t, i < (e a).finish.1 ∧ j < (e a).start.2 := by
    simp [S, DownRightEdge.mem_rectangle]
  have ideal : IsCellIdeal S := by
    rintro ⟨i,j⟩ hij ⟨k,l⟩ hk hl
    obtain ⟨a, ha, hx, hy⟩ := (mem i j).mp hij
    exact (mem k l).mpr ⟨a, ha, lt_of_le_of_lt hk hx, lt_of_le_of_lt hl hy⟩
  refine ⟨S, ideal, ?_⟩
  intro a ha
  have exterior : ((e a).start.1, (e a).finish.2) ∉ S := by
    intro hin
    obtain ⟨b, _, hx, hy⟩ := (mem _ _).mp hin
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact (not_lt_of_ge (h a b hab).2) hy
    · cases he : e a <;> simp [he, DownRightEdge.start, DownRightEdge.finish] at hx hy
    · exact (not_lt_of_ge (h b a hba).1) hx
  cases he : e a with
  | east i j =>
    change j = colHeight S i
    rw [he] at exterior
    change (i,j) ∉ S at exterior
    have hu := mt (ideal.mem_iff_lt_colHeight i j).mpr exterior
    have hl : ∀ k < j, k < colHeight S i := by
      intro k hk
      apply (ideal.mem_iff_lt_colHeight i k).mp
      exact (mem i k).mpr ⟨a, ha, by simp [he, DownRightEdge.finish], by simpa [he, DownRightEdge.start] using hk⟩
    exact Nat.le_antisymm (le_of_not_gt (fun hlt => lt_irrefl _ (hl _ hlt))) (le_of_not_gt hu)
  | down i j =>
    change i = rowWidth S j
    rw [he] at exterior
    change (i,j) ∉ S at exterior
    have hu := mt (ideal.mem_iff_lt_rowWidth i j).mpr exterior
    have hl : ∀ k < i, k < rowWidth S j := by
      intro k hk
      apply (ideal.mem_iff_lt_rowWidth k j).mp
      exact (mem k j).mpr ⟨a, ha, by simpa [he, DownRightEdge.finish] using hk, by simp [he, DownRightEdge.start]⟩
    exact Nat.le_antisymm (le_of_not_gt (fun hlt => lt_irrefl _ (hl _ hlt))) (le_of_not_gt hu)

end IsDownRightFamily
end LatticeGrowth
