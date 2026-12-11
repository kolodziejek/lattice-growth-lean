module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card

/-! # Finite cell ideals below a down-right frontier

A finite set of cells swept out by corner replacements in `prop:down-right` is a
lower set for the coordinatewise order. Its column heights and row widths locate
the horizontal and vertical edges of the frontier.
-/

public section

namespace LatticeGrowth

/-- A finite collection of cells containing every cell weakly southwest of each member. -/
@[expose] def IsCellIdeal (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, ∀ q : ℕ × ℕ, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ S

/-- Number of cells in column `i`. For an ideal this is the height of its horizontal edge. -/
@[expose] def colHeight (S : Finset (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (S.filter (fun p => p.1 = i)).card

/-- Number of cells in row `j`. For an ideal this is the abscissa of its vertical edge. -/
@[expose] def rowWidth (S : Finset (ℕ × ℕ)) (j : ℕ) : ℕ :=
  (S.filter (fun p => p.2 = j)).card

@[simp] theorem colHeight_empty (i : ℕ) : colHeight ∅ i = 0 := by simp [colHeight]

@[simp] theorem rowWidth_empty (j : ℕ) : rowWidth ∅ j = 0 := by simp [rowWidth]

theorem colHeight_insert {S : Finset (ℕ × ℕ)} {i j : ℕ} (h : (i,j) ∉ S) (k : ℕ) :
    colHeight (insert (i,j) S) k = if k = i then colHeight S k + 1 else colHeight S k := by
  by_cases hk : k = i
  · subst k
    simp [colHeight, Finset.filter_insert, h]
  · simp [colHeight, Finset.filter_insert, hk, Ne.symm hk]

theorem rowWidth_insert {S : Finset (ℕ × ℕ)} {i j : ℕ} (h : (i,j) ∉ S) (k : ℕ) :
    rowWidth (insert (i,j) S) k = if k = j then rowWidth S k + 1 else rowWidth S k := by
  by_cases hk : k = j
  · subst k
    simp [rowWidth, Finset.filter_insert, h]
  · simp [rowWidth, Finset.filter_insert, hk, Ne.symm hk]

/-- A finite initial segment along an injectively indexed line consists of the
indices strictly smaller than its cardinality. -/
private theorem mem_line_iff {α : Type*} [DecidableEq α] (T : Finset α) (f : ℕ → α)
    (hinj : Function.Injective f) (hcover : ∀ a ∈ T, ∃ k, a = f k)
    (hlower : ∀ k, f k ∈ T → ∀ l ≤ k, f l ∈ T) (n : ℕ) :
    f n ∈ T ↔ n < T.card := by
  have card (b : ℕ) : ((Finset.range b).image f).card = b := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  constructor
  · intro hn
    have hsub : (Finset.range (n+1)).image f ⊆ T := by
      intro a ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      exact hlower n hn k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    simpa only [card, Nat.succ_le_iff] using Finset.card_le_card hsub
  · intro h
    by_contra hn
    have hsub : T ⊆ (Finset.range n).image f := by
      intro a ha
      obtain ⟨k, rfl⟩ := hcover a ha
      apply Finset.mem_image_of_mem
      exact Finset.mem_range.mpr (lt_of_not_ge fun hkn => hn (hlower k ha n hkn))
    have hle := Finset.card_le_card hsub
    rw [card] at hle
    omega

theorem IsCellIdeal.mem_iff_lt_colHeight {S : Finset (ℕ × ℕ)} (h : IsCellIdeal S) (i j : ℕ) :
    (i,j) ∈ S ↔ j < colHeight S i := by
  let T := S.filter (fun p => p.1 = i)
  have hc : ∀ p ∈ T, ∃ k, p = (i,k) := by
    rintro ⟨x,y⟩ hp
    exact ⟨y, Prod.ext (Finset.mem_filter.mp hp).2 rfl⟩
  have hl : ∀ k, (i,k) ∈ T → ∀ l ≤ k, (i,l) ∈ T := by
    intro k hk l hl
    exact Finset.mem_filter.mpr ⟨h (i,k) (Finset.mem_filter.mp hk).1 (i,l) le_rfl hl, rfl⟩
  simpa only [T, Finset.mem_filter, and_true, colHeight] using
    mem_line_iff T (Prod.mk i) (fun _ _ h' => congrArg Prod.snd h') hc hl j

theorem IsCellIdeal.mem_iff_lt_rowWidth {S : Finset (ℕ × ℕ)} (h : IsCellIdeal S) (i j : ℕ) :
    (i,j) ∈ S ↔ i < rowWidth S j := by
  let T := S.filter (fun p => p.2 = j)
  have hc : ∀ p ∈ T, ∃ k, p = (k,j) := by
    rintro ⟨x,y⟩ hp
    exact ⟨x, Prod.ext rfl (Finset.mem_filter.mp hp).2⟩
  have hl : ∀ k, (k,j) ∈ T → ∀ l ≤ k, (l,j) ∈ T := by
    intro k hk l hl
    exact Finset.mem_filter.mpr ⟨h (k,j) (Finset.mem_filter.mp hk).1 (l,j) hl le_rfl, rfl⟩
  simpa only [T, Finset.mem_filter, and_true, rowWidth] using
    mem_line_iff T (fun k => (k,j)) (fun _ _ h' => congrArg Prod.fst h') hc hl i

/-- For the frontier induction in `prop:down-right`, every finite ideal is generated
from the axes by inserting a cell whose south and west edges are on the current
frontier. Both coordinates of the corner are supplied to the induction step. -/
theorem IsCellIdeal.induction_on {P : Finset (ℕ × ℕ) → Prop} {S : Finset (ℕ × ℕ)}
    (hS : IsCellIdeal S) (empty : P ∅)
    (step : ∀ T, IsCellIdeal T → ∀ i j, (i,j) ∉ T → colHeight T i = j → rowWidth T j = i →
      P T → P (insert (i,j) T)) : P S := by
  revert hS
  refine Finset.eraseInduction (p := fun S => IsCellIdeal S → P S) ?_ S
  intro S ih hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact empty
  obtain ⟨⟨i,j⟩, hij, hmax⟩ := S.exists_max_image (fun p => p.1 + p.2) hne
  let T := S.erase (i,j)
  have hT : IsCellIdeal T := by
    rintro ⟨x,y⟩ hp ⟨a,b⟩ hax hby
    obtain ⟨hneq, hxy⟩ := Finset.mem_erase.mp hp
    apply Finset.mem_erase.mpr
    refine ⟨?_, hS (x,y) hxy (a,b) hax hby⟩
    rintro heq
    cases heq
    have hsum : x + y ≤ i + j := hmax (x,y) hxy
    change i ≤ x at hax
    change j ≤ y at hby
    exact hneq (Prod.ext (by omega) (by omega))
  have hmiss : (i,j) ∉ T := Finset.notMem_erase _ _
  have hrest : insert (i,j) T = S := Finset.insert_erase hij
  have hc := (hS.mem_iff_lt_colHeight i j).mp hij
  have hr := (hS.mem_iff_lt_rowWidth i j).mp hij
  have hc' := mt (hT.mem_iff_lt_colHeight i j).mpr hmiss
  have hr' := mt (hT.mem_iff_lt_rowWidth i j).mpr hmiss
  rw [← hrest, colHeight_insert hmiss, ite_eq_left rfl] at hc
  rw [← hrest, rowWidth_insert hmiss, ite_eq_left rfl] at hr
  rw [← hrest]
  exact step T hT i j hmiss (by omega) (by omega) (ih (i,j) hij hT)

end LatticeGrowth
