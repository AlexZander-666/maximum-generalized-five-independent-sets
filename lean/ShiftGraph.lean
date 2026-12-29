import Packing

/-! Move all branches of v except the edge uv to u. -/

namespace Tree298
open SimpleGraph
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {u v : V}

/-- The edge uv remains. All other edges incident with v move to u. -/
def shift (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := (x = u ∧ y = v ∧ u ≠ v) ∨ (x = v ∧ y = u ∧ u ≠ v) ∨
    (x ≠ v ∧ y ≠ v ∧ G.Adj x y) ∨
    (x = u ∧ y ≠ u ∧ G.Adj v y) ∨ (y = u ∧ x ≠ u ∧ G.Adj v x)
  symm := by
    constructor
    intro x y h
    have hsym := @SimpleGraph.Adj.symm V G x y
    grind
  loopless := by
    constructor
    intro x
    have hn := G.loopless.irrefl x
    grind

theorem shift_adj (x y : V) : (shift G u v).Adj x y ↔
    (x = u ∧ y = v ∧ u ≠ v) ∨ (x = v ∧ y = u ∧ u ≠ v) ∨
    (x ≠ v ∧ y ≠ v ∧ G.Adj x y) ∨
    (x = u ∧ y ≠ u ∧ G.Adj v y) ∨ (y = u ∧ x ≠ u ∧ G.Adj v x) := Iff.rfl

theorem shift_keep (h : G.Adj u v) : (shift G u v).Adj u v :=
  (shift_adj ..).mpr (.inl ⟨rfl, rfl, h.ne⟩)

theorem shift_leaf (h : G.Adj u v) (x : V) :
    (shift G u v).Adj v x ↔ x = u := by
  rw [shift_adj]
  have := h.ne
  grind

theorem shift_center (h : G.Adj u v) (x : V) :
    (shift G u v).Adj u x ↔ G.Adj u x ∨ (x ≠ u ∧ G.Adj v x) := by
  rw [shift_adj]
  have := h.ne
  grind

theorem shift_outside (x y : V) (hx : x ≠ u) (hy : y ≠ u) (hx' : x ≠ v) (hy' : y ≠ v) :
    (shift G u v).Adj x y ↔ G.Adj x y := by
  rw [shift_adj]
  grind

theorem shift_connected (hG : G.Connected) (h : G.Adj u v) : (shift G u v).Connected := by
  have hed : ∀ x y, G.Adj x y → (shift G u v).Reachable x y := by
    intro x y e
    by_cases hx : x = v
    · subst x
      by_cases hy : y = u
      · subst y
        exact (shift_keep h).symm.reachable
      exact (shift_keep h).symm.reachable.trans
        (((shift_center h y).mpr (.inr ⟨hy, e⟩)).reachable)
    by_cases hy : y = v
    · subst y
      by_cases hxu : x = u
      · subst x
        exact (shift_keep h).reachable
      exact (((shift_center h x).mpr (.inr ⟨hxu, e.symm⟩)).symm.reachable).trans
        (shift_keep h).reachable
    exact ((shift_adj ..).mpr (.inr (.inr (.inl ⟨hx, hy, e⟩)))).reachable
  refine (connected_iff _).mpr ⟨?_, hG.nonempty⟩
  intro x y
  have hr := (reachable_iff_reflTransGen ..).mp (hG x y)
  induction hr with
  | refl => exact .rfl
  | tail _ ha ih => exact ih.trans (hed _ _ ha)

theorem shift_tree [Fintype V] (hG : G.IsTree) (h : G.Adj u v) : (shift G u v).IsTree := by
  have hc := shift_connected hG.connected h
  let f : Sym2 V → Sym2 V := fun e ↦
    if e = s(u, v) then e else Sym2.map (fun z ↦ if z = v then u else z) e
  have hs : (shift G u v).edgeFinset ⊆ G.edgeFinset.image f := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet, shift_adj] at he
      apply Finset.mem_image.mpr
      rcases he with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨hx, hy, e⟩ | ⟨rfl, hy, e⟩ | ⟨rfl, hx, e⟩
      · exact ⟨s(x, y), mem_edgeFinset.mpr h, by simp [f]⟩
      · exact ⟨s(y, x), mem_edgeFinset.mpr h, by simp [f]⟩
      · exact ⟨s(x, y), mem_edgeFinset.mpr e, by simp [f, hx, hy]⟩
      · refine ⟨s(v, y), mem_edgeFinset.mpr e, ?_⟩
        simp [f, hy, e.ne', h.ne']
      · refine ⟨s(v, x), mem_edgeFinset.mpr e, ?_⟩
        simp [f, hx, e.ne', h.ne']
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card,
    ← hG.card_edgeFinset]
  exact Nat.add_le_add_right ((Finset.card_le_card hs).trans Finset.card_image_le) 1

end Tree298
