import Target
import Fringe

/-! Port uniqueness and the actual induced subgraph witnessing each surviving block weight. -/

namespace Tree298.Port

open SimpleGraph Finset
open scoped Classical

variable {V : Type} (G : SimpleGraph V) (B E : Finset V)

/-- All retained exterior vertices in components incident to the block vertex `b`. -/
noncomputable def external (b : V) : Finset V :=
  E.filter fun x ↦ ∃ y : E, G.Adj b y ∧ ∃ hx : x ∈ E,
    (G.induce (E : Set V)).Reachable y ⟨x, hx⟩

noncomputable def load (b : V) := (external G E b).card

noncomputable def weight (b : B) := 1 + load G E b

/-- Each surviving internal vertex brings its own attached exterior vertices. -/
noncomputable def packet (b : V) := insert b (external G E b)

noncomputable def expanded (C : Finset B) := C.biUnion fun b ↦ packet G E b

variable {G B E}

theorem ext_subset (b : V) : external G E b ⊆ E := filter_subset _ _

/-- Removing a crossing edge leaves walks wholly on one side intact. -/
theorem reach_delete {S : Finset V} {u v : S} {a b : V}
    (hr : (G.induce (S : Set V)).Reachable u v) (h : a ∉ S ∨ b ∉ S) :
    (G.deleteEdges {s(a, b)}).Reachable u.val v.val := by
  let f : G.induce (S : Set V) →g G.deleteEdges {s(a, b)} :=
    { toFun := Subtype.val
      map_rel' := by
        intro i j hij
        apply deleteEdges_adj.mpr
        refine ⟨hij, ?_⟩
        intro he
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · exact h.elim (fun hn ↦ hn (hi ▸ i.prop)) (fun hn ↦ hn (hj ▸ j.prop))
        · exact h.elim (fun hn ↦ hn (hj ▸ j.prop)) (fun hn ↦ hn (hi ▸ i.prop)) }
  exact hr.map f

/-- Two edges between the connected block and one retained outside component coincide. -/
theorem unique_port (ht : G.IsTree) (hc : (G.induce (B : Set V)).Connected)
    (hd : Disjoint B E) {a b : B} {u v : E}
    (hau : G.Adj a u) (hbv : G.Adj b v) (hr : (G.induce (E : Set V)).Reachable u v) :
    a = b ∧ u = v := by
  have h₁ : u.val ∉ B := fun h ↦ Finset.disjoint_left.mp hd h u.prop
  have h₂ : a.val ∉ E := Finset.disjoint_left.mp hd a.prop
  by_contra hn
  have hb : (G.deleteEdges {s(a.val, u.val)}).Adj b v := by
    refine deleteEdges_adj.mpr ⟨hbv, ?_⟩
    intro he
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨h, k⟩ | ⟨h, _⟩
    · exact hn ⟨Subtype.ext h.symm, Subtype.ext k.symm⟩
    · exact h₁ (h ▸ b.prop)
  have hf := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic hau)
  exact hf ((reach_delete (hc a b) (.inr h₁)).trans
    (hb.reachable.trans (reach_delete hr.symm (.inl h₂))))

theorem ext_disjoint (ht : G.IsTree) (hc : (G.induce (B : Set V)).Connected)
    (hd : Disjoint B E) {a b : B} (hne : a ≠ b) :
    Disjoint (external G E a) (external G E b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨_, u, hau, _, hu⟩ := mem_filter.mp hx
  obtain ⟨_, v, hbv, _, hv⟩ := mem_filter.mp hy
  exact hne (unique_port ht hc hd hau hbv (hu.trans hv.symm)).1

theorem packet_disjoint (ht : G.IsTree) (hc : (G.induce (B : Set V)).Connected)
    (hd : Disjoint B E) {a b : B} (hne : a ≠ b) :
    Disjoint (packet G E a) (packet G E b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases mem_insert.mp hx with rfl | hx
  · rcases mem_insert.mp hy with h | h
    · exact hne (Subtype.ext h)
    · exact Finset.disjoint_left.mp hd a.prop (ext_subset (G := G) (E := E) b h)
  · rcases mem_insert.mp hy with rfl | hy
    · exact Finset.disjoint_left.mp hd b.prop (ext_subset (G := G) (E := E) a hx)
    · exact Finset.disjoint_left.mp (ext_disjoint ht hc hd hne) hx hy

theorem card_expanded (ht : G.IsTree) (hc : (G.induce (B : Set V)).Connected)
    (hd : Disjoint B E) (C : Finset B) :
    (expanded G B E C).card = ∑ b ∈ C, weight G B E b := by
  unfold expanded
  rw [card_biUnion]
  · apply sum_congr rfl
    intro b _
    have hn : b.val ∉ external G E b := fun h ↦ Finset.disjoint_left.mp hd b.prop (ext_subset (G := G) (E := E) b h)
    exact (card_insert_of_notMem hn).trans (Nat.add_comm _ _)
  · exact fun _ _ _ _ h ↦ packet_disjoint ht hc hd h

/-- Lift reachability when the whole source component maps into the target set. -/
theorem reach_in {U : Type} {H : SimpleGraph U} (f : H →g G) {u v : U} {T : Finset V}
    (reach : H.Reachable u v) (h : ∀ i, H.Reachable u i → f i ∈ T)
    (hu : f u ∈ T) (hv : f v ∈ T) :
    (G.induce (T : Set V)).Reachable ⟨f u, hu⟩ ⟨f v, hv⟩ := by
  obtain ⟨p⟩ := reach
  have hs : ∀ x ∈ (p.map f).support, x ∈ (T : Set V) := by
    intro x hx
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact h i (p.takeUntil i hi).reachable
  exact ⟨(p.map f).induce (T : Set V) hs⟩

theorem mem_packet (b : V) : b ∈ packet G E b := mem_insert_self _ _

theorem packet_reach {b x : V} {T : Finset V} (hx : x ∈ packet G E b)
    (h : packet G E b ⊆ T) :
    (G.induce (T : Set V)).Reachable ⟨b, h (mem_packet _)⟩ ⟨x, h hx⟩ := by
  rcases mem_insert.mp hx with rfl | hx'
  · exact .rfl
  obtain ⟨_, y, hby, _, hy⟩ := mem_filter.mp hx'
  let f : G.induce (E : Set V) →g G :=
    { toFun := Subtype.val, map_rel' := fun h ↦ h }
  have hall : ∀ i : E, (G.induce (E : Set V)).Reachable y i → f i ∈ T := by
    intro i hi
    exact h (mem_insert_of_mem (mem_filter.mpr ⟨i.prop, y, hby, i.prop, hi⟩))
  have hyT := hall y .rfl
  have hyadj : (G.induce (T : Set V)).Adj ⟨b, h (mem_packet _)⟩ ⟨f y, hyT⟩ := hby
  exact hyadj.reachable.trans (reach_in f hy hall hyT (h hx))

theorem mem_piece_iff {U : Type} [Fintype U] {H : SimpleGraph U} {a b z : U} :
    b ∈ P298.Fringe.piece H z a ↔ ∃ (ha : a ≠ z) (hb : b ≠ z),
      (H.induce {t | t ≠ z}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [P298.Fringe.piece, mem_filter, mem_univ, true_and]

/-- The internal component of a surviving vertex, in the block after deletion. -/
noncomputable def core (G : SimpleGraph V) (B : Finset V) (z a : B) : Finset B :=
  P298.Fringe.piece (G.induce (B : Set V)) z a

theorem core_mem {z a : B} (ha : a ≠ z) : a ∈ core G B z a :=
  mem_piece_iff.mpr ⟨ha, ha, .rfl⟩

theorem inside_expanded {C : Finset B} {b : B} (hb : b ∈ C) :
    packet G E b ⊆ expanded G B E C := fun _ hx ↦ mem_biUnion.mpr ⟨b, hb, hx⟩

theorem expanded_subset (z a : B) :
    expanded G B E (core G B z a) ⊆ E ∪ B.erase z.val := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp hx
  rcases mem_insert.mp hxb with rfl | he
  · obtain ⟨_, hbz, _⟩ := mem_piece_iff.mp hb
    exact mem_union_right _ (mem_erase.mpr ⟨fun h ↦ hbz (Subtype.ext h), b.prop⟩)
  · exact mem_union_left _ (ext_subset (G := G) (E := E) b he)

/-- The expanded component is connected in the original graph, with no missing vertex. -/
theorem expanded_connected {z a : B} (ha : a ≠ z) :
    (G.induce (expanded G B E (core G B z a) : Set V)).Connected := by
  let C := core G B z a
  let T := expanded G B E C
  have hall : ∀ b ∈ C, packet G E b.val ⊆ T := fun _ hb ↦ inside_expanded hb
  have haT : a.val ∈ T := hall a (core_mem ha) (mem_packet _)
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨a, haT⟩, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp (show x ∈ T from hx)
  obtain ⟨_, hbz, hr⟩ := mem_piece_iff.mp hb
  let H := (G.induce (B : Set V)).induce {t | t ≠ z}
  let f : H →g G := { toFun := fun i ↦ i.val.val, map_rel' := fun h ↦ h }
  have hmap : ∀ i, H.Reachable ⟨a, ha⟩ i → f i ∈ T := by
    intro i hi
    have hm : i.val ∈ C := mem_piece_iff.mpr ⟨ha, i.prop, hi⟩
    exact hall _ hm (mem_packet _)
  exact (reach_in f hr hmap haT (hall b hb (mem_packet _))).trans
    (packet_reach hxb (hall b hb))

/-- Real legal retained sets give legal weighted deletions of the old block. -/
theorem old_legal (ht : G.IsTree) (hc : (G.induce (B : Set V)).Connected)
    (hd : Disjoint B E) (z : B) (hs : Tree298.Legal G (E ∪ B.erase z.val)) :
    P298.Fringe.Legal (G.induce (B : Set V)) (weight G B E) z := by
  intro a ha
  have h := hs _ (expanded_subset (G := G) z a) (expanded_connected ha)
  rw [card_expanded ht hc hd] at h
  exact h

/-- All exterior vertices counted by a retained outside component meeting the block. -/
noncomputable def touched (G : SimpleGraph V) (B E : Finset V) := B.biUnion (external G E)

/-- Defects whose actual retained set is legal. -/
noncomputable def choices (G : SimpleGraph V) (B E : Finset V) : Finset B :=
  univ.filter fun z : B ↦ Tree298.Legal G (E ∪ B.erase z.val)

theorem mem_choices {z : B} : z ∈ choices G B E ↔ Tree298.Legal G (E ∪ B.erase z.val) := by
  simp only [choices, mem_filter, mem_univ, true_and]

theorem touched_card (ht : G.IsTree) (hc : (G.induce (B : Set V)).Connected)
    (hd : Disjoint B E) : (touched G B E).card = ∑ b : B, load G E b := by
  have he : touched G B E = univ.biUnion (fun b : B ↦ external G E b.val) := by
    ext x
    simp [touched]
  rw [he, card_biUnion]
  · rfl
  · exact fun _ _ _ _ h ↦ ext_disjoint ht hc hd h

/-- The legal choices of the original block satisfy formula (3) with the actual outside load. -/
theorem old_bound (ht : G.IsTree) (hc : (G.induce (B : Set V)).Connected)
    (hd : Disjoint B E) (hB : B.card = 5) :
    (choices G B E).card ≤ 1 + (4 - (touched G B E).card) := by
  have htB : (G.induce (B : Set V)).IsTree := ⟨hc, ht.isAcyclic.induce _⟩
  have hn : Fintype.card B = 5 := (Fintype.card_coe B).trans hB
  have hi : choices G B E ⊆ P298.Fringe.legalSet (G.induce (B : Set V)) (weight G B E) := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _, old_legal ht hc hd z (mem_choices.mp hz)⟩
  rw [touched_card ht hc hd]
  exact (card_le_card hi).trans (P298.Fringe.loaded_bound htB hn (fun b ↦ load G E b))

end Tree298.Port
