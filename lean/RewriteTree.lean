import Wire
import Packing

namespace Tree298.Port
open SimpleGraph Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} (f : Fin 5 ↪ V)

theorem block_walk {H : SimpleGraph V}
    (step : ∀ i j : Fin 5, i.val + 1 = j.val → H.Adj (f i) (f j)) :
    (H.induce (block f : Set V)).Connected := by
  let u (i : Fin 5) : (block f : Set V) := ⟨f i,mem_block f i⟩
  have hr (i : Fin 5) : (H.induce (block f : Set V)).Reachable (u 0) (u i) := by
    obtain ⟨n,hn⟩ := i
    induction n with
    | zero => exact .rfl
    | succ n ih =>
      have e : (H.induce (block f : Set V)).Adj (u ⟨n,by omega⟩) (u ⟨n+1,hn⟩) :=
        step _ _ rfl
      exact (ih (by omega)).trans e.reachable
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨u 0, ?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp (show x ∈ block f from hx)
  exact hr i

theorem wire_step (i j : Fin 5) (h : i.val + 1 = j.val) :
    (rewire G f).Adj (f i) (f j) :=
  .inr (.inr (.inr ⟨i,j,rfl,rfl,.inl h⟩))

theorem wire_connected (hc : G.Connected) : (rewire G f).Connected := by
  have hr (x : V) (hx : x ∈ block f) : (rewire G f).Reachable (f 0) x :=
    ((block_walk f (wire_step (G := G) f)) ⟨_,mem_block f 0⟩ ⟨x,hx⟩).map
      (Embedding.induce (block f : Set V)).toHom
  have hed (x y : V) (e : G.Adj x y) : (rewire G f).Reachable x y := by
    by_cases hx : x ∈ block f
    · by_cases hy : y ∈ block f
      · exact (hr _ hx).symm.trans (hr _ hy)
      have h : (rewire G f).Adj (f 0) y := .inr (.inl ⟨rfl,hy,x,hx,e⟩)
      exact (hr _ hx).symm.trans h.reachable
    by_cases hy : y ∈ block f
    · have h : (rewire G f).Adj (f 0) x := .inr (.inl ⟨rfl,hx,y,hy,e.symm⟩)
      exact h.symm.reachable.trans (hr _ hy)
    exact (show (rewire G f).Adj x y from .inl ⟨hx,hy,e⟩).reachable
  refine (connected_iff _).mpr ⟨?_,hc.nonempty⟩
  intro x y
  have hr' := (reachable_iff_reflTransGen ..).mp (hc x y)
  induction hr' with
  | refl => exact .rfl
  | tail _ ha ih => exact ih.trans (hed _ _ ha)

theorem wire_tree [Fintype V] (hG : G.IsTree)
    (hc : (G.induce (block f : Set V)).Connected) : (rewire G f).IsTree := by
  let B := block f
  let H := G.induce (B : Set V)
  let I := H.edgeFinset.image (Sym2.map (Subtype.val : ↥(B : Set V) → V))
  have hi : I ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    induction z using Sym2.inductionOn with
    | _ x y => exact mem_edgeFinset.mpr (show G.Adj x.val y.val from mem_edgeFinset.mp hz)
  have hsize : 4 ≤ I.card := by
    unfold I
    rw [card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    have h := hc.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at h
    change Fintype.card ↥(block f) ≤ H.edgeFinset.card + 1 at h
    rw [Fintype.card_coe, card_block] at h
    omega
  have extedge {x y : V} (e : G.Adj x y) (hy : y ∉ block f) :
      s(x,y) ∈ G.edgeFinset \ I := by
    refine mem_sdiff.mpr ⟨mem_edgeFinset.mpr e,?_⟩
    intro hz
    obtain ⟨z,_,he⟩ := mem_image.mp hz
    induction z using Sym2.inductionOn with
    | _ a b =>
      rw [Sym2.map_mk, Sym2.eq_iff] at he
      rcases he with ⟨_,h⟩ | ⟨h,_⟩
      · exact hy (h ▸ b.property)
      · exact hy (h ▸ a.property)
  let d (x : V) := if x ∈ block f then f 0 else x
  let L := (G.edgeFinset \ I).image (Sym2.map d)
  let R := univ.image (fun i : Fin 4 ↦ s(f i.castSucc,f i.succ))
  have path {i j : Fin 5} (h : i.val + 1 = j.val) : s(f i,f j) ∈ R := by
    let k : Fin 4 := ⟨i.val,by omega⟩
    have hi : k.castSucc = i := Fin.ext rfl
    have hj : k.succ = j := Fin.ext h
    exact mem_image.mpr ⟨k,mem_univ _,by rw [hi,hj]⟩
  have cross {y : V} (hy : y ∉ block f) (h : ∃ t ∈ block f, G.Adj t y) :
      s(f 0,y) ∈ L := by
    obtain ⟨t,ht,e⟩ := h
    exact mem_image.mpr ⟨_,extedge e hy,by simp [d,ht,hy]⟩
  have sub : (rewire G f).edgeFinset ⊆ L ∪ R := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeFinset,mem_edgeSet,rewire_adj] at he
      apply mem_union.mpr
      rcases he with ⟨hx,hy,e⟩ | ⟨rfl,hy,h⟩ | ⟨rfl,hx,h⟩ | ⟨i,j,rfl,rfl,h|h⟩
      · exact .inl (mem_image.mpr ⟨_,extedge e hy,by simp [d,hx,hy]⟩)
      · exact .inl (cross hy h)
      · rw [Sym2.eq_swap]
        exact .inl (cross hx h)
      · exact .inr (path h)
      · rw [Sym2.eq_swap]
        exact .inr (path h)
  have ht := wire_connected f hG.connected
  refine isTree_iff_connected_and_card.mpr ⟨ht, le_antisymm ?_ ht.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, ← hG.card_edgeFinset]
  have hl : L.card ≤ (G.edgeFinset \ I).card := card_image_le
  have hr : R.card ≤ 4 := card_image_le.trans (by simp)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card hi
  omega

end Tree298.Port
