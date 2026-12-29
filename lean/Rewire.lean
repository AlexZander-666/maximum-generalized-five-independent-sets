import Port
import Wire
import Mathlib.Order.Interval.Finset.Fin

/-! A legal exterior assignment extends to all indicated prefix lengths on the new path. -/
namespace Tree298.Port

open SimpleGraph Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {f : Fin 5 ↪ V} {B E D : Finset V}

/-- Propagate membership from a vertex throughout a connected induced subgraph. -/
theorem span (hD : (G.induce (D : Set V)).Connected) {A : Finset V} {a : V}
    (ha : a ∈ D) (haA : a ∈ A)
    (step : ∀ u ∈ D, ∀ v ∈ D, G.Adj u v → u ∈ A → v ∈ A) : D ⊆ A := by
  intro x hx
  have hr := hD ⟨a, ha⟩ ⟨x, hx⟩
  rw [reachable_iff_reflTransGen] at hr
  have aux : ∀ i : D, Relation.ReflTransGen (G.induce (D : Set V)).Adj ⟨a, ha⟩ i → i.val ∈ A := by
    intro i hi
    induction hi with
    | refl => exact haA
    | @tail u v _ huv ih => exact step u u.prop v v.prop huv ih
  exact aux _ hr

theorem touched_subset : touched G B E ⊆ E := by
  intro x hx
  obtain ⟨b, _, hb⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp hb).1

theorem touched_of_adj {b v : V} (hb : b ∈ B) (hv : v ∈ E) (he : G.Adj b v) :
    v ∈ touched G B E := by
  exact mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hv, ⟨v, hv⟩, he, hv, .rfl⟩⟩

theorem touched_adj {u v : V} (hu : u ∈ touched G B E) (hv : v ∈ E) (he : G.Adj u v) :
    v ∈ touched G B E := by
  obtain ⟨b, hb, hbu⟩ := mem_biUnion.mp hu
  obtain ⟨_, y, hby, huE, hr⟩ := mem_filter.mp hbu
  have ha : (G.induce (E : Set V)).Adj ⟨u, huE⟩ ⟨v, hv⟩ := he
  exact mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hv, y, hby, hv, hr.trans ha.reachable⟩⟩

/-- Outside the block every new edge was already present. -/
theorem adj_out {u v : V} (hu : u ∉ block f) (hv : v ∉ block f)
    (he : (rewire G f).Adj u v) : G.Adj u v := by
  rcases he with ⟨_, _, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨i, _, rfl, _⟩
  · exact h
  · exact (hu (mem_block _ 0)).elim
  · exact (hv (mem_block _ 0)).elim
  · exact (hu (mem_block _ i)).elim

/-- Away from the head, a block vertex can only see the rest of the block. -/
theorem adj_internal {u v : V} (hu : u ∈ block f) (h0 : u ≠ f 0)
    (he : (rewire G f).Adj u v) : v ∈ block f := by
  rcases he with ⟨hn, _⟩ | ⟨hh, _⟩ | ⟨rfl, _⟩ | ⟨_, j, _, rfl, _⟩
  · exact (hn hu).elim
  · exact (h0 hh).elim
  · exact mem_block _ 0
  · exact mem_block _ j

noncomputable def before (f : Fin 5 ↪ V) (x : Fin 5) := (Finset.Iio x).image f

theorem before_mem {i x : Fin 5} : f i ∈ before f x ↔ i < x := by
  simp [before]

theorem before_subset (x : Fin 5) : before f x ⊆ block f :=
  image_subset_image (subset_univ _)

theorem card_before (f : Fin 5 ↪ V) (x : Fin 5) : (before f x).card = x.val := by
  rw [before, card_image_of_injective _ f.injective, Fin.card_Iio]

/-- The surviving portion reachable from the head is confined to the prefix and its load. -/
theorem prefix_closed (hd : Disjoint (block f) E) {x : Fin 5} (hx : 0 < x)
    {u v : V} (hv : v ∈ E ∪ (block f).erase (f x)) (he : (rewire G f).Adj u v)
    (hu : u ∈ before f x ∪ touched G (block f) E) :
    v ∈ before f x ∪ touched G (block f) E := by
  have hout : v ∉ block f → v ∈ E := by
    intro h
    exact (mem_union.mp hv).resolve_right fun hv' ↦ h (mem_of_mem_erase hv')
  have hdel : v ≠ f x := by
    rintro rfl
    rcases mem_union.mp hv with h | h
    · exact Finset.disjoint_left.mp hd (mem_block _ _) h
    · exact (mem_erase.mp h).1 rfl
  rcases he with ⟨hn, hvn, h⟩ | ⟨_, hvn, b, hb, h⟩ | ⟨rfl, _⟩ | ⟨i, j, rfl, rfl, h⟩
  · have ht := (mem_union.mp hu).resolve_left fun h ↦ hn (before_subset x h)
    exact mem_union_right _ (touched_adj ht (hout hvn) h)
  · exact mem_union_right _ (touched_of_adj hb (hout hvn) h)
  · exact mem_union_left _ (before_mem.mpr hx)
  · have hi : i < x := before_mem.mp ((mem_union.mp hu).resolve_right fun h ↦
      Finset.disjoint_left.mp hd (mem_block _ i) (touched_subset h))
    have hj : j ≠ x := fun heq ↦ hdel (congrArg f heq)
    exact mem_union_left _ (before_mem.mpr (by omega))

/-- Every prefix of the indicated size yields an actual legal retained set. -/
theorem rewire_legal (hE : Tree298.Legal G E) (hd : Disjoint (block f) E) (x : Fin 5)
    (hx : x = 0 ∨ x.val + (touched G (block f) E).card ≤ 4) :
    Tree298.Legal (rewire G f) (E ∪ (block f).erase (f x)) := by
  intro D hD hc
  by_cases h0 : f 0 ∈ D
  · have hne : x ≠ 0 := by
      rintro rfl
      rcases mem_union.mp (hD h0) with h | h
      · exact Finset.disjoint_left.mp hd (mem_block _ _) h
      · exact (mem_erase.mp h).1 rfl
    have hp : 0 < x := by omega
    have hsub : D ⊆ before f x ∪ touched G (block f) E :=
      span hc h0 (mem_union_left _ (before_mem.mpr hp))
        fun _ _ _ hv ↦ prefix_closed hd hp (hD hv)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
      rw [card_before]
      exact hx.resolve_left hne))
  by_cases hs : D ⊆ E
  · apply hE _ hs
    apply hc.mono
    intro u v huv
    change G.Adj u.val v.val
    change (rewire G f).Adj u.val v.val at huv
    exact adj_out (G := G) (f := f) (u := u.val) (v := v.val)
      (fun h ↦ Finset.disjoint_left.mp hd h (hs u.prop))
      (fun h ↦ Finset.disjoint_left.mp hd h (hs v.prop)) huv
  obtain ⟨a, ha, hna⟩ := not_subset.mp hs
  have hb : a ∈ block f := mem_of_mem_erase ((mem_union.mp (hD ha)).resolve_left hna)
  have hsub : D ⊆ block f := span hc ha hb fun u hu _ _ he hub ↦
    adj_internal (G := G) (f := f) hub (fun h ↦ h0 (h ▸ hu)) he
  have hsub' : D ⊆ (block f).erase (f x) := by
    intro v hv
    exact (mem_union.mp (hD hv)).resolve_left (Finset.disjoint_left.mp hd (hsub hv))
  exact (card_le_card hsub').trans (by rw [card_erase_of_mem (mem_block f x), card_block])

end Tree298.Port
