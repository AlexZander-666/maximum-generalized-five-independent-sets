import Rewire

/-! Comparison of legal deletions for each fixed exterior assignment. -/
namespace Tree298.Port

open SimpleGraph Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {f : Fin 5 ↪ V} {E : Finset V}

/-- Distinct permitted prefix lengths give distinct legal deletions on the new path. -/
theorem wire_lower (hE : Tree298.Legal G E) (hd : Disjoint (block f) E) :
    1 + (4 - (touched G (block f) E).card) ≤ (choices (rewire G f) (block f) E).card := by
  let k := 1 + (4 - (touched G (block f) E).card)
  have hk : k ≤ 5 := by unfold k; omega
  let idx (i : Fin k) : Fin 5 := ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  let g (i : Fin k) : block f := ⟨f (idx i), mem_block _ _⟩
  have hm : Set.MapsTo g (univ : Finset (Fin k)) (choices (rewire G f) (block f) E) := by
    intro i _
    apply mem_choices.mpr
    apply rewire_legal hE hd (idx i)
    have ht : (idx i).val < 1 + (4 - (touched G (block f) E).card) := i.isLt
    omega
  have hi : Function.Injective g := by
    intro i j h
    have h' : f (idx i) = f (idx j) := congrArg Subtype.val h
    have he := congrArg Fin.val (f.injective h')
    exact Fin.ext he
  simpa [k] using card_le_card_of_injOn g hm hi.injOn

/-- The comparison is unconditional in the exterior assignment, including illegal ones. -/
theorem choices_le (ht : G.IsTree) (hc : (G.induce (block f : Set V)).Connected)
    (hd : Disjoint (block f) E) :
    (choices G (block f) E).card ≤ (choices (rewire G f) (block f) E).card := by
  by_cases h : (choices G (block f) E).Nonempty
  · obtain ⟨z, hz⟩ := h
    have hE : Tree298.Legal G E := by
      intro D hD
      exact mem_choices.mp hz D (fun _ hx ↦ mem_union_left _ (hD hx))
    exact (old_bound ht hc hd (card_block f)).trans (wire_lower hE hd)
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

end Tree298.Port
