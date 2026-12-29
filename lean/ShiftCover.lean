import ShiftSide

/-! The two old sides cover every shifted positive component touching the center. -/

namespace Tree298.Moving
open SimpleGraph
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {u v : V}

/-- The old sides contain every outside vertex in the shifted component.
The cover need not be disjoint. -/
theorem covered {o C : Finset V} (h : G.Adj u v)
    (hc : ((shift G u v).induce (C : Set V)).Connected) (hu : u ∈ C)
    (hout : ∀ i ∈ C, i ≠ u → i ≠ v → i ∈ o) :
    (C.erase u).erase v ⊆ side G o u ∪ side G o v := by
  let P := fun i ↦ i = u ∨ i = v ∨ i ∈ side G o u ∪ side G o v
  have hall : ∀ i ∈ C, P i := by
    refine induced_propagate hc (P := P) hu (.inl rfl) ?_
    intro i _ j hj e hi
    by_cases hju : j = u
    · exact .inl hju
    by_cases hjv : j = v
    · exact .inr (.inl hjv)
    have ho := hout j hj hju hjv
    refine .inr (.inr ?_)
    have hucl := (side_spec G o u).2.2
    have hvcl := (side_spec G o v).2.2
    by_cases hiu : i = u
    · subst i
      rcases (shift_center h j).mp e with e | e
      · exact Finset.mem_union_left _ (hucl _ (Finset.mem_insert_self ..) _ ho e)
      · exact Finset.mem_union_right _ (hvcl _ (Finset.mem_insert_self ..) _ ho e.2)
    by_cases hiv : i = v
    · subst i
      exact (hju ((shift_leaf h j).mp e)).elim
    have he := (shift_outside i j hiu hju hiv hjv).mp e
    rcases Finset.mem_union.mp ((hi.resolve_left hiu).resolve_left hiv) with hi | hi
    · exact Finset.mem_union_left _ (hucl i (Finset.mem_insert_of_mem hi) _ ho he)
    · exact Finset.mem_union_right _ (hvcl i (Finset.mem_insert_of_mem hi) _ ho he)
  intro i hi
  obtain ⟨hiv, hi⟩ := Finset.mem_erase.mp hi
  obtain ⟨hiu, hi⟩ := Finset.mem_erase.mp hi
  exact ((hall i hi).resolve_left hiu).resolve_left hiv

/-- If both old endpoints are present, the old union is one connected positive set. -/
theorem two_live [Fintype V] {a : V → ℕ} {x : V → Fin 5}
    (hf : Feasible G a x) (h : G.Adj u v) (hu : 0 < (x u).val) (hv : 0 < (x v).val) :
    (x u).val + a u + ((x v).val + a v) +
      ∑ i ∈ side G (outside x u v) u ∪ side G (outside x u v) v,
        ((x i).val + a i) ≤ 4 := by
  let o := outside x u v
  let S := side G o u
  let T := side G o v
  obtain ⟨hs, hsc, _⟩ := side_spec G o u
  obtain ⟨ht, htc, _⟩ := side_spec G o v
  have hst : S ∪ T ⊆ o := Finset.union_subset hs ht
  have hnu : u ∉ insert v (S ∪ T) := by
    intro hi
    rcases Finset.mem_insert.mp hi with he | hi
    · exact h.ne he
    exact (mem_outside.mp (hst hi)).1 rfl
  have hnv : v ∉ S ∪ T := fun hi ↦ (mem_outside.mp (hst hi)).2.1 rfl
  have hcon : (G.induce (↑(insert u (insert v (S ∪ T))) : Set V)).Connected := by
    have heq : (↑(insert u (insert v (S ∪ T))) : Set V) =
        (↑(insert u S) : Set V) ∪ (↑(insert v T) : Set V) := by
      ext z
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Set.mem_union]
      tauto
    rw [heq]
    exact connected_induce_union (v := u) (w := v) hsc.preconnected htc.preconnected
      (Finset.mem_insert_self ..) (Finset.mem_insert_self ..) h
  have hbound := hf _ hcon (by
    intro i hi
    rcases Finset.mem_insert.mp hi with hi | hi
    · exact hi.symm ▸ hu
    rcases Finset.mem_insert.mp hi with hi | hi
    · exact hi.symm ▸ hv
    exact (mem_outside.mp (hst hi)).2.2)
  rw [Finset.sum_insert hnu, Finset.sum_insert hnv, ← add_assoc] at hbound
  exact hbound

/-- No center means a shifted positive component containing v is a singleton. -/
theorem only_leaf {C : Finset V} (h : G.Adj u v)
    (hc : ((shift G u v).induce (C : Set V)).Connected)
    (hu : u ∉ C) (hv : v ∈ C) : C = {v} := by
  have hall : ∀ i ∈ C, i = v := by
    refine induced_propagate hc hv rfl ?_
    intro i _ j hj e hi
    subst i
    exact (hu (((shift_leaf h j).mp e) ▸ hj)).elim
  exact Finset.Subset.antisymm (fun i hi ↦ Finset.mem_singleton.mpr (hall _ hi))
    (Finset.singleton_subset_iff.mpr hv)

/-- Away from the endpoints, a shifted positive component is unchanged. -/
theorem same_outside {C : Finset V}
    (hc : ((shift G u v).induce (C : Set V)).Connected) (hu : u ∉ C) (hv : v ∉ C) :
    (G.induce (C : Set V)).Connected := by
  refine hc.mono ?_
  intro i j e
  have hnu : ∀ z : (C : Set V), z.val ≠ u := fun z he ↦ hu (he ▸ z.property)
  have hnv : ∀ z : (C : Set V), z.val ≠ v := fun z he ↦ hv (he ▸ z.property)
  exact (shift_outside i.val j.val (hnu i) (hnu j) (hnv i) (hnv j)).mp e

end Tree298.Moving
