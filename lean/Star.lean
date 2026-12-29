import Shift
import Count

/-! Concentrate the variable tree and its fixed loads at a chosen center. -/

namespace Tree298
open SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {u v : V}

theorem shiftLoad_sum (a : V → ℕ) (hne : u ≠ v) :
    ∑ i, shiftLoad a u v i = ∑ i, a i := by
  have hu := Finset.mem_univ u
  have hv := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩
  rw [← Finset.sum_erase_add _ _ hu, ← Finset.sum_erase_add _ a hu,
    ← Finset.sum_erase_add _ _ hv, ← Finset.sum_erase_add _ a hv]
  have hout : ∑ i ∈ (Finset.univ.erase u).erase v, shiftLoad a u v i =
      ∑ i ∈ (Finset.univ.erase u).erase v, a i := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hiv, hi⟩ := Finset.mem_erase.mp hi
    simp [shiftLoad, hiv, (Finset.mem_erase.mp hi).1]
  rw [hout]
  simp only [shiftLoad, hne.symm, if_false, if_true]
  omega

namespace Moving

/-- A move is needed if it transfers a load or gains a new center neighbor. -/
def Progress (G : SimpleGraph V) (a : V → ℕ) (u v : V) : Prop :=
  G.Adj u v ∧ (0 < a v ∨ ∃ z, G.Adj v z ∧ z ≠ u ∧ ¬ G.Adj u z)

noncomputable def score (G : SimpleGraph V) (a : V → ℕ) (u : V) :=
  (G.neighborFinset u).card + a u

theorem score_le (G : SimpleGraph V) (a : V → ℕ) (u : V) :
    score G a u ≤ Fintype.card V + ∑ i, a i :=
  Nat.add_le_add (Finset.card_le_univ _) (Finset.single_le_sum
    (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u))

theorem score_lt {a : V → ℕ} (hp : Progress G a u v) :
    score G a u < score (shift G u v) (shiftLoad a u v) u := by
  obtain ⟨h, ht⟩ := hp
  have hs : G.neighborFinset u ⊆ (shift G u v).neighborFinset u := by
    intro i hi
    rw [mem_neighborFinset, shift_center h]
    exact .inl ((G.mem_neighborFinset u i).mp hi)
  simp only [score, shiftLoad, if_true]
  rcases ht with ha | ⟨z, hz, hzu, hn⟩
  · have := Finset.card_le_card hs
    omega
  have hm : z ∈ (shift G u v).neighborFinset u :=
    (mem_neighborFinset ..).mpr ((shift_center h z).mpr (.inr ⟨hzu, hz⟩))
  have hn' : z ∉ G.neighborFinset u := fun h ↦ hn ((mem_neighborFinset ..).mp h)
  have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hs).mpr ⟨z, hm, hn'⟩)
  omega

omit [Fintype V] in
theorem terminal {a : V → ℕ} (hG : G.Connected) (hp : ¬ ∃ v, Progress G a u v) :
    ∀ i, i ≠ u → G.Adj u i ∧ a i = 0 := by
  intro i hi
  have all (j : V) : j = u ∨ G.Adj u j := by
    have hr := (reachable_iff_reflTransGen ..).mp (hG u j)
    induction hr with
    | refl => exact .inl rfl
    | @tail x y _ e ih =>
      rcases ih with rfl | hx
      · exact .inr e
      by_cases hy : y = u
      · exact .inl hy
      refine .inr ?_
      by_contra hn
      exact hp ⟨x, hx, .inr ⟨y, e, hy, hn⟩⟩
  have h := (all i).resolve_left hi
  refine ⟨h, ?_⟩
  by_contra hn
  exact hp ⟨i, h, .inl (Nat.pos_of_ne_zero hn)⟩

/-- If the center is positive then all positive vertices form one connected set.
At a terminal graph every nonzero fixed load is at the center. -/
theorem terminal_count (u : V) {a : V → ℕ} {q : ℕ}
    (ha : ∑ i, a i = q) (hq : q ≤ 4)
    (ht : ∀ i, i ≠ u → G.Adj u i ∧ a i = 0) :
    (vectors G a).card ≤
      5 ^ (Fintype.card V - 1) + (Fintype.card V + 3 - q).choose (Fintype.card V) := by
  rw [← P298.card_star u hq, Fintype.card_subtype]
  apply Finset.card_le_card
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_cases hu : x u = 0
  · exact .inl hu
  refine .inr ?_
  let S := Finset.univ.filter (fun i ↦ 0 < (x i).val)
  have hsu : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hc : (G.induce (S : Set V)).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u, hsu⟩, ?_⟩
    intro i
    by_cases hi : i.val = u
    · have he : i = (⟨u, hsu⟩ : (S : Set V)) := Subtype.ext hi
      rw [he]
    exact (induce_adj.mpr (ht i.val hi).1).reachable
  have hb := (mem_vectors.mp hx) S hc (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
  have hxsum : ∑ i ∈ S, (x i).val = ∑ i, (x i).val := by
    exact Finset.sum_filter_of_ne (fun _ _ h ↦ Nat.pos_of_ne_zero h)
  have hasum : ∑ i ∈ S, a i = q := by
    rw [← ha]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hn
    exact (ht i (fun he ↦ hn (he.symm ▸ hsu))).2
  rw [Finset.sum_add_distrib, hxsum, hasum] at hb
  exact hb

theorem concentrate {G : SimpleGraph V} (u : V) (hG : G.IsTree) (a : V → ℕ) {q : ℕ}
    (ha : ∑ i, a i = q) (hq : q ≤ 4) :
    (vectors G a).card ≤
      5 ^ (Fintype.card V - 1) + (Fintype.card V + 3 - q).choose (Fintype.card V) := by
  by_cases hp : ∃ v, Progress G a u v
  · obtain ⟨v, hv⟩ := hp
    have ha' := (shiftLoad_sum a hv.1.ne).trans ha
    exact (shift_le a hv.1).trans
      (concentrate u (shift_tree hG hv.1) (shiftLoad a u v) ha' hq)
  exact terminal_count u ha hq (terminal hG.connected hp)
termination_by Fintype.card V + q - score G a u
decreasing_by
  have hm := score_lt hv
  have hb := score_le (shift G u v) (shiftLoad a u v) u
  rw [ha'] at hb
  omega

end Moving

/-- Upper bound on the weighted variable tree, for any distribution of the fixed leaves. -/
theorem vectors_le (hG : G.IsTree) (a : V → ℕ) {q : ℕ}
    (ha : ∑ i, a i = q) (hq : q ≤ 4) :
    (vectors G a).card ≤
      5 ^ (Fintype.card V - 1) + (Fintype.card V + 3 - q).choose (Fintype.card V) := by
  obtain ⟨u⟩ := hG.connected.nonempty
  exact Moving.concentrate u hG a ha hq

end Tree298
