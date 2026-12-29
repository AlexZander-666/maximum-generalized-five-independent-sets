import Target

/-! A deepest entrance vertex stabs every connected set meeting its block. -/

namespace Tree298

open SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V}

theorem induced_propagate {A : Finset V} (hA : (G.induce (A : Set V)).Connected)
    {P : V → Prop} {v : V} (hv : v ∈ A) (base : P v)
    (step : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → P x → P y) :
    ∀ x ∈ A, P x := by
  have aux : ∀ y : (A : Set V), P y.val := by
    intro y
    have hr := (reachable_iff_reflTransGen ..).mp (hA ⟨v, hv⟩ y)
    induction hr with
    | refl => exact base
    | @tail x y _ h ih => exact step x.val x.property y.val y.property h ih
  exact fun x hx ↦ aux ⟨x, hx⟩

/-- A closest vertex lies on every root path into the set, and the entire suffix
from that depth onward belongs to the set. -/
theorem root_suffix (hG : G.IsTree) (o : V) {A : Finset V}
    (hA : (G.induce (A : Set V)).Connected) {v : V} (hv : v ∈ A)
    (hmin : ∀ z ∈ A, G.dist o v ≤ G.dist o z) :
    ∀ x ∈ A, ∀ p : G.Walk o x, p.IsPath → p.length = G.dist o x →
      v ∈ p.support ∧ ∀ z ∈ p.support, G.dist o v ≤ G.dist o z → z ∈ A := by
  refine induced_propagate hA hv ?_ ?_
  · intro p _ plen
    refine ⟨p.end_mem_support, ?_⟩
    intro z hz hdist
    by_cases h : z = v
    · exact h.symm ▸ hv
    have lt := Walk.length_takeUntil_lt_length hz h
    have le := dist_le (p.takeUntil z hz)
    omega
  · intro x hx y hy hxy ih q hq qlen
    obtain ⟨p, hp, plen⟩ := hG.connected.exists_path_of_dist o x
    obtain ⟨hvp, hs⟩ := ih p hp plen
    by_cases hxq : x ∈ q.support
    · rw [hG.isAcyclic.path_concat hp hq hxy hxq, Walk.support_concat]
      refine ⟨List.mem_append_left _ hvp, ?_⟩
      intro z hz hdist
      rcases List.mem_append.mp hz with hz | hz
      · exact hs z hz hdist
      · rw [List.mem_singleton.mp hz]
        exact hy
    · have hyp := hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq hxy hxq
      have hpath := hG.isAcyclic.path_concat hq hp hxy.symm hyp
      rw [hpath, Walk.support_concat] at hvp hs
      refine ⟨?_, fun z hz ↦ hs z (List.mem_append_left _ hz)⟩
      rcases List.mem_append.mp hvp with hvq | hvx
      · exact hvq
      · rw [hpath, Walk.length_concat] at plen
        have hle := hmin y hy
        rw [List.mem_singleton.mp hvx] at hle
        omega

/-- Of two intersecting subtrees, the one with deeper entrance has its entrance
in the other subtree. Ties are allowed. -/
theorem deeper_mem (hG : G.IsTree) (o : V) {A B : Finset V}
    (hA : (G.induce (A : Set V)).Connected) (hB : (G.induce (B : Set V)).Connected)
    {v w x : V} (hv : v ∈ A) (hw : w ∈ B) (hxa : x ∈ A) (hxb : x ∈ B)
    (hminA : ∀ z ∈ A, G.dist o v ≤ G.dist o z)
    (hminB : ∀ z ∈ B, G.dist o w ≤ G.dist o z)
    (hle : G.dist o w ≤ G.dist o v) : v ∈ B := by
  obtain ⟨p, hp, plen⟩ := hG.connected.exists_path_of_dist o x
  exact (root_suffix hG o hB hw hminB x hxb p hp plen).2 v
    (root_suffix hG o hA hv hminA x hxa p hp plen).1 hle

/-- Connected induced subgraphs have connected subsets of every intermediate
positive order. Adding one adjacent vertex keeps a prescribed starting point. -/
theorem grow_connected {A : Finset V} (hA : (G.induce (A : Set V)).Connected)
    {v : V} (hv : v ∈ A) (k : ℕ) (hk : k + 1 ≤ A.card) :
    ∃ C : Finset V, C ⊆ A ∧ v ∈ C ∧ C.card = k + 1 ∧ (G.induce (C : Set V)).Connected := by
  induction k with
  | zero =>
    refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, by simp, ?_⟩
    rw [Finset.coe_singleton]
    exact Connected.of_subsingleton
  | succ k ih =>
    obtain ⟨C, hC, hcv, hc, hcon⟩ := ih (by omega)
    have next : ∃ x ∈ C, ∃ y ∈ A, y ∉ C ∧ G.Adj x y := by
      by_contra hn
      have hall : A ⊆ C := by
        have h := induced_propagate hA (P := fun x ↦ x ∈ C) hv hcv
          (fun x _ y hy e hx ↦ by
            by_contra h
            exact hn ⟨x, hx, y, hy, h, e⟩)
        exact fun {x} hx ↦ h x hx
      have := Finset.card_le_card hall
      omega
    obtain ⟨x, hx, y, hy, hny, hxy⟩ := next
    refine ⟨insert y C, Finset.insert_subset hy hC, Finset.mem_insert_of_mem hcv,
      (Finset.card_insert_of_notMem hny).trans (by omega), ?_⟩
    rw [Finset.coe_insert, ← Set.singleton_union]
    exact connected_induce_union (v := y) (w := x) Connected.of_subsingleton.preconnected
      hcon.preconnected (Set.mem_singleton y) hx hxy.symm

theorem legal_iff_no_five (G : SimpleGraph V) (A : Finset V) :
    Legal G A ↔ ¬ ∃ C : Finset V, C ⊆ A ∧ C.card = 5 ∧ (G.induce (C : Set V)).Connected := by
  constructor
  · rintro h ⟨C, hC, hc, hcon⟩
    have := h C hC hcon
    omega
  · intro h C hC hcon
    by_contra! hc
    obtain ⟨v, hv⟩ := hcon.nonempty
    obtain ⟨B, hB, _, hb, hconn⟩ := grow_connected hcon (v := v) hv 4 (by omega)
    exact h ⟨B, hB.trans hC, hb, hconn⟩

/-- There is a five-vertex block and a vertex of it whose deletion leaves
only blocks disjoint from the chosen block. -/
theorem peel_block (hG : G.IsTree) (A : Finset V) (hbad : ¬ Legal G A) :
    ∃ (C : Finset V) (v : V), C ⊆ A ∧ C.card = 5 ∧ (G.induce (C : Set V)).Connected ∧
      v ∈ C ∧ ∀ D : Finset V, D ⊆ A.erase v → D.card = 5 →
        (G.induce (D : Set V)).Connected → Disjoint C D := by
  obtain ⟨o⟩ := hG.connected.nonempty
  let entrance := fun v ↦ ∃ C : Finset V, C ⊆ A ∧ C.card = 5 ∧
    (G.induce (C : Set V)).Connected ∧ v ∈ C ∧ ∀ z ∈ C, G.dist o v ≤ G.dist o z
  have hne : (A.filter entrance).Nonempty := by
    rw [legal_iff_no_five, not_not] at hbad
    obtain ⟨C, hC, hc, hcon⟩ := hbad
    obtain ⟨v, hv, hmin⟩ := C.exists_min_image (G.dist o) (Finset.card_pos.mp (by omega))
    exact ⟨v, Finset.mem_filter.mpr ⟨hC hv, C, hC, hc, hcon, hv, hmin⟩⟩
  obtain ⟨v, hv, hmax⟩ := (A.filter entrance).exists_max_image (G.dist o) hne
  obtain ⟨C, hC, hc, hcon, hvc, hmin⟩ := (Finset.mem_filter.mp hv).2
  refine ⟨C, v, hC, hc, hcon, hvc, ?_⟩
  intro D hD hd hdcon
  obtain ⟨w, hw, hmin'⟩ := D.exists_min_image (G.dist o) (Finset.card_pos.mp (by omega))
  have hs := hD.trans (Finset.erase_subset v A)
  have hle := hmax w (Finset.mem_filter.mpr ⟨hs hw, D, hs, hd, hdcon, hw, hmin'⟩)
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  have hvd := deeper_mem hG o hcon hdcon hvc hw hx hy hmin hmin' hle
  exact (Finset.mem_erase.mp (hD hvd)).1 rfl

/-- A packing and a legal retained set certify each other's optimality on every
induced vertex set, even when deleting previous vertices has disconnected it. -/
theorem packing_on (hG : G.IsTree) (A : Finset V) :
    ∃ (r : ℕ) (B : Fin r → Finset V), (∀ i, B i ⊆ A) ∧
      (∀ i, (B i).card = 5) ∧ (∀ i, (G.induce (B i : Set V)).Connected) ∧
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      ∃ S : Finset V, S ⊆ A ∧ Legal G S ∧ S.card + r = A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : Legal G A
    · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun {i} ↦ i.elim0, A, Finset.Subset.refl A, h, rfl⟩
    obtain ⟨C, v, hC, hc, hcon, hv, hpeel⟩ := peel_block hG A h
    obtain ⟨r, B, hs, hb, hbc, hd, S, hS, hl, he⟩ :=
      ih (A.erase v) (Finset.erase_ssubset (hC hv))
    have hcross (i : Fin r) := hpeel (B i) (hs i) (hb i) (hbc i)
    have hsub := Finset.erase_subset v A
    refine ⟨r + 1, Fin.cons C B, ?_, ?_, ?_, ?_, S, hS.trans hsub, hl, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hC
      | succ i => simpa only [Fin.cons_succ] using (hs i).trans hsub
    · intro i
      cases i using Fin.cases with
      | zero => exact hc
      | succ i => simpa only [Fin.cons_succ] using hb i
    · intro i
      cases i using Fin.cases with
      | zero => exact hcon
      | succ i =>
        rw [Fin.cons_succ]
        exact hbc i
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact False.elim (hij rfl)
      · simpa only [Fin.cons_zero, Fin.cons_succ] using hcross _
      · simpa only [Fin.cons_zero, Fin.cons_succ] using (hcross _).symm
      · simpa only [Fin.cons_succ] using hd (fun eq ↦ hij (congrArg Fin.succ eq))
    · have := Finset.card_erase_add_one (hC hv)
      omega

/-- Packing witnesses for the full finite tree. -/
theorem packing_exists [Fintype V] (hG : G.IsTree) :
    ∃ (r : ℕ) (B : Fin r → Finset V), (∀ i, (B i).card = 5) ∧
      (∀ i, (G.induce (B i : Set V)).Connected) ∧ Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      ∃ S : Finset V, Legal G S ∧ S.card + r = Fintype.card V := by
  obtain ⟨r, B, _, hb, hc, hd, S, _, hl, he⟩ := packing_on hG Finset.univ
  exact ⟨r, B, hb, hc, hd, S, hl, by simpa only [Finset.card_univ] using he⟩

end Tree298
