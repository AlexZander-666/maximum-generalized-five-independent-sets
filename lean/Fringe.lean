import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-! Weighted deletion in a connected block. The diameter is taken in the full graph. -/

namespace P298.Fringe
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ)

/-- Original vertices of the component of a surviving vertex `a` following deletion of `z`. -/
noncomputable def piece (z a : V) : Finset V :=
  univ.filter fun x ↦ ∃ (ha : a ≠ z) (hx : x ≠ z),
    (G.induce {t | t ≠ z}).Reachable ⟨a, ha⟩ ⟨x, hx⟩

/-- All components after deletion have weight at most four. -/
def Legal (z : V) : Prop := ∀ a : V, a ≠ z → ∑ x ∈ piece G z a, w x ≤ 4

/-- All choices of the deleted vertex. -/
noncomputable def legalSet : Finset V := univ.filter (Legal G w)

variable {G w}

/-- A shortest walk avoids a vertex at which the triangle inequality is strict. -/
theorem mem_piece_of_lt (hc : G.Connected) {a x z : V}
    (hlt : G.dist a x < G.dist a z + G.dist z x) : x ∈ piece G z a := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a x
  have hmiss : ∀ y ∈ p.support, y ≠ z := by
    rintro y hy rfl
    have hlen := congrArg Walk.length (p.take_spec hy)
    rw [Walk.length_append] at hlen
    have h₁ := dist_le (p.takeUntil y hy)
    have h₂ := dist_le (p.dropUntil y hy)
    omega
  exact mem_filter.mpr ⟨mem_univ _, hmiss _ p.start_mem_support, hmiss _ p.end_mem_support,
    ⟨p.induce {t | t ≠ z} hmiss⟩⟩

omit [Fintype V] in
/-- Two legal vertices maximizing their ambient distance. -/
theorem diameter_pair (hc : G.Connected) (s : Finset V) (hs : 1 < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∀ x ∈ s, ∀ y ∈ s, G.dist x y ≤ G.dist a b := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hs
  obtain ⟨⟨a, b⟩, hab, hm⟩ := exists_max_image (s ×ˢ s) (fun p ↦ G.dist p.1 p.2)
    ⟨(x, y), mem_product.mpr ⟨hx, hy⟩⟩
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  have hp : 0 < G.dist a b :=
    lt_of_lt_of_le (hc.pos_dist_of_ne hxy) (hm (x, y) (mem_product.mpr ⟨hx, hy⟩))
  exact ⟨a, ha, b, hb, fun h ↦ hp.ne' (hc.dist_eq_zero_iff.mpr h),
    fun u hu v hv ↦ hm (u, v) (mem_product.mpr ⟨hu, hv⟩)⟩

/-- Every vertex can reach at least one endpoint without going through the other. -/
theorem piece_cover (hc : G.Connected) {a b : V} (hab : a ≠ b) :
    piece G b a ∪ piece G a b = univ := by
  apply eq_univ_of_forall
  intro x
  have hp := hc.pos_dist_of_ne hab
  have hq := hc.pos_dist_of_ne hab.symm
  apply mem_union.mpr
  rcases le_total (G.dist a x) (G.dist b x) with h | h
  · exact Or.inl (mem_piece_of_lt hc (by omega))
  · exact Or.inr (mem_piece_of_lt hc (by omega))

/-- Each other member of the set lies in both surviving components. -/
theorem diameter_overlap (hc : G.Connected) {s : Finset V} {a b : V}
    (ha : a ∈ s) (hb : b ∈ s) (hm : ∀ x ∈ s, ∀ y ∈ s, G.dist x y ≤ G.dist a b) :
    s \ {a, b} ⊆ piece G b a ∩ piece G a b := by
  intro x hx
  obtain ⟨hx, hne⟩ := mem_sdiff.mp hx
  simp only [mem_insert, mem_singleton, not_or] at hne
  have h₁ := hm a ha x hx
  have h₂ := hm b hb x hx
  have hp := hc.pos_dist_of_ne (Ne.symm hne.1)
  have hq := hc.pos_dist_of_ne (Ne.symm hne.2)
  have he : G.dist a b = G.dist b a := dist_comm
  exact mem_inter.mpr ⟨mem_piece_of_lt hc (by omega), mem_piece_of_lt hc (by omega)⟩

/-- Inclusion-exclusion yields the stronger bound for two or more legal vertices. -/
theorem pair_weight_bound (hc : G.Connected) (hw : ∀ x, 0 < w x)
    (hs : 1 < (legalSet G w).card) : (∑ x, w x) + (legalSet G w).card ≤ 10 := by
  obtain ⟨a, ha, b, hb, hab, hm⟩ := diameter_pair hc _ hs
  have hla : Legal G w a := (mem_filter.mp ha).2
  have hlb : Legal G w b := (mem_filter.mp hb).2
  have hu : (∑ x, w x) + (∑ x ∈ piece G b a ∩ piece G a b, w x) ≤ 8 := by
    have he : (∑ x ∈ piece G b a ∪ piece G a b, w x) +
        (∑ x ∈ piece G b a ∩ piece G a b, w x) =
        (∑ x ∈ piece G b a, w x) + (∑ x ∈ piece G a b, w x) := sum_union_inter
    rw [piece_cover hc hab] at he
    rw [he]
    exact Nat.add_le_add (hlb a hab) (hla b hab.symm)
  have hi : (piece G b a ∩ piece G a b).card ≤
      ∑ x ∈ piece G b a ∩ piece G a b, w x := by
    simpa using (sum_le_sum (s := piece G b a ∩ piece G a b)
      (f := fun _ ↦ 1) (g := w) fun x _ ↦ hw x)
  have he := card_le_card (diameter_overlap hc ha hb hm)
  have hh : (legalSet G w).card ≤ (legalSet G w \ {a, b}).card + ({a, b} : Finset V).card :=
    card_le_card_sdiff_add_card
  rw [card_pair_eq_two_iff.mpr hab] at hh
  omega

/-- Lemma 2, formula (3), with natural subtraction implementing the positive part. -/
theorem cardinal_bound (ht : G.IsTree) (_hsize : Fintype.card V = 5) (hw : ∀ x, 0 < w x)
    {A : ℕ} (hW : ∑ x, w x = 5 + A) : (legalSet G w).card ≤ 1 + (4 - A) := by
  by_cases hs : 1 < (legalSet G w).card
  · have hp := pair_weight_bound ht.connected hw hs
    omega
  · omega

/-- Specialization to a nonnegative external load on each of the five vertices. -/
theorem loaded_bound (ht : G.IsTree) (hsize : Fintype.card V = 5) (load : V → ℕ) :
    (legalSet G (fun x ↦ 1 + load x)).card ≤ 1 + (4 - ∑ x, load x) := by
  apply cardinal_bound ht hsize (fun x ↦ Nat.zero_lt_one.trans_le (Nat.le_add_right _ _))
  simp [sum_add_distrib, hsize]

end P298.Fringe
