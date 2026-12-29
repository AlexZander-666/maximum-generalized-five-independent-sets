import Target
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Contracting the disjoint paths in problem 298

A cell contains one path and a set of extra vertices. It is grown from the head,
which is the only possible exit of the path. Contracting cells and taking a
spanning tree gives one common weighted tree for all choices of omitted vertices.
-/

namespace Tree298
open SimpleGraph
open scoped Classical

namespace Cell

variable {V : Type} {G : SimpleGraph V} {p : ℕ} {f : Fin p → Fin 5 ↪ V}

/-- A property stable under traversal propagates along every walk. -/
theorem prop_walk {P : V → Prop} (hs : ∀ u v, G.Adj u v → P u → P v)
    {u v : V} (hr : G.Reachable u v) (hu : P u) : P v := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact hu
  | cons h _ ih => exact ih (hs _ _ h hu)

/-- Induced connectedness expressed by propagation from a fixed vertex. -/
def Grows (G : SimpleGraph V) (S : Finset V) (r : V) : Prop :=
  r ∈ S ∧ ∀ P : V → Prop, P r →
    (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → P u → P v) → ∀ v ∈ S, P v

theorem Grows.connected {S : Finset V} {r : V} (h : Grows G S r) :
    (G.induce (S : Set V)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  let root : (S : Set V) := ⟨r, h.1⟩
  let P (u : V) := ∃ hu : u ∈ S, (G.induce (S : Set V)).Reachable root ⟨u, hu⟩
  have hr : P r := ⟨h.1, .rfl⟩
  have hs : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → P u → P v := by
    rintro u _ v hv he ⟨hu, hh⟩
    exact ⟨hv, hh.trans (Adj.reachable he)⟩
  refine ⟨root, fun u ↦ ?_⟩
  exact (h.2 P hr hs _ u.property).choose_spec

/-- The assigned vertices are external to every path and disjoint across indices. -/
structure Good (G : SimpleGraph V) (f : Fin p → Fin 5 ↪ V) (B : Fin p → Finset V) : Prop where
  ext : ∀ i j k, f j k ∉ B i
  sep : ∀ i j, i ≠ j → ∀ v ∈ B i, v ∉ B j
  conn : ∀ i, Grows G (insert (f i 0) (B i)) (f i 0)

variable {B : Fin p → Finset V}

theorem empty_good : Good G f (fun _ ↦ ∅) := by
  refine ⟨by simp, by simp, ?_⟩
  intro i
  refine ⟨by simp, ?_⟩
  intro P h _ v hv
  simpa only [show v = f i 0 by simpa using hv] using h

/-- A new exterior vertex can be adjoined through any vertex of the head and extras. -/
theorem Good.extend (h : Good G f B) {i : Fin p} {u v : V}
    (hu : u ∈ insert (f i 0) (B i)) (he : G.Adj u v)
    (hv : ∀ j, v ∉ B j) (hf : ∀ j k, f j k ≠ v) :
    Good G f (Function.update B i (insert v (B i))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a j k
    by_cases ha : a = i
    · subst a
      simp [h.ext, hf]
    · simpa [Function.update_of_ne ha] using h.ext a j k
  · intro a b hab w ha hb
    by_cases hai : a = i
    · subst a
      rw [Function.update_self, Finset.mem_insert] at ha
      rw [Function.update_of_ne (Ne.symm hab)] at hb
      rcases ha with rfl | ha
      · exact hv b hb
      · exact h.sep _ _ hab _ ha hb
    · rw [Function.update_of_ne hai] at ha
      by_cases hbi : b = i
      · subst b
        rw [Function.update_self, Finset.mem_insert] at hb
        rcases hb with rfl | hb
        · exact hv a ha
        · exact h.sep _ _ hab _ ha hb
      · rw [Function.update_of_ne hbi] at hb
        exact h.sep _ _ hab _ ha hb
  · intro a
    by_cases hai : a = i
    · subst a
      rw [Function.update_self, Finset.insert_comm]
      refine ⟨by simp, ?_⟩
      intro P hr hs w hw
      have hold := (h.conn i).2 P hr (fun z hz t ht ↦
        hs z (Finset.mem_insert_of_mem hz) t (Finset.mem_insert_of_mem ht))
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hs _ (Finset.mem_insert_of_mem hu) _ (Finset.mem_insert_self _ _) he (hold _ hu)
      · exact hold w hw
    · rw [Function.update_of_ne hai]
      exact h.conn a

/-- Assigned vertices and the vertices of their labelled path. -/
def Owns (f : Fin p → Fin 5 ↪ V) (B : Fin p → Finset V) (i : Fin p) (v : V) : Prop :=
  v ∈ B i ∨ v ∈ Set.range (f i)

/-- A path can leave its cell only at its head. -/
theorem port_of_exit
    (hport : ∀ i j v, G.Adj (f i j) v → v ∉ Set.range (f i) → j = 0)
    {i : Fin p} {u v : V} (hu : Owns f B i u) (he : G.Adj u v) (hv : ¬Owns f B i v) :
    u ∈ insert (f i 0) (B i) := by
  rcases hu with hu | ⟨k, rfl⟩
  · exact Finset.mem_insert_of_mem hu
  · rw [hport i k v he (fun h ↦ hv (.inr h))]
    exact Finset.mem_insert_self _ _

/-- An inclusion-maximal assignment covers every extra vertex by connectedness. -/
theorem fill [Fintype V] (hp : 0 < p) (hG : G.Connected)
    (hport : ∀ i j v, G.Adj (f i j) v → v ∉ Set.range (f i) → j = 0) :
    ∃ B : Fin p → Finset V, Good G f B ∧ ∀ v, ∃ i, Owns f B i v := by
  let M := Finset.univ.filter (Good G f)
  have hn : M.Nonempty := ⟨fun _ ↦ ∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, empty_good⟩⟩
  obtain ⟨B, hb, hmax⟩ := M.exists_max_image (fun D ↦ (Finset.univ.biUnion D).card) hn
  have hg := (Finset.mem_filter.mp hb).2
  refine ⟨B, hg, ?_⟩
  let P (v : V) := ∃ i, Owns f B i v
  have hstep : ∀ u v, G.Adj u v → P u → P v := by
    rintro u v he ⟨i, hu⟩
    by_contra h
    have hv (j : Fin p) : v ∉ B j := fun hj ↦ h ⟨j, .inl hj⟩
    have hf (j k) : f j k ≠ v := fun hj ↦ h ⟨j, .inr ⟨k, hj⟩⟩
    have ht := port_of_exit hport hu he (fun hh ↦ h ⟨i, hh⟩)
    let B' := Function.update B i (insert v (B i))
    have hM : B' ∈ M :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg.extend ht he hv hf⟩
    have hsub : Finset.univ.biUnion B ⊂ Finset.univ.biUnion B' := by
      constructor
      · intro w hw
        obtain ⟨a, ha, hw⟩ := Finset.mem_biUnion.mp hw
        refine Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩
        by_cases hia : a = i
        · subst a
          simp [B', hw]
        · simpa [B', Function.update_of_ne hia] using hw
      · intro hs
        have hv' := hs (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
          show v ∈ B' i
          simp [B']⟩)
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv'
        exact hv j hj
    exact (Finset.card_lt_card hsub).not_ge (hmax B' hM)
  let i : Fin p := ⟨0, hp⟩
  exact fun v ↦ prop_walk hstep (hG (f i 0) v) ⟨i, .inr ⟨0, rfl⟩⟩

theorem Good.unique (h : Good G f B)
    (hdis : ∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j)))
    {u : V} {i j : Fin p} (hi : Owns f B i u) (hj : Owns f B j u) : i = j := by
  by_contra hn
  rcases hi with hi | ⟨a, rfl⟩
  · rcases hj with hj | ⟨b, rfl⟩
    · exact h.sep _ _ hn _ hi hj
    · exact h.ext _ _ _ hi
  · rcases hj with hj | hj
    · exact h.ext _ _ _ hj
    · exact Set.disjoint_left.mp (hdis _ _ hn) ⟨a, rfl⟩ hj

/-- The same quotient graph is used for every deletion vector. -/
def graph (G : SimpleGraph V) (f : Fin p → Fin 5 ↪ V) (B : Fin p → Finset V) :
    SimpleGraph (Fin p) where
  Adj i j := i ≠ j ∧ ∃ u ∈ insert (f i 0) (B i), ∃ v ∈ insert (f j 0) (B j), G.Adj u v
  symm := ⟨by
    rintro i j ⟨h, u, hu, v, hv, he⟩
    exact ⟨Ne.symm h, v, hv, u, hu, he.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem Good.connected (hg : Good G f B) (hp : 0 < p) (hG : G.Connected)
    (hdis : ∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j)))
    (hport : ∀ i j v, G.Adj (f i j) v → v ∉ Set.range (f i) → j = 0)
    (hcov : ∀ v, ∃ i, Owns f B i v) : (graph G f B).Connected := by
  let r : Fin p := ⟨0, hp⟩
  let P (v : V) := ∃ i, Owns f B i v ∧ (graph G f B).Reachable r i
  have hstep : ∀ u v, G.Adj u v → P u → P v := by
    rintro u v he ⟨i, hu, hi⟩
    obtain ⟨j, hv⟩ := hcov v
    refine ⟨j, hv, ?_⟩
    by_cases h : i = j
    · exact h ▸ hi
    · have ha := port_of_exit hport hu he (fun h' ↦ h (hg.unique hdis h' hv))
      have hb := port_of_exit hport hv he.symm (fun h' ↦ h (hg.unique hdis hu h'))
      exact hi.trans (Adj.reachable ⟨h, u, ha, v, hb, he⟩)
  rw [connected_iff_exists_forall_reachable]
  refine ⟨r, fun j ↦ ?_⟩
  obtain ⟨i, hi, h⟩ := prop_walk hstep (hG (f r 0) (f j 0)) ⟨r, .inr ⟨0, rfl⟩, .rfl⟩
  have hij : i = j := hg.unique hdis hi (.inr ⟨0, rfl⟩)
  exact hij ▸ h

/-- A cell truncated to an arbitrary collection of path positions. -/
noncomputable def piece (f : Fin p → Fin 5 ↪ V) (B : Fin p → Finset V)
    (s : Fin p → Finset (Fin 5)) (i : Fin p) : Finset V :=
  (s i).image (f i) ∪ B i

variable {s : Fin p → Finset (Fin 5)}

theorem owns_piece {i : Fin p} {u : V} (hu : u ∈ piece f B s i) : Owns f B i u := by
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact .inr ⟨j, rfl⟩
  · exact .inl hu

theorem Good.sum_card (hg : Good G f B)
    (hdis : ∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j)))
    (s : Fin p → Finset (Fin 5)) (C : Finset (Fin p)) :
    (C.biUnion (piece f B s)).card = ∑ i ∈ C, ((s i).card + (B i).card) := by
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [piece, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (f i).injective]
    apply Finset.disjoint_left.mpr
    intro v hv hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact hg.ext _ _ _ hb
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    exact fun _ hi hj ↦ hij (hg.unique hdis (owns_piece hi) (owns_piece hj))

theorem Good.total [Fintype V] {q : ℕ} (hg : Good G f B)
    (hcard : Fintype.card V = 5 * p + q)
    (hdis : ∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j)))
    (hcov : ∀ v, ∃ i, Owns f B i v) : (∑ i, (B i).card) = q := by
  have hfull : Finset.univ.biUnion (piece f B (fun _ ↦ Finset.univ)) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    obtain ⟨i, hi⟩ := hcov v
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union.mpr ?_⟩
    rcases hi with hi | ⟨j, rfl⟩
    · exact .inr hi
    · exact .inl (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have h := congrArg Finset.card hfull
  rw [hg.sum_card hdis, Finset.sum_add_distrib] at h
  simp only [Finset.card_univ, hcard, Fintype.card_fin, Finset.sum_const, smul_eq_mul, Nat.mul_comm p 5] at h
  exact Nat.add_left_cancel h

/-- Positive prefixes keep every head and all the assigned vertices. -/
theorem head_sub {x : Fin p → Fin 5} {i : Fin p} (hi : x i ≠ 0) :
    insert (f i 0) (B i) ⊆ piece f B (fun a ↦ Finset.Iio (x a)) i := by
  intro u hu
  apply Finset.mem_union.mpr
  rcases Finset.mem_insert.mp hu with rfl | hu
  · exact .inl (Finset.mem_image.mpr ⟨0, Finset.mem_Iio.mpr (by omega), rfl⟩)
  · exact .inr hu

theorem Good.prefix_grows (hg : Good G f B)
    (hstep : ∀ i (a b : Fin 5), a.val + 1 = b.val → G.Adj (f i a) (f i b))
    {x : Fin p → Fin 5} {i : Fin p} (hi : x i ≠ 0) :
    Grows G (piece f B (fun a ↦ Finset.Iio (x a)) i) (f i 0) := by
  have hsub := head_sub (B := B) (f := f) hi
  refine ⟨hsub (Finset.mem_insert_self _ _), ?_⟩
  intro P hr hs u hu
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨⟨n, hn⟩, hn', rfl⟩ := Finset.mem_image.mp hu
    have hlt := Finset.mem_Iio.mp hn'
    clear hn' hu
    induction n with
    | zero => exact hr
    | succ n ih =>
      let k : Fin 5 := ⟨n, by omega⟩
      have hk : k < x i := by exact Nat.lt_of_succ_lt hlt
      have hm (j : Fin 5) (hj : j < x i) :
          f i j ∈ piece f B (fun a ↦ Finset.Iio (x a)) i :=
        Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨j, Finset.mem_Iio.mpr hj, rfl⟩))
      exact hs _ (hm k hk) _ (hm _ hlt) (hstep i k _ rfl) (ih k.isLt (hm k hk) hk)
  · exact (hg.conn i).2 P hr (fun a ha b hb ↦ hs _ (hsub ha) _ (hsub hb)) _
      (Finset.mem_insert_of_mem hu)

/-- Lifting a connected set of live indices through the surviving ports. -/
theorem Good.lift_connected (hg : Good G f B)
    (hstep : ∀ i (a b : Fin 5), a.val + 1 = b.val → G.Adj (f i a) (f i b))
    {T : SimpleGraph (Fin p)} (ht : T ≤ graph G f B)
    {x : Fin p → Fin 5} {C : Finset (Fin p)} (hlive : ∀ i ∈ C, x i ≠ 0)
    (hC : (T.induce (C : Set (Fin p))).Connected) :
    (G.induce ((C.biUnion (piece f B (fun i ↦ Finset.Iio (x i)))) : Set V)).Connected := by
  let D := piece f B (fun i ↦ Finset.Iio (x i))
  let U := C.biUnion D
  have hmem (i : Fin p) (hi : i ∈ C) {u : V} (hu : u ∈ D i) : u ∈ U :=
    Finset.mem_biUnion.mpr ⟨i, hi, hu⟩
  obtain ⟨r⟩ := hC.nonempty
  suffices h : Grows G U (f r.val 0) from h.connected
  refine ⟨hmem _ r.property (hg.prefix_grows hstep (hlive _ r.property)).1, ?_⟩
  intro P hr hs
  have hp (i : Fin p) (hi : i ∈ C) {u : V} (hu : u ∈ D i) (hpu : P u) :
      ∀ v ∈ D i, P v := by
    intro v hv
    have hd : (G.induce (D i : Set V)).Connected :=
      (hg.prefix_grows hstep (hlive _ hi)).connected
    exact prop_walk (P := fun w : (D i : Set V) ↦ P w.val)
      (fun a b h ↦ hs _ (hmem i hi a.property) _ (hmem i hi b.property) h)
      (hd ⟨u, hu⟩ ⟨v, hv⟩) hpu
  let Q (i : (C : Set (Fin p))) := ∀ v ∈ D i.val, P v
  have hQ : Q r := hp _ r.property (hg.prefix_grows hstep (hlive _ r.property)).1 hr
  have hadj : ∀ i j : (C : Set (Fin p)), (T.induce (C : Set (Fin p))).Adj i j → Q i → Q j := by
    intro i j hij hi
    obtain ⟨_, u, hu, v, hv, he⟩ := ht (induce_adj.mp hij)
    have hui : u ∈ D i.val := head_sub (hlive _ i.property) hu
    have hvj : v ∈ D j.val := head_sub (hlive _ j.property) hv
    exact hp _ j.property hvj
      (hs u (hmem _ i.property hui) v (hmem _ j.property hvj) he (hi u hui))
  intro u hu
  obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp hu
  exact (prop_walk hadj (hC r ⟨i, hi⟩) hQ) u h

theorem Good.lift_subset [Fintype V] (hg : Good G f B)
    (hdis : ∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j)))
    (x : Fin p → Fin 5) (C : Finset (Fin p)) :
    C.biUnion (piece f B (fun i ↦ Finset.Iio (x i))) ⊆
      (Finset.univ.image (fun i ↦ f i (x i)))ᶜ := by
  intro u hu
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
  apply Finset.mem_compl.mpr
  intro h
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
  have hij : i = j := hg.unique hdis (owns_piece hi) (.inr ⟨x j, rfl⟩)
  subst j
  rcases Finset.mem_union.mp hi with ha | ha
  · obtain ⟨k, hk, he⟩ := Finset.mem_image.mp ha
    exact (ne_of_lt (Finset.mem_Iio.mp hk)) ((f i).injective he)
  · exact hg.ext _ _ _ ha

end Cell

/-- A common weighted tree controls all legal assignments on the one-port paths.
No restriction on the number of extra vertices is used in this implication. -/
theorem quotient_exists {V : Type} [Fintype V] {p q : ℕ} (hp : 0 < p)
    (hcard : Fintype.card V = 5 * p + q) {G : SimpleGraph V} (ht : G.IsTree)
    (f : Fin p → Fin 5 ↪ V)
    (hdis : ∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j)))
    (hstep : ∀ i (a b : Fin 5), a.val + 1 = b.val → G.Adj (f i a) (f i b))
    (hport : ∀ i j v, G.Adj (f i j) v → v ∉ Set.range (f i) → j = 0) :
    ∃ (T : SimpleGraph (Fin p)) (a : Fin p → ℕ), T.IsTree ∧ (∑ i, a i) = q ∧
      ∀ x : Fin p → Fin 5, Legal G (Finset.univ.image (fun i ↦ f i (x i)))ᶜ →
      ∀ C : Finset (Fin p), (∀ i ∈ C, x i ≠ 0) →
      (T.induce (C : Set (Fin p))).Connected → (∑ i ∈ C, ((x i).val + a i)) ≤ 4 := by
  obtain ⟨B, hg, hcov⟩ := Cell.fill (f := f) hp ht.connected hport
  obtain ⟨T, hle, hT⟩ := (hg.connected hp ht.connected hdis hport hcov).exists_isTree_le
  refine ⟨T, fun i ↦ (B i).card, hT, hg.total hcard hdis hcov, ?_⟩
  intro x hx C hlive hC
  have h := hx _ (hg.lift_subset hdis x C) (hg.lift_connected hstep hle hlive hC)
  rw [hg.sum_card hdis] at h
  simpa only [Fin.card_Iio] using h

end Tree298
