import Target
import Count
import Mathlib.Order.Interval.Finset.Fin

/-!
# A realizing tree for problem 298

The root is the first vertex of path c. A path vertex other than a head has
its immediate predecessor as parent. All heads and all extra leaves point to
the root, which is its own parent and contributes no edge.
-/

namespace Tree298
open SimpleGraph
open scoped Classical

/-- Disjoint labelled paths and the extra labelled leaves. -/
abbrev StarV (p q : ℕ) := (Fin p × Fin 5) ⊕ Fin q

variable {p q : ℕ} (c : Fin p)

/-- A vertex of a labelled path. -/
def pathV (i : Fin p) (j : Fin 5) : StarV p q := Sum.inl (i, j)

/-- Parent in the realizing tree. -/
def starParent : StarV p q → StarV p q
  | .inl (i, j) => if j = 0 then pathV c 0 else pathV i ⟨j.val - 1, by omega⟩
  | .inr _ => pathV c 0

/-- The tree obtained from the parent relation by forgetting direction and the root loop. -/
def starGraph : SimpleGraph (StarV p q) where
  Adj u v := u ≠ v ∧ (starParent c u = v ∨ starParent c v = u)
  symm := ⟨fun _ _ h ↦ ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem alongPath (i : Fin p) (P : Fin 5 → Prop) (h : P 0)
    (step : ∀ j k, P j → (starGraph (q := q) c).Adj (pathV i j) (pathV i k) → P k) :
    ∀ j, P j := by
  rintro ⟨n, hn⟩
  induction n with
  | zero => exact h
  | succ n ih =>
    refine step ⟨n, by omega⟩ _ (ih (by omega)) ⟨?_, .inr ?_⟩
    · simp [pathV]
    · have hnz : (⟨n + 1, hn⟩ : Fin 5) ≠ 0 := by simp
      simp [pathV, starParent, hnz]

theorem star_connected : (starGraph (q := q) c).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨pathV c 0, ?_⟩
  rintro (⟨i, j⟩ | t)
  · refine alongPath (q := q) c i
      (fun k ↦ (starGraph (q := q) c).Reachable (pathV c 0) (pathV i k)) ?_
      (fun _ _ h hadj ↦ h.trans hadj.reachable) j
    by_cases hi : i = c
    · subst i
      exact .rfl
    · exact Adj.reachable ⟨by simp [pathV, Ne.symm hi], .inr (by simp [pathV, starParent])⟩
  · exact Adj.reachable ⟨by simp [pathV], .inr rfl⟩

/-- Every edge arises from a non-root vertex, so connectivity forces a tree. -/
theorem star_isTree : (starGraph (q := q) c).IsTree := by
  let G := starGraph (q := q) c
  let root : StarV p q := pathV c 0
  let E (v : StarV p q) := s(v, starParent c v)
  have hRoot : starParent c root = root := by simp [root, pathV, starParent]
  have hsub : G.edgeFinset ⊆ (Finset.univ.erase root).image E := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro he
      have ha : G.Adj u v := (G.mem_edgeSet).mp (mem_edgeFinset.mp he)
      rcases ha with ⟨hne, huv | hvu⟩
      · have hu : u ≠ root := by
          rintro rfl
          exact hne (hRoot.symm.trans huv)
        exact Finset.mem_image.mpr ⟨u, by simp [hu], by simp [E, huv]⟩
      · have hv : v ≠ root := by
          rintro rfl
          exact hne (hvu.symm.trans hRoot)
        exact Finset.mem_image.mpr ⟨v, by simp [hv], by rw [show E v = s(v, u) by simp [E, hvu],
          Sym2.eq_swap]⟩
  have hc : G.Connected := star_connected c
  refine isTree_iff_connected_and_card.mpr ⟨hc,
    le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  change Nat.card G.edgeSet + 1 ≤ Nat.card (StarV p q)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
  have h := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ root), Finset.card_univ] at h
  have hp : 0 < Fintype.card (StarV p q) := Fintype.card_pos_iff.mpr ⟨root⟩
  omega


/-- All five vertices of path i. -/
def pathBlock (i : Fin p) : Finset (StarV p q) :=
  Finset.univ.image (pathV i)

theorem pathBlock_card (i : Fin p) : (pathBlock (q := q) i).card = 5 := by
  have hinj : Function.Injective (pathV (q := q) i) := by
    intro a b h
    simpa [pathV] using h
  rw [pathBlock, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

theorem mem_pathBlock (i : Fin p) (j : Fin 5) :
    pathV i j ∈ pathBlock (q := q) i :=
  Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

theorem pathBlock_connected (i : Fin p) :
    ((starGraph (q := q) c).induce (pathBlock (q := q) i : Set (StarV p q))).Connected := by
  let f (j : Fin 5) : (pathBlock (q := q) i : Set (StarV p q)) := ⟨pathV i j, mem_pathBlock i j⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨f 0, ?_⟩
  rintro ⟨u, hu⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (show u ∈ pathBlock (q := q) i from hu)
  exact alongPath (q := q) c i
    (fun k ↦ ((starGraph c).induce (pathBlock (q := q) i : Set (StarV p q))).Reachable (f 0) (f k))
    .rfl (fun _ _ h hadj ↦ h.trans (Adj.reachable hadj)) j

/-- A legal set must miss at least one vertex of each of the disjoint paths. -/
theorem star_misses {R : Finset (StarV p q)} (hr : Legal (starGraph c) R) (i : Fin p) :
    ∃ j : Fin 5, pathV i j ∉ R := by
  by_contra h
  push Not at h
  have hsub : pathBlock i ⊆ R := by
    intro u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact h j
  have hb := hr _ hsub (pathBlock_connected c i)
  rw [pathBlock_card] at hb
  omega

/-- Retain the complement of the single omitted vertex on each path. -/
def starSet (x : Fin p → Fin 5) : Finset (StarV p q) :=
  (Finset.univ.image (fun i ↦ pathV i (x i)))ᶜ

@[simp] theorem mem_starSet (x : Fin p → Fin 5) (i : Fin p) (j : Fin 5) :
    pathV i j ∈ starSet (q := q) x ↔ j ≠ x i := by
  simp [starSet, pathV, ne_comm]

theorem starSet_injective : Function.Injective (starSet (p := p) (q := q)) := by
  intro x y h
  funext i
  have hx : pathV i (x i) ∉ starSet (q := q) x := by simp
  rw [h, mem_starSet] at hx
  exact not_not.mp hx

theorem starSet_card (x : Fin p → Fin 5) :
    (starSet (q := q) x).card = Fintype.card (StarV p q) - p := by
  have hinj : Function.Injective (fun i ↦ pathV (q := q) i (x i)) := by
    intro i j h
    exact (Prod.mk.inj (Sum.inl.inj h)).1
  rw [starSet, Finset.card_compl, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]

theorem starSet_maximum {x : Fin p → Fin 5}
    (hs : Legal (starGraph c) (starSet (q := q) x)) :
    Maximum (starGraph c) (starSet (q := q) x) := by
  refine ⟨hs, ?_⟩
  intro R hr
  choose y hy using star_misses c hr
  rw [starSet_card, ← starSet_card (q := q) y]
  apply Finset.card_le_card
  intro u hu
  apply Finset.mem_compl.mpr
  intro h
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
  exact hy i hu

/-- A color records a set containing the whole component. The color `none`
collects prefixes and fixed leaves when the central head survives. -/
def starColor (x : Fin p → Fin 5) : StarV p q → Option (Fin p ⊕ Fin q)
  | .inl (i, j) => if x c = 0 ∨ x i < j then some (.inl i) else none
  | .inr t => if x c = 0 then some (.inr t) else none

theorem color_parent (x : Fin p → Fin 5) (u : StarV p q)
    (hu : u ∈ starSet x) (hv : starParent c u ∈ starSet x) :
    starColor c x u = starColor c x (starParent c u) := by
  have hhead (h : starParent c u = pathV c 0) : x c ≠ 0 := by
    rw [h, mem_starSet] at hv
    exact Ne.symm hv
  rcases u with ⟨i, j⟩ | t
  · by_cases hj : j = 0
    · subst j
      have h := hhead (by simp [starParent])
      simp [starParent, starColor, pathV, h]
    · let k : Fin 5 := ⟨j.val - 1, by omega⟩
      have h : starParent c (Sum.inl (i, j) : StarV p q) = pathV i k :=
        if_neg hj
      rw [h, mem_starSet] at hv
      rw [h]
      have hiff : x i < j ↔ x i < k := by
        have hk : k.val = j.val - 1 := rfl
        omega
      simp [pathV, starColor, hiff]
  · have h := hhead rfl
    simp [starParent, starColor, pathV, h]

/-- Any retained connected induced subgraph has a single color. -/
theorem star_monoColor {x : Fin p → Fin 5} {B : Finset (StarV p q)}
    (hB : B ⊆ starSet x) (hconn : ((starGraph c).induce (B : Set (StarV p q))).Connected) :
    ∃ a, ∀ u ∈ B, starColor c x u = a := by
  obtain ⟨v⟩ := hconn.nonempty
  refine ⟨starColor c x v.val, ?_⟩
  have hadj : ∀ u w : (B : Set (StarV p q)),
      ((starGraph c).induce (B : Set (StarV p q))).Adj u w →
      starColor c x u.val = starColor c x w.val := by
    intro u w hw
    have hu := hB (show u.val ∈ B from u.property)
    have hv := hB (show w.val ∈ B from w.property)
    rcases (induce_adj.mp hw).2 with h | h
    · rw [← h] at hv ⊢
      exact color_parent c x _ hu hv
    · rw [← h] at hu ⊢
      exact (color_parent c x _ hv hu).symm
  have hreach (a b : (B : Set (StarV p q))) :
      starColor c x a.val = starColor c x b.val := by
    obtain ⟨w⟩ := hconn a b
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  exact fun u hu ↦ hreach ⟨u, hu⟩ v

/-- Prefixes of all paths together with all extra leaves. -/
def starCore (x : Fin p → Fin 5) : Finset (StarV p q) :=
  (Finset.univ.biUnion (fun i ↦ (Finset.Iio (x i)).image (pathV i))) ∪
    (Finset.univ.image Sum.inr)

@[simp] theorem mem_starCore (x : Fin p → Fin 5) (i : Fin p) (j : Fin 5) :
    pathV i j ∈ starCore (q := q) x ↔ j < x i := by
  simp [starCore, pathV]

@[simp] theorem leaf_starCore (x : Fin p → Fin 5) (t : Fin q) :
    Sum.inr t ∈ starCore x := by
  simp [starCore]

theorem starCore_card (x : Fin p → Fin 5) :
    (starCore (q := q) x).card = (∑ i, (x i).val) + q := by
  have hinj (i : Fin p) : Function.Injective (pathV (q := q) i) := by
    intro a b h
    simpa [pathV] using h
  rw [starCore, Finset.card_union_of_disjoint, Finset.card_biUnion]
  · simp only [Finset.card_image_of_injective _ (hinj _), Fin.card_Iio,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨l, _, heq⟩ := Finset.mem_image.mp hj
    exact hij (Prod.mk.inj (Sum.inl.inj heq.symm)).1
  · rw [Finset.disjoint_left]
    intro v hv h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨t, _, heq⟩ := Finset.mem_image.mp h
    cases heq

/-- Every admissible prefix assignment gives a legal retained set. -/
theorem starSet_legal {x : Fin p → Fin 5}
    (hx : x c = 0 ∨ (∑ i, (x i).val) + q ≤ 4) :
    Legal (starGraph c) (starSet (q := q) x) := by
  intro B hB hc
  obtain ⟨a, ha⟩ := star_monoColor c hB hc
  rcases a with _ | (i | t)
  · have hne : x c ≠ 0 := by
      intro h
      obtain ⟨⟨u, hu⟩⟩ := hc.nonempty
      have heq := ha u hu
      rcases u with ⟨i, j⟩ | k <;> simp [starColor, h] at heq
    have hsub : B ⊆ starCore x := by
      rintro (⟨i, j⟩ | t) hu
      · have heq := ha _ hu
        simp [starColor, hne] at heq
        have hnj := (mem_starSet x i j).mp (hB hu)
        exact (mem_starCore x i j).mpr (by omega)
      · exact leaf_starCore x _
    exact (Finset.card_le_card hsub).trans ((starCore_card x).trans_le (hx.resolve_left hne))
  · have hsub : B ⊆ (pathBlock i).erase (pathV i (x i)) := by
      intro u hu
      have heq := ha u hu
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · rintro rfl
        exact (mem_starSet x i (x i)).mp (hB hu) rfl
      · rcases u with ⟨k, j⟩ | l
        · simp only [starColor] at heq
          split at heq
          · have hki := Sum.inl.inj (Option.some.inj heq)
            subst k
            exact mem_pathBlock i j
          · contradiction
        · simp [starColor] at heq
    have h := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (mem_pathBlock _ _), pathBlock_card] at h
    exact h
  · have hsub : B ⊆ {Sum.inr t} := by
      intro u hu
      have heq := ha u hu
      rcases u with ⟨i, j⟩ | k
      · simp [starColor] at heq
      · simp only [starColor] at heq
        split at heq
        · exact Finset.mem_singleton.mpr (congrArg Sum.inr (Sum.inr.inj (Option.some.inj heq)))
        · contradiction
    exact (Finset.card_le_card hsub).trans (by simp)

theorem star_lower (hq : q ≤ 4) :
    value p q ≤ phi (starGraph (q := q) c) := by
  let A := {x : Fin p → Fin 5 // x c = 0 ∨ (∑ i, (x i).val) + q ≤ 4}
  let f (x : A) : ↥(winners (starGraph (q := q) c)) :=
    ⟨starSet x.val, (mem_winners _ _).mpr (starSet_maximum c (starSet_legal c x.property))⟩
  have hi : Function.Injective f := fun x y h ↦
    Subtype.ext (starSet_injective (congrArg Subtype.val h))
  have h := Fintype.card_le_of_injective f hi
  have hp : p ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt c.isLt)
  rw [Fintype.card_coe] at h
  change Fintype.card {x : Fin p → Fin 5 // x c = 0 ∨ (∑ i, (x i).val) + q ≤ 4} ≤ _ at h
  rw [P298.card_star c hq, Fintype.card_fin] at h
  simpa only [value, if_neg hp, phi] using h

end Tree298
