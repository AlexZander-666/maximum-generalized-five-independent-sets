import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting admissible prefix assignments for the star in problem 298

An index labels a five-vertex path, and its value records the position of the omitted
vertex starting from zero at the head. The center is an arbitrary distinguished index.
The graph-theoretic characterization of feasible assignments is separate.
-/

namespace P298

variable {α : Type*} [DecidableEq α] (c : α)

/-- When the center is absent, every other prefix can be chosen freely. -/
def absentEquiv :
    {x : α → Fin 5 // x c = 0} ≃ ({i : α // i ≠ c} → Fin 5) where
  toFun x i := x.1 i.1
  invFun y := ⟨fun i ↦ if h : i = c then 0 else y ⟨i, h⟩, by simp⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases h : i = c
    · subst i
      simp [x.property]
    · simp [h]
  right_inv y := by
    funext i
    simp [i.property]

variable [Fintype α]

/-- The present center contributes a compulsory unit in addition to the free mass. -/
abbrev Present (q : ℕ) :=
  {x : α → Fin 5 // 0 < (x c).val ∧ (∑ i, (x i).val) + q ≤ 4}

/-- The extra slot `none` stores the unused capacity. -/
abbrev Allocation (α : Type*) [Fintype α] (d : ℕ) :=
  {y : Option α → ℕ // ∑ i, y i = d}

variable {q d : ℕ}

omit [DecidableEq α] in
lemma allocation_sum (y : Allocation α d) :
    y.val none + ∑ i, y.val (some i) = d := by
  rw [← Fintype.sum_option]
  exact y.property

lemma entry_le_sum {ι : Type*} [Fintype ι] (v : ι → ℕ) (j : ι) :
    v j ≤ ∑ i, v i :=
  Finset.single_le_sum (f := v) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- Restore the central unit. The bound on the total implies all coordinate bounds. -/
def restore (hd : d + q = 3) (y : Allocation α d) : Present c q :=
  ⟨fun i ↦ ⟨y.val (some i) + if i = c then 1 else 0, by
    have := entry_le_sum y.val (some i)
    rw [y.property] at this
    split <;> omega⟩, by
    constructor
    · simp
    · change (∑ i, (y.val (some i) + if i = c then 1 else 0)) + q ≤ 4
      rw [Finset.sum_add_distrib]
      have := allocation_sum y
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      omega⟩

/-- Reconstruction is one-to-one, including the slack determined by the total. -/
theorem restore_bijective (hd : d + q = 3) : Function.Bijective (restore c hd) := by
  constructor
  · intro a b hab
    have hs : ∀ i, a.val (some i) = b.val (some i) := by
      intro i
      have hi := congrArg (fun z : Present c q ↦ (z.val i).val) hab
      exact Nat.add_right_cancel hi
    apply Subtype.ext
    funext i
    cases i with
    | some i => exact hs i
    | none =>
      have ha := allocation_sum a
      have hb := allocation_sum b
      simp_rw [hs] at ha
      omega
  · rintro ⟨x, hx, hsum⟩
    let f (i : α) := (x i).val - if i = c then 1 else 0
    have hf (i : α) : f i + (if i = c then 1 else 0) = (x i).val := by
      by_cases hi : i = c
      · subst i
        simp only [f, if_true]
        omega
      · simp [f, hi]
    have hbound : ∑ i, f i ≤ d := by
      have hEq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hf i)
      rw [Finset.sum_add_distrib] at hEq
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hEq
      omega
    let y : Allocation α d := ⟨fun i ↦ Option.elim i (d - ∑ i, f i) f, by
      rw [Fintype.sum_option]
      exact Nat.sub_add_cancel hbound⟩
    refine ⟨y, Subtype.ext ?_⟩
    funext i
    exact Fin.ext (hf i)

/-- For four leaves a positive center is impossible. For at most three leaves use
the equivalence with multisets of size `3-q` on the path indices plus a slack slot. -/
theorem card_present (hq : q ≤ 4) :
    Fintype.card (Present c q) = (Fintype.card α + 3 - q).choose (Fintype.card α) := by
  by_cases h : q ≤ 3
  · let e := (Sym.equivNatSumOfFintype (Option α) (3 - q)).trans
      (Equiv.ofBijective (restore c (q := q) (d := 3 - q) (by omega))
        (restore_bijective c (by omega)))
    rw [← Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_option]
    rw [show Fintype.card α + 1 + (3 - q) - 1 = Fintype.card α + (3 - q) by omega,
        show Fintype.card α + 3 - q = Fintype.card α + (3 - q) by omega,
        Nat.choose_symm_add]
  · have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨c⟩
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    apply Fintype.card_eq_zero_iff.mpr
    constructor
    rintro ⟨x, hx, hsum⟩
    have hle := entry_le_sum (fun i ↦ (x i).val) c
    omega

/-- Exact cardinality of star prefix assignments, with no restriction on the index
type beyond finiteness and a choice of center. -/
theorem card_star (hq : q ≤ 4) :
    Fintype.card {x : α → Fin 5 // x c = 0 ∨ (∑ i, (x i).val) + q ≤ 4} =
      5 ^ (Fintype.card α - 1) + (Fintype.card α + 3 - q).choose (Fintype.card α) := by
  let P := fun x : α → Fin 5 ↦ x c = 0
  let Q := fun x : α → Fin 5 ↦ 0 < (x c).val ∧ (∑ i, (x i).val) + q ≤ 4
  have hd : Disjoint P Q := by
    intro r hr hr' x hx
    have hz : x c = 0 := hr x hx
    have hp : 0 < (x c).val := (hr' x hx).1
    simp [hz] at hp
  have he : ∀ x : α → Fin 5, (x c = 0 ∨ (∑ i, (x i).val) + q ≤ 4) ↔ P x ∨ Q x := by
    intro x
    unfold P Q
    omega
  rw [Fintype.card_congr (Equiv.subtypeEquivRight he), Fintype.card_subtype_or_disjoint P Q hd]
  have hz : Fintype.card {i : α // i ≠ c} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl (· = c), Fintype.card_subtype_eq]
  exact congrArg₂ Nat.add (by
    rw [Fintype.card_congr (absentEquiv c), Fintype.card_fun, Fintype.card_fin, hz])
    (card_present c hq)

/-- Formula (1) for the prefix model with `p` labelled paths. -/
theorem card_star_fin {p : ℕ} (hp : 1 ≤ p) (hq : q ≤ 4) :
    Fintype.card {x : Fin p → Fin 5 //
      x ⟨0, hp⟩ = 0 ∨ (∑ i, (x i).val) + q ≤ 4} =
      5 ^ (p - 1) + (p + 3 - q).choose p := by
  simpa only [Fintype.card_fin] using card_star (α := Fin p) ⟨0, hp⟩ hq

end P298
