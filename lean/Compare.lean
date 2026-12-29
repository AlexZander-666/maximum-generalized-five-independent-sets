import Encode
import Fiber

/-! A local injection at one block, keeping every other deletion coordinate fixed. -/
namespace Tree298
open SimpleGraph Finset Port
open scoped Classical

variable {V : Type} {G : SimpleGraph V}

/-- Coordinate parameterization of the block by the original embedding. -/
noncomputable def holeEquiv (f : Fin 5 ↪ V) : Fin 5 ≃ block f :=
  Equiv.ofBijective (fun i ↦ ⟨f i, mem_block f i⟩) <| by
    constructor
    · intro i j h
      exact f.injective (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨i, _, rfl⟩ := mem_image.mp (show x ∈ block f from hx)
      exact ⟨i, rfl⟩

/-- Extend an injection between finite sets by the identity outside its domain. -/
theorem injOn_of_card {α : Type} {s t : Finset α} (h : s.card ≤ t.card) :
    ∃ g : α → α, Set.MapsTo g s t ∧ Set.InjOn g s := by
  have hc : Fintype.card s ≤ Fintype.card t := by simpa only [Fintype.card_coe] using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let g (x : α) := if hx : x ∈ s then (e ⟨x, hx⟩).val else x
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    change x ∈ s at hx
    change g x ∈ t
    simp only [g, dif_pos hx]
    exact (e ⟨x, hx⟩).prop
  · intro x hx y hy he
    change x ∈ s at hx
    change y ∈ s at hy
    simp only [g, dif_pos hx, dif_pos hy] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))

variable [Fintype V] {p : ℕ}

theorem code_mono (f : Fin p → Fin 5 ↪ V) (i : Fin p) (hd : Sep f) (ht : G.IsTree)
    (hc : (G.induce (Port.block (f i) : Set V)).Connected) :
    (codes f G).card ≤ (codes f (Port.rewire G (f i))).card := by
  let B := block (f i)
  let H := rewire G (f i)
  let e := holeEquiv (f i)
  have inj (E : Finset V) : ∃ g : B → B, Disjoint B E →
      Set.MapsTo g (choices G B E) (choices H B E) ∧ Set.InjOn g (choices G B E) := by
    by_cases h : Disjoint B E
    · obtain ⟨g, hg⟩ := injOn_of_card (choices_le ht hc h)
      exact ⟨g, fun _ ↦ hg⟩
    · exact ⟨id, fun h' ↦ (h h').elim⟩
  choose g hg using inj
  have dis (x : Fin p → Fin 5) : Disjoint B (outside f x i) :=
    Finset.disjoint_left.mpr fun _ hb he ↦ (mem_sdiff.mp he).2 hb
  have eligible (x : Fin p → Fin 5) (hx : x ∈ codes f G) :
      e (x i) ∈ choices G B (outside f x i) := by
    have hk := (code_iff f x).mp hx
    rw [split_kept f hd x i] at hk
    exact mem_choices.mpr hk
  let move (x : Fin p → Fin 5) := Function.update x i (e.symm (g (outside f x i) (e (x i))))
  have same (x : Fin p → Fin 5) (j : Fin p) (hj : j ≠ i) : move x j = x j :=
    Function.update_of_ne hj _ _
  have at_i (x : Fin p → Fin 5) : e (move x i) = g (outside f x i) (e (x i)) := by
    simp only [move, Function.update_self, Equiv.apply_symm_apply]
  apply Finset.card_le_card_of_injOn move
  · intro x hx
    have h := (hg _ (dis x)).1 (eligible x hx)
    change g (outside f x i) (e (x i)) ∈ choices H B (outside f x i) at h
    rw [← at_i x] at h
    apply (code_iff f _).mpr
    rw [split_kept f hd (move x) i, outside_eq f (same x)]
    exact mem_choices.mp h
  · intro x hx y hy h
    have ho (j : Fin p) (hj : j ≠ i) : x j = y j :=
      (same x j hj).symm.trans ((congrFun h j).trans (same y j hj))
    have he := outside_eq f ho
    have hy' := eligible y hy
    rw [← he] at hy'
    have h' := congrArg e (congrFun h i)
    rw [at_i x, at_i y, ← he] at h'
    have hii := e.injective ((hg _ (dis x)).2 (eligible x hx) hy' h')
    funext j
    by_cases hj : j = i
    · subst j
      exact hii
    · exact ho j hj

end Tree298
