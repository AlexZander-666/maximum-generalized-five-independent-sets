import RewriteTree
import Port

namespace Tree298
open SimpleGraph Finset Port
open scoped Classical
variable {V : Type} [Fintype V] {p : ℕ} {G : SimpleGraph V}
variable (f : Fin p → Fin 5 ↪ V)

def Sep : Prop := Pairwise fun i j ↦ Disjoint (block (f i)) (block (f j))

noncomputable def kept (x : Fin p → Fin 5) : Finset V :=
  (univ.image fun i ↦ f i (x i))ᶜ

noncomputable def codes (G : SimpleGraph V) : Finset (Fin p → Fin 5) :=
  univ.filter fun x ↦ Legal G (kept f x)

theorem code_iff (x : Fin p → Fin 5) : x ∈ codes f G ↔ Legal G (kept f x) := by
  simp [codes]

theorem get_code (hd : Sep f)
    (hc : ∀ i, (G.induce (block (f i) : Set V)).Connected)
    (S : Finset V) (hs : Legal G S) (he : S.card + p = Fintype.card V) :
    phi G ≤ (codes f G).card := by
  have sub : winners G ⊆ (codes f G).image (kept f) := by
    intro R hR
    have opt := (mem_winners G R).mp hR
    have hole (i : Fin p) : ∃ t, f i t ∉ R := by
      by_contra! hh
      have hsub : block (f i) ⊆ R := by
        intro v hv
        obtain ⟨k,_,rfl⟩ := mem_image.mp hv
        exact hh k
      have := opt.1 _ hsub (hc i)
      rw [card_block] at this
      omega
    choose x hx using hole
    have inj : Function.Injective (fun i ↦ f i (x i)) := by
      intro i j h
      by_contra hij
      have hi := mem_block (f i) (x i)
      rw [show f i (x i) = f j (x j) from h] at hi
      exact disjoint_left.mp (hd hij) hi (mem_block _ _)
    have eq : univ.image (fun i ↦ f i (x i)) = Rᶜ := by
      apply eq_of_subset_of_card_le
      · intro v hv
        obtain ⟨i,_,rfl⟩ := mem_image.mp hv
        exact mem_compl.mpr (hx i)
      · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin, card_compl]
        have := opt.2 S hs
        omega
    have h : kept f x = R := by rw [kept, eq, compl_compl]
    exact mem_image.mpr ⟨x,(code_iff f _).mpr (h.symm ▸ opt.1),h⟩
  exact (card_le_card sub).trans card_image_le

noncomputable def outside (x : Fin p → Fin 5) (i : Fin p) := kept f x \ block (f i)

theorem split_kept (hd : Sep f) (x : Fin p → Fin 5) (i : Fin p) :
    kept f x = outside f x i ∪ (block (f i)).erase (f i (x i)) := by
  ext v
  by_cases hv : v ∈ block (f i)
  · simp only [outside, mem_union,mem_sdiff,mem_erase,hv,not_true_eq_false,
      and_false, false_or,and_true,kept,mem_compl,mem_image,mem_univ,true_and]
    constructor
    · exact fun h e ↦ h ⟨i,e.symm⟩
    · rintro h ⟨j,hj⟩
      by_cases e : i = j
      · subst j; exact h hj.symm
      · exact disjoint_left.mp (hd e) hv (hj ▸ mem_block (f j) (x j))
  · simp [outside,hv]

theorem outside_eq {x y : Fin p → Fin 5} {i : Fin p} (h : ∀ j, j ≠ i → x j = y j) :
    outside f x i = outside f y i := by
  ext v
  by_cases hv : v ∈ block (f i)
  · simp [outside,hv]
  have e : (∃ j, f j (x j) = v) ↔ (∃ j, f j (y j) = v) := by
    constructor
    · rintro ⟨j,hj⟩
      by_cases he : j = i
      · subst j; exact (hv (hj ▸ mem_block (f i) (x i))).elim
      exact ⟨j,by rwa [← h j he]⟩
    · rintro ⟨j,hj⟩
      by_cases he : j = i
      · subst j; exact (hv (hj ▸ mem_block (f i) (y i))).elim
      exact ⟨j,by rwa [h j he]⟩
  simp [outside,kept,e]
end Tree298
