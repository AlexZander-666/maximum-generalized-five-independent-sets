import Target

namespace Tree298
open SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] {r : ℕ}

/-- With r disjoint forbidden sets and a feasible set of size |V|-r,
each optimum is determined by its r missing vertices. -/
theorem packing_bound (G : SimpleGraph V) (B : Fin r → Finset V)
    (hd : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (hc : ∀ i, (B i).card = 5)
    (ht : ∀ i, (G.induce (B i : Set V)).Connected)
    (S : Finset V) (hs : Legal G S) (he : S.card + r = Fintype.card V) :
    phi G ≤ 5 ^ r := by
  let W := ↥(winners G)
  have opt (w : W) : Maximum G w.val := (mem_winners G _).mp w.property
  have hole (w : W) (i : Fin r) : ∃ v : ↥(B i), v.val ∉ w.val := by
    by_contra! hh
    have hle := (opt w).1 (B i) (fun v hv ↦ hh ⟨v,hv⟩) (ht i)
    rw [hc] at hle
    omega
  choose f hf using hole
  have recov (w : W) : Finset.univ.image (fun i ↦ (f w i).val) = w.valᶜ := by
    have inj : Function.Injective (fun i ↦ (f w i).val) := by
      intro i j h
      by_contra hij
      have hi := (f w i).property
      rw [show (f w i).val = (f w j).val from h] at hi
      exact Finset.disjoint_left.mp (hd hij) hi (f w j).property
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_compl.mpr (hf w i)
    · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin,
        Finset.card_compl]
      have := (opt w).2 S hs
      omega
  have hinj : Function.Injective f := by
    intro w z hw
    apply Subtype.ext
    apply compl_injective
    rw [← recov w, ← recov z, hw]
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_pi] at hcard
  simpa [W, phi, hc, -mem_winners] using hcard
end Tree298
