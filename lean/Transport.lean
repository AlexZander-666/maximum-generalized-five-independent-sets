import Target
namespace Tree298
open SimpleGraph
open scoped Classical
variable {V W : Type}
variable {G : SimpleGraph V} {H : SimpleGraph W}

theorem legal_back (e : G ≃g H) {S : Finset V} (h : Legal H (S.image e)) : Legal G S := by
  intro B hB hC
  have eq : Set.BijOn e (B : Set V) (↑(B.image e) : Set W) := by
    rw [Finset.coe_image]
    exact e.injective.injOn.bijOn_image
  have := h (B.image e) (Finset.image_mono _ hB) ((e.induce eq).connected_iff.mp hC)
  rwa [Finset.card_image_of_injective _ e.injective] at this

theorem legal_map (e : G ≃g H) {S : Finset V} (h : Legal G S) : Legal H (S.image e) := by
  apply legal_back e.symm
  simpa [Finset.image_image, Function.comp_def] using h

variable [Fintype V] [Fintype W]
theorem phi_le_iso (e : G ≃g H) : phi G ≤ phi H := by
  have hw : (winners G).image (fun S ↦ S.image e) ⊆ winners H := by
    intro R hr
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hr
    have hs := (mem_winners G S).mp hS
    apply (mem_winners H _).mpr
    refine ⟨legal_map e hs.1, ?_⟩
    intro U hu
    have h := hs.2 _ (legal_map e.symm hu)
    rw [Finset.card_image_of_injective _ e.symm.injective] at h
    rwa [Finset.card_image_of_injective _ e.injective]
  have hi : Function.Injective (fun S : Finset V ↦ S.image e) := by
    intro S R h
    simpa [Finset.image_image, Function.comp_def] using
      congrArg (fun U : Finset W ↦ U.image e.symm) h
  have hh := Finset.card_le_card hw
  rwa [Finset.card_image_of_injective _ hi] at hh

theorem phi_iso (e : G ≃g H) : phi G = phi H :=
  le_antisymm (phi_le_iso e) (phi_le_iso e.symm)

theorem lower_transfer (n k : ℕ) (h : Fintype.card V = n) (ht : G.IsTree)
    (hl : k ≤ phi G) : ∃ H : SimpleGraph (Fin n), H.IsTree ∧ k ≤ phi H := by
  let e := Iso.map (Fintype.equivFinOfCardEq h) G
  exact ⟨_, e.isTree_iff.mp ht, (phi_iso e) ▸ hl⟩

theorem small_exists (n : ℕ) (hn : 0 < n) (hs : n ≤ 4) :
    ∃ G : SimpleGraph (Fin n), G.IsTree ∧ phi G = 1 := by
  have h : (completeGraph (Fin n)).Connected :=
    connected_top_iff.mpr ⟨⟨0, hn⟩⟩
  obtain ⟨G,_,ht⟩ := h.exists_isTree_le
  exact ⟨G,ht,small G (by simpa)⟩
end Tree298
