import Normalize
import Under
import Transport
import Construction
namespace Tree298
open SimpleGraph Finset Port
open scoped Classical
variable {V : Type} [Fintype V] {p q : ℕ} {G : SimpleGraph V}
variable (f : Fin p → Fin 5 ↪ V)

theorem normalize_all (hd : Sep f) (ht : G.IsTree)
    (hc : ∀ i, (G.induce (block (f i) : Set V)).Connected)
    (mono : ∀ {H : SimpleGraph V} (i : Fin p), H.IsTree →
      (H.induce (block (f i) : Set V)).Connected →
      (codes f H).card ≤ (codes f (rewire H (f i))).card)
    (s : Finset (Fin p)) :
    ∃ H : SimpleGraph V, H.IsTree ∧ (∀ i, (H.induce (block (f i) : Set V)).Connected) ∧
      (∀ i ∈ s, Wired f H i) ∧ (codes f G).card ≤ (codes f H).card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨G,ht,hc,by simp,le_rfl⟩
  | @insert i s hi ih =>
    obtain ⟨H,hT,hC,hW,hL⟩ := ih
    refine ⟨rewire H (f i),wire_tree _ hT (hC i),keep_blocks f hd i hC,?_,
      hL.trans (mono i hT (hC i))⟩
    intro k hk
    rcases mem_insert.mp hk with rfl|hs
    · exact wired_here _ _
    · exact wired_else _ hd (fun e ↦ hi (e ▸ hs)) (hW k hs)

theorem reduce_tree (ht : G.IsTree) (hcard : Fintype.card V = 5 * p + q) (hq : q ≤ 4)
    (hp : 0 < p)
    (full : ∀ g : Fin p → Fin 5 ↪ V, Sep g →
      (∀ i, (G.induce (block (g i) : Set V)).Connected) →
      (codes g G).card ≤ value p q) : phi G ≤ value p q := by
  obtain ⟨r,B,hb,hc,hd,S,hs,he⟩ := packing_exists ht
  have hdis : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint B :=
    fun _ _ _ _ hij ↦ hd hij
  have h := card_le_univ (univ.biUnion B)
  rw [card_biUnion hdis] at h
  simp [hb] at h
  by_cases hr : r = p
  · subst r
    obtain ⟨g,hg⟩ := label_blocks B hb
    have hd' : Sep g := by
      intro i j hij
      rw [hg,hg]
      exact hd hij
    have hc' : ∀ i, (G.induce (block (g i) : Set V)).Connected := by
      intro i
      rw [hg]
      exact hc i
    exact (get_code g hd' hc' S hs he).trans (full g hd' hc')
  · have hlt : r ≤ p - 1 := by omega
    rw [value, if_neg hp.ne']
    exact (packing_bound G B hd hb hc S hs he).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 5) hlt).trans (Nat.le_add_right _ _))

theorem equality_from_upper
    (hu : ∀ p q : ℕ, 0 < p → q ≤ 4 → ∀ G : SimpleGraph (Fin (5*p+q)),
       G.IsTree → phi G ≤ value p q) : Claim := by
  intro p q hq hn
  by_cases h : p = 0
  · subst p
    simp only [mul_zero,zero_add,value,if_true] at hn ⊢
    exact ⟨fun G _ ↦ (small G (by simpa)).le, small_exists (5 * 0 + q) (by simpa) (by simpa)⟩
  have hp := Nat.pos_of_ne_zero h
  have hc : Fintype.card (StarV p q) = 5*p+q := by simp [StarV,mul_comm]
  obtain ⟨H,hH,hL⟩ := lower_transfer _ _ hc (star_isTree ⟨0,hp⟩) (star_lower _ hq)
  exact ⟨hu p q hp hq,H,hH,le_antisymm (hu p q hp hq H hH) hL⟩
end Tree298
