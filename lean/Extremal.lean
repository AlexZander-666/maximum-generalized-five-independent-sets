import Iterate
import Compare
import Quotient
import Star
import Residues

/-! The extremal bound and attainment, with all tree hypotheses discharged. -/
namespace Tree298
open SimpleGraph Finset Port
open scoped Classical

theorem upper {V : Type} [Fintype V] {p q : ℕ} (hp : 0 < p) (hq : q ≤ 4)
    (hcard : Fintype.card V = 5 * p + q) {G : SimpleGraph V} (ht : G.IsTree) :
    phi G ≤ value p q := by
  apply reduce_tree ht hcard hq hp
  intro f hd hc
  obtain ⟨H,hT,_,hw,hL⟩ :=
    normalize_all f hd ht hc (fun i h h' ↦ code_mono f i hd h h') univ
  have hw' (i) := hw i (mem_univ _)
  have hdis : ∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro v ⟨a,rfl⟩ ⟨b,hb⟩
    exact disjoint_left.mp (hd hij) (mem_block _ _) (hb ▸ mem_block (f j) b)
  have hport : ∀ i j v, H.Adj (f i j) v → v ∉ Set.range (f i) → j = 0 := by
    intro i j v e hv
    apply (hw' i).2 j v e
    intro hin
    obtain ⟨t,_,ht'⟩ := mem_image.mp hin
    exact hv ⟨t,ht'⟩
  obtain ⟨T,a,hTree,ha,hc'⟩ :=
    quotient_exists hp hcard hT f hdis (fun i ↦ (hw' i).1) hport
  have hsub : codes f H ⊆ vectors T a := by
    intro x hx
    apply mem_vectors.mpr
    intro C hC hl
    exact hc' x ((code_iff f _).mp hx) C
      (fun i hi e ↦ by simpa [e] using hl i hi) hC
  apply hL.trans
  apply (card_le_card hsub).trans
  simpa only [value, if_neg hp.ne', Fintype.card_fin] using vectors_le hTree a ha hq

theorem extremal : Claim :=
  equality_from_upper fun _ _ hp hq _ ht ↦ upper hp hq (Fintype.card_fin _) ht

theorem realizes {p q : ℕ} (c : Fin p) (hq : q ≤ 4) :
    (starGraph (q := q) c).IsTree ∧ phi (starGraph (q := q) c) = value p q := by
  have hc : Fintype.card (StarV p q) = 5 * p + q := by simp [StarV,mul_comm]
  exact ⟨star_isTree c, le_antisymm (upper (Nat.zero_lt_of_lt c.isLt) hq hc
    (star_isTree c)) (star_lower c hq)⟩

end Tree298
