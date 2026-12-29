import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-! Vertex sets are counted literally, including distinct sets in the same orbit. -/
namespace Tree298
open SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V]

/-- Every connected induced subgraph on retained vertices has order at most four. -/
def Legal (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ B : Finset V, B ⊆ S → (G.induce (B : Set V)).Connected → B.card ≤ 4

def Maximum (G : SimpleGraph V) (S : Finset V) : Prop :=
  Legal G S ∧ ∀ R : Finset V, Legal G R → R.card ≤ S.card

noncomputable def winners (G : SimpleGraph V) : Finset (Finset V) :=
  Finset.univ.filter (Maximum G)

noncomputable def phi (G : SimpleGraph V) : ℕ := (winners G).card

def value (p q : ℕ) : ℕ :=
  if p = 0 then 1 else 5 ^ (p - 1) + (p + 3 - q).choose p

def Claim : Prop :=
  ∀ p q : ℕ, q ≤ 4 → 0 < 5*p+q →
    (∀ G : SimpleGraph (Fin (5*p+q)), G.IsTree → phi G ≤ value p q) ∧
    (∃ G : SimpleGraph (Fin (5*p+q)), G.IsTree ∧ phi G = value p q)

@[simp] theorem mem_winners (G : SimpleGraph V) (S : Finset V) :
    S ∈ winners G ↔ Maximum G S := by simp [winners]

theorem small (G : SimpleGraph V) (h : Fintype.card V ≤ 4) : phi G = 1 := by
  have hall : ∀ S : Finset V, Legal G S :=
    fun _ B _ _ ↦ (Finset.card_le_univ B).trans h
  have w : winners G = {Finset.univ} := by
    ext S
    rw [mem_winners, Finset.mem_singleton]
    constructor
    · intro hs
      exact Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (hs.2 _ (hall _))
    · rintro rfl
      exact ⟨hall _, fun R _ ↦ Finset.card_le_card (Finset.subset_univ R)⟩
  simp [phi, w]

end Tree298
