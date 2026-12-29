import Target

namespace Tree298.Port
open SimpleGraph Finset
open scoped Classical
variable {V : Type}

/-- The five vertices subject to a local replacement. -/
noncomputable def block (f : Fin 5 ↪ V) : Finset V := univ.image f

theorem mem_block (f : Fin 5 ↪ V) (i : Fin 5) : f i ∈ block f :=
  mem_image.mpr ⟨i, mem_univ _, rfl⟩

theorem card_block (f : Fin 5 ↪ V) : (block f).card = 5 := by
  rw [block, card_image_of_injective _ f.injective]
  simp

/-- Exterior edges, the two orientations of a port, and the internal path. -/
def wireAdj (G : SimpleGraph V) (f : Fin 5 ↪ V) (a b : V) : Prop :=
  (a ∉ block f ∧ b ∉ block f ∧ G.Adj a b) ∨
  (a = f 0 ∧ b ∉ block f ∧ ∃ t ∈ block f, G.Adj t b) ∨
  (b = f 0 ∧ a ∉ block f ∧ ∃ t ∈ block f, G.Adj t a) ∨
  ∃ i j : Fin 5, a = f i ∧ b = f j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)

/-- Replace the chosen block by a path, with every exterior connection at the head. -/
def rewire (G : SimpleGraph V) (f : Fin 5 ↪ V) : SimpleGraph V where
  Adj := wireAdj G f
  symm := by
    constructor
    intro a b h
    rcases h with ⟨ha, hb, h⟩ | h | h | ⟨i, j, hi, hj, h⟩
    · exact .inl ⟨hb, ha, h.symm⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr ⟨j, i, hj, hi, h.symm⟩))
  loopless := by
    constructor
    intro a h
    rcases h with ⟨_, _, h⟩ | ⟨rfl, hn, _⟩ | ⟨rfl, hn, _⟩ | ⟨i, j, hi, hj, h⟩
    · exact h.ne rfl
    · exact hn (mem_block f 0)
    · exact hn (mem_block f 0)
    · have he := f.injective (hi.symm.trans hj)
      omega

theorem rewire_adj {G : SimpleGraph V} {f : Fin 5 ↪ V} {a b : V} :
    (rewire G f).Adj a b ↔ wireAdj G f a b := Iff.rfl

end Tree298.Port
