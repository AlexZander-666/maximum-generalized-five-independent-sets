import Encode
namespace Tree298
open SimpleGraph Finset Port
open scoped Classical
variable {V : Type} {p : ℕ} {G : SimpleGraph V}
variable (f : Fin p → Fin 5 ↪ V)

def Wired (G : SimpleGraph V) (i : Fin p) : Prop :=
  (∀ a b : Fin 5, a.val + 1 = b.val → G.Adj (f i a) (f i b)) ∧
  (∀ j v, G.Adj (f i j) v → v ∉ block (f i) → j = 0)

theorem wired_here (i : Fin p) : Wired f (rewire G (f i)) i := by
  refine ⟨wire_step _,?_⟩
  intro j v h hv
  rcases h with ⟨ha,_⟩ | ⟨ha,_⟩ | ⟨_,ha,_⟩ | ⟨a,b,_,hb,_⟩
  · exact (ha (mem_block _ _)).elim
  · exact (f i).injective ha
  · exact (ha (mem_block _ _)).elim
  · exact (hv (hb.symm ▸ mem_block (f i) b)).elim

theorem wired_else (hd : Sep f) {i k : Fin p} (hki : k ≠ i)
    (h : Wired f G k) : Wired f (rewire G (f i)) k := by
  have out (a : Fin 5) : f k a ∉ block (f i) :=
    fun ht ↦ disjoint_left.mp (hd hki) (mem_block _ _) ht
  refine ⟨fun a b hab ↦ .inl ⟨out a,out b,h.1 a b hab⟩,?_⟩
  intro j v e hv
  rcases e with ⟨_,_,e⟩ | ⟨he,_⟩ | ⟨_,_,t,ht,he⟩ | ⟨a,b,he,_⟩
  · exact h.2 _ _ e hv
  · exact (out j (he.symm ▸ mem_block (f i) 0)).elim
  · exact h.2 _ _ he.symm (fun hk ↦ disjoint_left.mp (hd hki) hk ht)
  · exact (out j (he.symm ▸ mem_block (f i) a)).elim

theorem keep_blocks (hd : Sep f) (i : Fin p)
    (hc : ∀ k, (G.induce (block (f k) : Set V)).Connected) :
    ∀ k, ((rewire G (f i)).induce (block (f k) : Set V)).Connected := by
  intro k
  by_cases h : k = i
  · subst k
    exact block_walk _ (wire_step _)
  apply Connected.mono _ (hc k)
  intro x y he
  exact .inl ⟨fun hx ↦ disjoint_left.mp (hd h) x.property hx,
    fun hy ↦ disjoint_left.mp (hd h) y.property hy,he⟩

theorem label_blocks (B : Fin p → Finset V) (hb : ∀ i, (B i).card = 5) :
    ∃ f : Fin p → Fin 5 ↪ V, ∀ i, block (f i) = B i := by
  let e (i : Fin p) := (equivFinOfCardEq (hb i)).symm
  let f (i : Fin p) : Fin 5 ↪ V :=
    (e i).toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨f,?_⟩
  intro i
  ext v
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact (e i j).property
  · intro h
    obtain ⟨j,hj⟩ := (e i).surjective ⟨v,h⟩
    exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩

end Tree298
