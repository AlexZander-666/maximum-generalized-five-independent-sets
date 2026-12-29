import ShiftCover

/-! Inject feasible vectors into those on the shifted graph by recoding two coordinates. -/

namespace Tree298
open SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {u v : V} {a : V → ℕ} {x y : V → Fin 5}

namespace Moving

/-- Recoding constraints keep all exterior coordinates fixed. -/
def Codes (G : SimpleGraph V) (a : V → ℕ) (u v : V) (x y : V → Fin 5) : Prop :=
  (∀ i, i ≠ u → i ≠ v → y i = x i) ∧
    ((y u).val, (y v).val) =
      send (load G a x u v) (load G a x v u) (x u).val (x v).val

theorem codes_exists (hf : Feasible G a x) (h : G.Adj u v) :
    ∃ y, Codes G a u v x y := by
  let p := send (load G a x u v) (load G a x v u) (x u).val (x v).val
  have hbd : p.1 < 5 ∧ p.2 < 5 := by
    unfold p send
    split
    · rename_i hs
      have := side_bound hf u v hs.1
      simp only
      omega
    exact ⟨(x u).isLt, (x v).isLt⟩
  refine ⟨fun i ↦ if i = u then ⟨p.1, hbd.1⟩ else if i = v then ⟨p.2, hbd.2⟩ else x i,
    ?_, ?_⟩
  · intro i hu hv
    simp [hu, hv]
  · simp [h.ne', p]

theorem decode {z : V → Fin 5} (hf : Feasible G a x) (hf' : Feasible G a z)
    (hc : Codes G a u v x y) (hc' : Codes G a u v z y) : x = z := by
  have he : ∀ i, i ≠ u → i ≠ v → x i = z i :=
    fun i hu hv ↦ (hc.1 i hu hv).symm.trans (hc'.1 i hu hv)
  have ha := load_congr (G := G) (a := a) he
  have hb := load_congr (G := G) (a := a) (u := v) (v := u) (fun i hv hu ↦ he i hu hv)
  have hp := hc.2.symm.trans hc'.2
  rw [← ha, ← hb] at hp
  have hy : (x v).val ≤ 4 - load G a x v u := by
    by_cases hv : 0 < (x v).val
    · have := side_bound hf v u hv
      omega
    omega
  have hz : (z v).val ≤ 4 - load G a x v u := by
    rw [hb]
    by_cases hv : 0 < (z v).val
    · have := side_bound hf' v u hv
      omega
    omega
  obtain ⟨h₁, h₂⟩ := send_injective _ _ _ _ _ _ hy hz hp
  funext i
  by_cases hu : i = u
  · exact hu.symm ▸ Fin.ext h₁
  by_cases hv : i = v
  · exact hv.symm ▸ Fin.ext h₂
  exact he i hu hv

/-- When the center survives, both old sides fit together. If both old endpoints
were live use their actual union, so no disjointness assumption is needed. -/
theorem center_bound (hf : Feasible G a x) (h : G.Adj u v)
    (hc : Codes G a u v x y) (hy : 0 < (y u).val) :
    (y u).val + (y v).val + a u + a v +
      ∑ i ∈ side G (outside x u v) u ∪ side G (outside x u v) v,
        ((x i).val + a i) ≤ 4 := by
  have hp := hc.2
  unfold send at hp
  split at hp
  · simp only [Prod.mk.injEq] at hp
    omega
  rename_i hn
  simp only [Prod.mk.injEq] at hp
  have hu : 0 < (x u).val := by omega
  by_cases hv : 0 < (x v).val
  · have := two_live hf h hu hv
    omega
  have hle : (x u).val + load G a x u v + load G a x v u ≤ 4 := by omega
  unfold load at hle
  rw [outside_swap x v u] at hle
  have he := Finset.sum_union_inter (s₁ := side G (outside x u v) u)
    (s₂ := side G (outside x u v) v) (f := fun i ↦ (x i).val + a i)
  omega

theorem codes_feasible (hf : Feasible G a x) (h : G.Adj u v) (hc : Codes G a u v x y) :
    Feasible (shift G u v) (shiftLoad a u v) y := by
  intro C hcon hpos
  by_cases hu : u ∈ C
  · let S := side G (outside x u v) u ∪ side G (outside x u v) v
    have hs : S ⊆ outside x u v :=
      Finset.union_subset (side_spec ..).1 (side_spec ..).1
    have hcov : (C.erase u).erase v ⊆ S := by
      apply covered h hcon hu
      intro i hi hiu hiv
      exact mem_outside.mpr ⟨hiu, hiv, hc.1 i hiu hiv ▸ hpos i hi⟩
    have hsub : C ⊆ insert u (insert v S) := by
      intro i hi
      by_cases hiu : i = u
      · exact Finset.mem_insert.mpr (.inl hiu)
      by_cases hiv : i = v
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (.inl hiv))
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hcov (Finset.mem_erase.mpr ⟨hiv, Finset.mem_erase.mpr ⟨hiu, hi⟩⟩)))
    have hnu : u ∉ insert v S := by
      intro hi
      rcases Finset.mem_insert.mp hi with he | hi
      · exact h.ne he
      exact (mem_outside.mp (hs hi)).1 rfl
    have hnv : v ∉ S := fun hi ↦ (mem_outside.mp (hs hi)).2.1 rfl
    apply (Finset.sum_le_sum_of_subset hsub).trans
    rw [Finset.sum_insert hnu, Finset.sum_insert hnv]
    have he : ∑ i ∈ S, ((y i).val + shiftLoad a u v i) =
        ∑ i ∈ S, ((x i).val + a i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      obtain ⟨hiu, hiv, _⟩ := mem_outside.mp (hs hi)
      simp [hc.1 i hiu hiv, shiftLoad, hiu, hiv]
    rw [he]
    simp only [shiftLoad, h.ne', if_false, if_true, add_zero]
    have hb := center_bound hf h hc (hpos u hu)
    unfold S
    omega
  by_cases hv : v ∈ C
  · rw [only_leaf h hcon hu hv, Finset.sum_singleton]
    simp only [shiftLoad, h.ne', if_false, if_true, add_zero]
    exact Nat.le_of_lt_succ (y v).isLt
  have hsame (i : V) (hi : i ∈ C) : y i = x i ∧ shiftLoad a u v i = a i := by
    have hiu : i ≠ u := fun he ↦ hu (he ▸ hi)
    have hiv : i ≠ v := fun he ↦ hv (he ▸ hi)
    exact ⟨hc.1 i hiu hiv, by simp [shiftLoad, hiu, hiv]⟩
  have hb := hf C (same_outside hcon hu hv) (fun i hi ↦ (hsame i hi).1 ▸ hpos i hi)
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hb
  intro i hi
  rw [(hsame i hi).1, (hsame i hi).2]

end Moving

open Moving in
theorem shift_le (a : V → ℕ) (h : G.Adj u v) :
    (vectors G a).card ≤ (vectors (shift G u v) (shiftLoad a u v)).card := by
  have hex : ∀ x : ↥(vectors G a), ∃ y, Codes G a u v x.val y :=
    fun x ↦ codes_exists (mem_vectors.mp x.property) h
  choose f hf using hex
  let g : ↥(vectors G a) → ↥(vectors (shift G u v) (shiftLoad a u v)) :=
    fun x ↦ ⟨f x, mem_vectors.mpr (codes_feasible (mem_vectors.mp x.property) h (hf x))⟩
  have hinj : Function.Injective g := by
    intro x z he
    have he' : f x = f z := congrArg Subtype.val he
    exact Subtype.ext (decode (mem_vectors.mp x.property) (mem_vectors.mp z.property)
      (hf x) (he'.symm ▸ hf z))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hinj

end Tree298
