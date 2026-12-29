import ShiftGraph
import LocalBounds

/-! Outside branches reachable from an endpoint when the other endpoint is absent. -/

namespace Tree298
open SimpleGraph
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {u v : V}

def Feasible (G : SimpleGraph V) (a : V → ℕ) (x : V → Fin 5) : Prop :=
  ∀ C : Finset V, (G.induce (C : Set V)).Connected → (∀ i ∈ C, 0 < (x i).val) →
    ∑ i ∈ C, ((x i).val + a i) ≤ 4

noncomputable def vectors [Fintype V] (G : SimpleGraph V) (a : V → ℕ) :
    Finset (V → Fin 5) := Finset.univ.filter (Feasible G a)

@[simp] theorem mem_vectors [Fintype V] {a : V → ℕ} {x : V → Fin 5} :
    x ∈ vectors G a ↔ Feasible G a x := by simp [vectors]

noncomputable def shiftLoad (a : V → ℕ) (u v : V) (i : V) :=
  if i = u then a u + a v else if i = v then 0 else a i

namespace Moving

/-- The reachable side is chosen by maximality. Only closure and connectedness
are used later, so two sides are allowed to overlap. -/
theorem side_exists (G : SimpleGraph V) (o : Finset V) (u : V) :
    ∃ S : Finset V, S ⊆ o ∧ (G.induce (↑(insert u S) : Set V)).Connected ∧
      ∀ i ∈ insert u S, ∀ j ∈ o, G.Adj i j → j ∈ S := by
  let F := o.powerset.filter (fun S : Finset V ↦ (G.induce (↑(insert u S) : Set V)).Connected)
  have hne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    change (G.induce (↑({u} : Finset V) : Set V)).Connected
    rw [Finset.coe_singleton]
    exact Connected.of_subsingleton
  obtain ⟨S, hS, hmax⟩ := F.exists_max_image Finset.card hne
  obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hS
  have hsub := Finset.mem_powerset.mp hs
  refine ⟨S, hsub, hc, ?_⟩
  intro i hi j hj e
  by_contra hn
  have ht : insert j S ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hj hsub), ?_⟩
    rw [Finset.insert_comm, Finset.coe_insert, ← Set.singleton_union]
    exact connected_induce_union (v := j) (w := i) Connected.of_subsingleton.preconnected
      hc.preconnected (Set.mem_singleton j) hi e.symm
  have hle := hmax _ ht
  rw [Finset.card_insert_of_notMem hn] at hle
  omega

noncomputable def side (G : SimpleGraph V) (o : Finset V) (u : V) : Finset V :=
  (side_exists G o u).choose

theorem side_spec (G : SimpleGraph V) (o : Finset V) (u : V) :
    side G o u ⊆ o ∧ (G.induce (↑(insert u (side G o u)) : Set V)).Connected ∧
      ∀ i ∈ insert u (side G o u), ∀ j ∈ o, G.Adj i j → j ∈ side G o u :=
  (side_exists G o u).choose_spec

variable [Fintype V]

noncomputable def outside (x : V → Fin 5) (u v : V) : Finset V :=
  Finset.univ.filter (fun i ↦ i ≠ u ∧ i ≠ v ∧ 0 < (x i).val)

@[simp] theorem mem_outside {x : V → Fin 5} {i : V} :
    i ∈ outside x u v ↔ i ≠ u ∧ i ≠ v ∧ 0 < (x i).val := by simp [outside]

theorem outside_swap (x : V → Fin 5) (u v : V) : outside x u v = outside x v u := by
  ext i
  simp only [mem_outside]
  tauto

noncomputable def load (G : SimpleGraph V) (a : V → ℕ) (x : V → Fin 5) (u v : V) : ℕ :=
  a u + ∑ i ∈ side G (outside x u v) u, ((x i).val + a i)

theorem side_bound {a : V → ℕ} {x : V → Fin 5} (hf : Feasible G a x) (u v : V)
    (hu : 0 < (x u).val) : (x u).val + load G a x u v ≤ 4 := by
  obtain ⟨hs, hc, _⟩ := side_spec G (outside x u v) u
  have hnu : u ∉ side G (outside x u v) u :=
    fun h ↦ (mem_outside.mp (hs h)).1 rfl
  have h := hf _ hc (by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hu
    · exact (mem_outside.mp (hs hi)).2.2)
  rw [Finset.sum_insert hnu, add_assoc] at h
  exact h

theorem load_congr {a : V → ℕ} {x y : V → Fin 5}
    (h : ∀ i, i ≠ u → i ≠ v → x i = y i) : load G a x u v = load G a y u v := by
  have he : outside x u v = outside y u v := by
    ext i
    simp only [mem_outside]
    by_cases hu : i = u
    · simp [hu]
    by_cases hv : i = v
    · simp [hv]
    rw [h i hu hv]
  unfold load
  rw [he]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i hi
  obtain ⟨hu, hv, _⟩ := mem_outside.mp ((side_spec G (outside y u v) u).1 hi)
  rw [h i hu hv]

end Moving
end Tree298
