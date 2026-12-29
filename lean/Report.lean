import Extremal

/-! Closed target types for independent replay of the construction and the formulas. -/
namespace Tree298
def WitnessClaim : Prop :=
  ∀ {p q : ℕ} (c : Fin p), q ≤ 4 →
    (starGraph (q := q) c).IsTree ∧ phi (starGraph (q := q) c) = value p q

def FormulaClaim : Prop :=
    (∀ q : ℕ, q ≤ 4 → value 0 q = 1) ∧
    (∀ q : ℕ, q ≤ 4 → value 1 q = 5 - q) ∧
    (∀ p : ℕ, 1 ≤ p →
      6 ∣ (p + 1) * (p + 2) * (p + 3) ∧
      2 ∣ (p + 1) * (p + 2) ∧
      value p 0 = 5 ^ (p - 1) + (p + 1) * (p + 2) * (p + 3) / 6 ∧
      value p 1 = 5 ^ (p - 1) + (p + 1) * (p + 2) / 2 ∧
      value p 2 = 5 ^ (p - 1) + (p + 1) ∧
      value p 3 = 5 ^ (p - 1) + 1 ∧
      value p 4 = 5 ^ (p - 1))

theorem witness : WitnessClaim := fun c hq ↦ realizes c hq
theorem formulas : FormulaClaim := residues
end Tree298
