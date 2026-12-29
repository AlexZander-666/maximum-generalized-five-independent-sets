import Target

/-! Explicit residue formulas and all boundary cases of the function in Target. -/

namespace Tree298

/-- Every quotient is exact. The formulas hold from the first positive quotient,
including p < q. The cases p = 0 and p = 1 are given separately as checks. -/
theorem residues :
    (∀ q : ℕ, q ≤ 4 → value 0 q = 1) ∧
    (∀ q : ℕ, q ≤ 4 → value 1 q = 5 - q) ∧
    (∀ p : ℕ, 1 ≤ p →
      6 ∣ (p + 1) * (p + 2) * (p + 3) ∧
      2 ∣ (p + 1) * (p + 2) ∧
      value p 0 = 5 ^ (p - 1) + (p + 1) * (p + 2) * (p + 3) / 6 ∧
      value p 1 = 5 ^ (p - 1) + (p + 1) * (p + 2) / 2 ∧
      value p 2 = 5 ^ (p - 1) + (p + 1) ∧
      value p 3 = 5 ^ (p - 1) + 1 ∧
      value p 4 = 5 ^ (p - 1)) := by
  refine ⟨fun _ _ ↦ rfl, ?_, ?_⟩
  · intro q hq
    simp only [value, Nat.one_ne_zero, if_false, Nat.sub_self, pow_zero, Nat.choose_one_right]
    omega
  intro p hp
  have h₃ : (p + 1).ascFactorial 3 = (p + 1) * (p + 2) * (p + 3) := by
    change (p + 3) * ((p + 2) * ((p + 1) * 1)) = _
    rw [Nat.mul_one, Nat.mul_comm (p + 2), Nat.mul_comm (p + 3)]
  have h₂ : (p + 1).ascFactorial 2 = (p + 1) * (p + 2) := by
    change (p + 2) * ((p + 1) * 1) = _
    rw [Nat.mul_one, Nat.mul_comm]
  have hne : p ≠ 0 := by omega
  simp only [value, hne, if_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h₃]
    exact Nat.factorial_dvd_ascFactorial (p + 1) 3
  · rw [← h₂]
    exact Nat.factorial_dvd_ascFactorial (p + 1) 2
  · rw [Nat.sub_zero, Nat.choose_symm_add, Nat.choose_eq_asc_factorial_div_factorial, h₃]
    rfl
  · rw [show p + 3 - 1 = p + 2 by omega, Nat.choose_symm_add,
      Nat.choose_eq_asc_factorial_div_factorial, h₂]
    rfl
  · rw [show p + 3 - 2 = p + 1 by omega, Nat.choose_symm_add, Nat.choose_one_right]
  · rw [show p + 3 - 3 = p by omega, Nat.choose_self]
  · rw [Nat.choose_eq_zero_of_lt (show p + 3 - 4 < p by omega), Nat.add_zero]

end Tree298
