import Std

/-!
Arithmetic and local coding for problem 298. No graph-level conclusion is
assumed to follow without the tree arguments in the accompanying proof.
All subtractions on Nat are truncated at zero.
-/
namespace Tree298

/-- When the port is retained, the two outside loads only meet
    if both ends of the edge survive. Zero denotes the missing head. -/
def fits (a b x y : Nat) : Prop :=
  (x = 0 ∨ x + a ≤ 4) ∧ (y = 0 ∨ y + b ≤ 4) ∧
    (x = 0 ∨ y = 0 ∨ x + y + a + b ≤ 4)

/-- A rejected single-positive choice moves to an unused position
    at the opposite endpoint when all branches move to the first endpoint. -/
def send (a b x y : Nat) : Nat × Nat :=
  if 0 < x ∧ y = 0 ∧ 4 < x + a + b then (0, x + a) else (x, y)

theorem send_injective (a b x y u v : Nat)
    (hy : y ≤ 4 - b) (hv : v ≤ 4 - b)
    (he : send a b x y = send a b u v) : x = u ∧ y = v := by
  grind [send]

theorem send_fits (a b x y : Nat) (h : fits a b x y) :
    fits (a+b) 0 (send a b x y).1 (send a b x y).2 := by
  grind [send, fits]

theorem second_bound (a b x y : Nat) (h : fits a b x y) : y ≤ 4 - b := by
  grind [fits]

def Choices (a b : Nat) := {p : Nat × Nat // fits a b p.1 p.2}

def embed (a b : Nat) (p : Choices a b) : Choices (a + b) 0 :=
  ⟨send a b p.val.1 p.val.2, send_fits _ _ _ _ p.property⟩

theorem edge_replacement (a b : Nat) (p q : Choices a b)
    (he : embed a b p = embed a b q) : p = q :=
  let h := send_injective a b p.val.1 p.val.2 q.val.1 q.val.2
    (second_bound _ _ _ _ p.property) (second_bound _ _ _ _ q.property)
    (congrArg (fun z : Choices (a+b) 0 => z.val) he)
  Subtype.ext (Prod.ext h.1 h.2)

/-- The two disjoint outer pieces have weights l and r. -/
theorem fringe_numeric (a n l r : Nat) (hn : 2 ≤ n)
    (h₁ : 5 + a ≤ l + 4) (h₂ : 5 + a ≤ r + 4)
    (h₃ : l + r + (n - 2) ≤ 5 + a) : n ≤ 1 + (4 - a) := by
  omega

/-- A hull with fewer than two legal holes requires no choice of leaves. -/
theorem two_fringes (a n : Nat)
    (h : 2 ≤ n → ∃ l r : Nat,
      5 + a ≤ l + 4 ∧ 5 + a ≤ r + 4 ∧ l + r + (n - 2) ≤ 5 + a) :
    n ≤ 1 + (4 - a) :=
  if hn : 2 ≤ n then
    (h hn).elim fun l h' => h'.elim fun r hr =>
      fringe_numeric a n l r hn hr.1 hr.2.1 hr.2.2
  else by omega

theorem path_positions (a t : Nat) :
    t < 1 + (4 - a) ↔ t = 0 ∨ t + a ≤ 4 := by
  omega

/-- For a fixed outside assignment, a zero-based rank of a valid old hole
    encodes a valid path prefix. Distinct ranks remain distinct. -/
theorem rank_position (a n : Nat)
    (h : 2 ≤ n → ∃ l r : Nat,
      5 + a ≤ l + 4 ∧ 5 + a ≤ r + 4 ∧ l + r + (n - 2) ≤ 5 + a)
    (i : Fin n) : i.val = 0 ∨ i.val + a ≤ 4 :=
  (path_positions a i.val).mp (Nat.lt_of_lt_of_le i.isLt (two_fringes a n h))

theorem single_positive_count (a b : Nat) :
    (4 - a) + (4 - b) ≤ (4 - (a + b)) + 4 := by
  omega

end Tree298
