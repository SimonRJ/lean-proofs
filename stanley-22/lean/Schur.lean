import Std

/-!
The four-variable bialternant test for Stanley problem 22.

An exponent vector indexes a monomial. The chromatic polynomial in four
colour variables is multiplied by the Vandermonde determinant before
testing its coefficients. This file works with the resulting coefficient
function, so it needs no division or polynomial library.
-/

namespace Stanley22

abbrev Exp4 := Nat × Nat × Nat × Nat

def goal : Exp4 := (6, 5, 4, 3)

/-- Coefficient at `target` in det(xᵢ^(shapeⱼ + 4 − j)).
The 24 terms are in lexicographic permutation order. -/
def detCoeff (shape target : Exp4) : Int :=
  let (a, b, c, d) := shape
  (if target = (a + 3, b + 2, c + 1, d) then 1 else 0)
  - (if target = (a + 3, b + 2, d, c + 1) then 1 else 0)
  - (if target = (a + 3, c + 1, b + 2, d) then 1 else 0)
  + (if target = (a + 3, c + 1, d, b + 2) then 1 else 0)
  + (if target = (a + 3, d, b + 2, c + 1) then 1 else 0)
  - (if target = (a + 3, d, c + 1, b + 2) then 1 else 0)
  - (if target = (b + 2, a + 3, c + 1, d) then 1 else 0)
  + (if target = (b + 2, a + 3, d, c + 1) then 1 else 0)
  + (if target = (b + 2, c + 1, a + 3, d) then 1 else 0)
  - (if target = (b + 2, c + 1, d, a + 3) then 1 else 0)
  - (if target = (b + 2, d, a + 3, c + 1) then 1 else 0)
  + (if target = (b + 2, d, c + 1, a + 3) then 1 else 0)
  + (if target = (c + 1, a + 3, b + 2, d) then 1 else 0)
  - (if target = (c + 1, a + 3, d, b + 2) then 1 else 0)
  - (if target = (c + 1, b + 2, a + 3, d) then 1 else 0)
  + (if target = (c + 1, b + 2, d, a + 3) then 1 else 0)
  + (if target = (c + 1, d, a + 3, b + 2) then 1 else 0)
  - (if target = (c + 1, d, b + 2, a + 3) then 1 else 0)
  - (if target = (d, a + 3, b + 2, c + 1) then 1 else 0)
  + (if target = (d, a + 3, c + 1, b + 2) then 1 else 0)
  + (if target = (d, b + 2, a + 3, c + 1) then 1 else 0)
  - (if target = (d, b + 2, c + 1, a + 3) then 1 else 0)
  - (if target = (d, c + 1, a + 3, b + 2) then 1 else 0)
  + (if target = (d, c + 1, b + 2, a + 3) then 1 else 0)

/-- Coefficient at `target` in x^m times det(xᵢ^(4 − j)). Check all
four coordinates before performing truncated natural subtraction. -/
def shifted (m target : Exp4) : Int :=
  let (a, b, c, d) := m
  let (x, y, z, w) := target
  if a ≤ x ∧ b ≤ y ∧ c ≤ z ∧ d ≤ w then
    detCoeff (0, 0, 0, 0) (x - a, y - b, z - c, w - d)
  else 0

def weight (m : Exp4) : Int := shifted m goal

theorem weight_eq (m : Exp4) : weight m = shifted m goal := rfl

/-- A partition of arbitrary size, padded with zeroes to length four. -/
def Shape (s : Exp4) : Prop :=
  s.1 ≥ s.2.1 ∧ s.2.1 ≥ s.2.2.1 ∧ s.2.2.1 ≥ s.2.2.2

/-- A nonnegative integral combination of Schur polynomials, written
after multiplication by the Vandermonde. A list entry gives a shape
and its natural multiplicity. The same list must work at every target. -/
def Positive (alt : Exp4 → Int) : Prop :=
  ∃ terms : List (Exp4 × Nat), (∀ p ∈ terms, Shape p.1) ∧
    ∀ t, alt t = (terms.map fun p => (p.2 : Int) * detCoeff p.1 t).sum

/-- For every partition, only the identity permutation can give the
strictly descending target. Its contribution is 1 exactly for (3,3,3,3). -/
theorem extract (s : Exp4) (hs : Shape s) :
    detCoeff s goal = if s = (3, 3, 3, 3) then 1 else 0 := by
  obtain ⟨a, b, c, d⟩ := s
  obtain ⟨hab, hbc, hcd⟩ : a ≥ b ∧ b ≥ c ∧ c ≥ d := hs
  simp (disch := omega) only [detCoeff, goal, Prod.mk.injEq, if_neg,
    Int.add_zero, Int.sub_zero]
  split <;> split <;> omega

/-- Nonnegative Schur coefficients force a nonnegative coefficient
at (6,5,4,3) after multiplication by the Vandermonde. -/
theorem obstruction (alt : Exp4 → Int) (h : Positive alt) : 0 ≤ alt goal := by
  obtain ⟨terms, valid, eq⟩ := h
  rw [eq goal]
  clear eq
  induction terms with
  | nil => exact Int.le_refl 0
  | cons p ps ih =>
    rw [List.map_cons, List.sum_cons]
    apply Int.add_nonneg
    · apply Int.mul_nonneg (Int.ofNat_nonneg _)
      rw [extract _ (valid p (List.mem_cons_self))]
      split <;> decide
    · exact ih (fun q hq => valid q (List.mem_cons_of_mem p hq))

end Stanley22
