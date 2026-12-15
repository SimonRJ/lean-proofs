import Std

/-!
# Conjugacy classes as multiplicity profiles

A cycle type of size n has f i parts of size i. The conditions below
choose the unique extension by zero outside the range 1 through n.
-/

namespace OPAC038

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f (n+1)

def weight (n : Nat) (f : Nat → Nat) : Nat :=
  total n (fun i => i * f i)

def parts (n : Nat) (f : Nat → Nat) : Nat :=
  total n f

def Profile (n : Nat) (f : Nat → Nat) : Prop :=
  f 0 = 0 ∧ (∀ i, n < i → f i = 0) ∧ weight n f = n

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total, ih]
    omega

theorem total_ge (n : Nat) (f : Nat → Nat) (i : Nat) (hi : 0 < i) (hn : i ≤ n) :
    f i ≤ total n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases h : i = n + 1
    · rw [h]
      omega
    · have := ih (by omega)
      omega

end OPAC038
