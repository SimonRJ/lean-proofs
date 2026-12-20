import SignCharacter
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Fixed-point functions and virtual permutation characters
-/
noncomputable section
namespace OPAC038.Virtual
open Equiv
variable {n : ℕ}

/-- Fixed-point count for a finite action, with no choice of enumeration. -/
def fixedCount (A : Type) [MulAction (Perm (Fin n)) A] (g : Perm (Fin n)) : ℤ :=
  Nat.card {a : A // g • a = a}

/-- The class function of a finite permutation action. -/
def PermSum (F : Perm (Fin n) → ℤ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : MulAction (Perm (Fin n)) A),
    ∀ g : Perm (Fin n), F g = fixedCount A g

/-- A difference of the fixed-point functions of two finite actions. -/
def Signed (F : Perm (Fin n) → ℤ) : Prop :=
  ∃ F₁ F₂ : Perm (Fin n) → ℤ, PermSum F₁ ∧ PermSum F₂ ∧ ∀ g, F g = F₁ g - F₂ g

end OPAC038.Virtual
