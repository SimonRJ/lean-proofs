import SchurCount
import VirtualDegree
import VirtualAction
import FermionGram
/-!
# Actual irreducible characters from the Frobenius coefficients

No asymptotic estimate or analytic comparison is used in the realisation.
The strict comparison for unbounded degrees still requires Preparation.
-/

noncomputable section
open Equiv
namespace OPAC038
open SignCharacter Fermion

theorem unit_character (n : ℕ) (hn : 0 < n) (row : List ℕ) (hv : Reduction.Valid n row) :
    (∑ g : Perm (Fin n), Character.value n row (profile g) ^ 2) =
      (Fintype.card (Perm (Fin n)) : ℤ) :=
  group_norm n hn row (exponent_sum n hn row hv) (staircase_strict row hv).injective

theorem frobenius_irreducible (n : ℕ) (hn : 0 < n) (row : List ℕ)
    (hv : Reduction.Valid n row) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
        (ρ : Representation ℂ (Perm (Fin n)) V),
      Nontrivial V ∧
      (∀ U : Submodule ℂ V, (∀ g x, x ∈ U → ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) ∧
      ∀ g, LinearMap.trace ℂ V (ρ g) =
        (Character.value n row (profile g) : ℂ) :=
  Schur.irreducible _ (Virtual.value_signed n hn row)
    (unit_character n hn row hv) (identity_nonneg n hn row hv)

theorem row_realisation : Schur.Realisation := frobenius_irreducible

theorem conditional_wins (h : Torus.Iterated.Fitted.Preparation) (b : ℕ) :
    ∃ n ≥ b, Schur.Winning n := Schur.wins row_realisation h b

#print axioms unit_character
#print axioms frobenius_irreducible
#print axioms row_realisation
#print axioms conditional_wins
#check frobenius_irreducible
#check conditional_wins
end OPAC038
