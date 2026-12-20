import SchurCriterion
import Assembly

/-!
# The comparison on actual complex irreducible representations

Both counts use conjugacy classes, each with weight one. The real part
is taken only for a character whose imaginary part vanishes identically.
-/
noncomputable section
open Equiv
namespace OPAC038.Schur
open SignCharacter Torus.Iterated.Fitted

/-- Every valid nonempty row gives the trace of a complex representation
    with no nontrivial proper invariant subspace. -/
def Realisation : Prop :=
  ∀ n : ℕ, 0 < n → ∀ row : List ℕ, Reduction.Valid n row →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
        (ρ : Representation ℂ (Perm (Fin n)) V),
      Nontrivial V ∧
      (∀ U : Submodule ℂ V, (∀ g x, x ∈ U → ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) ∧
      ∀ g, LinearMap.trace ℂ V (ρ g) =
        (Character.value n row (profile g) : ℂ)

/-- An irreducible character of the symmetric group with strictly more
    negative classes than the sign character. No row coefficients occur. -/
def Winning (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
      (ρ : Representation ℂ (Perm (Fin n)) V),
    Nontrivial V ∧
    (∀ U : Submodule ℂ V, (∀ g x, x ∈ U → ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) ∧
    (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
    Nat.card {C : Classes n // (Perm.sign (representative C) : ℤ) < 0} <
      Nat.card {C : Classes n // (LinearMap.trace ℂ V (ρ (representative C))).re < 0}

theorem trace_negative_iff {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (row : List ℕ) (ρ : Representation ℂ (Perm (Fin n)) V)
    (hρ : ∀ g, LinearMap.trace ℂ V (ρ g) = (Character.value n row (profile g) : ℂ))
    (C : Classes n) :
    (LinearMap.trace ℂ V (ρ (representative C))).re < 0 ↔ rowValue row C < 0 := by
  rw [hρ,Complex.intCast_re,rowValue]
  exact_mod_cast Iff.rfl

theorem count_iff {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (row : List ℕ) (ρ : Representation ℂ (Perm (Fin n)) V)
    (hρ : ∀ g, LinearMap.trace ℂ V (ρ g) = (Character.value n row (profile g) : ℂ)) :
    Nat.card {C : Classes n // (LinearMap.trace ℂ V (ρ (representative C))).re < 0} =
      Reduction.negCount n row := by
  have e := funext fun C => propext (trace_negative_iff row ρ hρ C)
  rw [e,class_count]

theorem wins (realise : Realisation) (h : Preparation) (b : ℕ) :
    ∃ n ≥ b, Winning n := by
  obtain ⟨n,hn,row,v,lt⟩ := wins_on_classes h (b+1)
  obtain ⟨V,add,mod,fd,ρ,nt,si,tr⟩ := realise n (by omega) row v
  refine ⟨n,by omega,V,add,mod,fd,ρ,nt,si,?_,?_⟩
  · intro g
    rw [tr,Complex.intCast_im]
  · rw [count_iff row ρ tr,← class_count]
    exact lt

#print axioms trace_negative_iff
#print axioms count_iff
#print axioms wins
end OPAC038.Schur
