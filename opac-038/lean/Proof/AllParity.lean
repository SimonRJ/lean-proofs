import AllParityDimension
import AllParityBalance

/-! A strict parity imbalance in arbitrarily large degrees for simple
representations of dimension greater than one. The numerical inequality
is multiplied by 500 throughout to avoid truncated subtraction. -/
noncomputable section
namespace OPAC038
open Equiv SignCharacter Parity

theorem unbounded_parity : ∀ b : ℕ, ∃ n ≥ b,
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
      (ρ : Representation ℂ (Perm (Fin n)) V),
    IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
    (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
    1 < Module.finrank ℂ V ∧
    let χ := fun C : Classes n => (LinearMap.trace ℂ V (ρ (representative C))).re
    oddPos χ + oddZero χ < evenNeg χ ∧
    500 * (oddPos χ + oddZero χ) + 17 * Nat.card (Classes n) + 250 * q n ≤
      500 * evenNeg χ := by
  intro b
  obtain ⟨n,hn,V,add,mod,fd,ρ,ir,real,margin⟩ := unbounded_margin b
  let χ := fun C : Classes n => (LinearMap.trace ℂ V (ρ (representative C))).re
  have w := Parity.quantitative χ margin
  have hp : 0 < evenNeg χ := Nat.zero_lt_of_lt w.1
  obtain ⟨C,he,ht⟩ := (Nat.card_pos_iff.mp hp).1.some
  exact ⟨n,hn,V,add,mod,fd,ρ,ir,real,Parity.nonlinear ρ (g:=representative C) he ht,w⟩

/-- The entire statement with the three counts and the distinct-odd
correction written out using only Lean and Mathlib types. -/
theorem unbounded_parity_standard : ∀ b : ℕ, ∃ n ≥ b,
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
      (ρ : Representation ℂ (Perm (Fin n)) V),
    IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
    (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
    1 < Module.finrank ℂ V ∧
    let r := fun C : ConjClasses (Perm (Fin n)) =>
      Classical.choose (ConjClasses.mk_surjective C)
    let χ := fun C => (LinearMap.trace ℂ V (ρ (r C))).re
    let Eminus := Nat.card {C // 0 < (Perm.sign (r C) : ℤ) ∧ χ C < 0}
    let Oplus := Nat.card {C // (Perm.sign (r C) : ℤ) < 0 ∧ 0 < χ C}
    let Ozero := Nat.card {C // (Perm.sign (r C) : ℤ) < 0 ∧ χ C = 0}
    let Q := Nat.card {C // ∀ i : ℕ, 0 < i →
      (r C).partition.parts.count i ≤ 1 ∧ (r C).partition.parts.count (2*i) = 0}
    Oplus + Ozero < Eminus ∧
      500 * (Oplus + Ozero) + 17 * Nat.card (ConjClasses (Perm (Fin n))) + 250 * Q ≤
        500 * Eminus :=
  unbounded_parity

#check @unbounded_parity_standard
#print axioms unbounded_parity
#print axioms unbounded_parity_standard
end OPAC038
