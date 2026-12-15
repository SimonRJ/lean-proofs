import AllDegrees
import AllMillerEventual
import AllParityEventual

/-! Comparisons over actual conjugacy classes, with no project-defined
symbols in the two final types. -/
noncomputable section
open Filter Equiv
namespace OPAC038

theorem eventual_raw_and_miller :
    ∀ᶠ n : ℕ in atTop,
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
      (ρ : Representation ℂ (Perm (Fin n)) V),
    IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
    (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
    let N := Nat.card {C : ConjClasses (Perm (Fin n)) //
      (LinearMap.trace ℂ V (ρ (Classical.choose (ConjClasses.mk_surjective C)))).re < 0}
    let D := Nat.card {C : ConjClasses (Perm (Fin n)) //
      LinearMap.trace ℂ V (ρ (Classical.choose (ConjClasses.mk_surjective C))) ≠ 0}
    let S := Nat.card {C : ConjClasses (Perm (Fin n)) //
      (Perm.sign (Classical.choose (ConjClasses.mk_surjective C)) : ℤ) < 0}
    let P := Nat.card (ConjClasses (Perm (Fin n)))
    0 < D ∧ S < N ∧ (559 : ℝ)/1000 ≤ (N : ℝ)/P ∧ (559 : ℝ)/1000 ≤ (N : ℝ)/D ∧
      (S : ℝ)/P + 59/1000 < (N : ℝ)/P ∧ (S : ℝ)/P + 59/1000 < (N : ℝ)/D :=
  Limit.eventual_miller Limit.every_degree_comparison

theorem eventual_nonlinear_parity :
    ∀ᶠ n : ℕ in atTop,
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
    let P := Nat.card (ConjClasses (Perm (Fin n)))
    Oplus + Ozero < Eminus ∧
      1000 * (Oplus + Ozero) + 59 * P < 1000 * Eminus ∧
      1000 * (Oplus + Ozero) + 59 * P + 500 * Q ≤ 1000 * Eminus :=
  Limit.eventual_parity eventual_raw_and_miller

#check @eventual_raw_and_miller
#print axioms eventual_raw_and_miller
#check @eventual_nonlinear_parity
#print axioms eventual_nonlinear_parity
end OPAC038
