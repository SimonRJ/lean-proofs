import AllParity

/-! A quantitative parity imbalance in every sufficiently large degree.
The first estimate is strict. The sharper estimate retains the distinct-odd
correction, including the factor one half, after clearing denominators. -/
noncomputable section
open Filter
namespace OPAC038
open Equiv SignCharacter Parity

theorem Parity.sharp {n : ℕ} (χ : Classes n → ℝ)
    (h : (559 : ℝ)/1000 ≤ (Nat.card {C // χ C < 0} : ℝ)/Nat.card (Classes n))
    (w : (Nat.card {C : Classes n // oddClass C} : ℝ)/Nat.card (Classes n) + 59/1000 <
      (Nat.card {C // χ C < 0} : ℝ)/Nat.card (Classes n)) :
    oddPos χ + oddZero χ < evenNeg χ ∧
    1000 * (oddPos χ + oddZero χ) + 59 * Nat.card (Classes n) < 1000 * evenNeg χ ∧
    1000 * (oddPos χ + oddZero χ) + 59 * Nat.card (Classes n) + 500 * q n ≤
      1000 * evenNeg χ := by
  haveI := classes_finite n
  haveI : Nonempty (Classes n) := ⟨ConjClasses.mk (1 : Perm (Fin n))⟩
  have p : (0:ℝ) < Nat.card (Classes n) := by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card (Classes n))
  rw [le_div_iff₀ p] at h
  rw [lt_div_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne'] at w
  have a : 559 * Nat.card (Classes n) ≤ 1000 * Nat.card {C // χ C < 0} := by
    exact_mod_cast (show 559 * (Nat.card (Classes n):ℝ) ≤
      1000 * (Nat.card {C // χ C < 0}:ℝ) by linarith only [h])
  have b : 1000 * Nat.card {C : Classes n // oddClass C} + 59 * Nat.card (Classes n) <
      1000 * Nat.card {C // χ C < 0} := by
    exact_mod_cast (show 1000 * (Nat.card {C : Classes n // oddClass C}:ℝ) +
      59 * (Nat.card (Classes n):ℝ) < 1000 * (Nat.card {C // χ C < 0}:ℝ)
      by linarith only [w])
  have e := count_odd n
  rw [negative_split] at a b
  rw [odd_split χ] at e b
  omega

namespace Limit

def EventualMiller : Prop :=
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
      (S : ℝ)/P + 59/1000 < (N : ℝ)/P ∧ (S : ℝ)/P + 59/1000 < (N : ℝ)/D

theorem eventual_parity (h : EventualMiller) :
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
      1000 * (Oplus + Ozero) + 59 * P + 500 * Q ≤ 1000 * Eminus := by
  unfold EventualMiller at h
  filter_upwards [h] with n hn
  obtain ⟨V,add,mod,fd,ρ,ir,real,_,_,margin,_,win,_⟩ := hn
  let χ := fun C : Classes n => (LinearMap.trace ℂ V (ρ (representative C))).re
  have w := Parity.sharp χ margin win
  have hp : 0 < evenNeg χ := Nat.zero_lt_of_lt w.1
  obtain ⟨C,he,ht⟩ := (Nat.card_pos_iff.mp hp).1.some
  exact ⟨V,add,mod,fd,ρ,ir,real,Parity.nonlinear ρ (g:=representative C) he ht,w⟩

#print axioms Parity.sharp
#print axioms eventual_parity
end Limit
end OPAC038
