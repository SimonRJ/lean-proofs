import AllMillerBase

/-! Unconditional exclusion of eventual sign maximality for Miller's
nonzero fraction. The maximizing representation itself need not be known. -/
noncomputable section
namespace OPAC038
open Equiv SignCharacter Schur

namespace Miller

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem quantitative (ρ : Representation ℂ (Perm (Fin n)) V) (hn : 3 ≤ n)
    (h : 534 * Nat.card (Classes n) ≤ 1000 * neg ρ) :
    0 < nonzero ρ ∧ (534 : ℝ)/1000 ≤ fraction ρ ∧
    fraction (signRep n) + (34 : ℝ)/1000 < fraction ρ := by
  letI := class_finite n
  have hp : 0 < Nat.card (Classes n) := Nat.card_pos
  have hu : 0 < neg ρ := by omega
  have ht : (534 : ℝ) * Nat.card (Classes n) ≤ 1000 * (neg ρ : ℝ) := by exact_mod_cast h
  have w : (534 : ℝ)/1000 ≤ (neg ρ : ℝ) / Nat.card (Classes n) := by
    rw [le_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < Nat.card (Classes n))]
    linarith only [ht]
  have b := w.trans (raw_le_fraction ρ)
  exact ⟨nonzero_pos ρ hu,b,by linarith only [sign_lt_half hn,b]⟩

theorem cofinal : ∀ b : ℕ, ∃ n ≥ b,
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
      (ρ : Representation ℂ (Perm (Fin n)) V),
    IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule ∧
    (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) ∧
    0 < nonzero ρ ∧ (534 : ℝ)/1000 ≤ fraction ρ ∧
    fraction (signRep n) + (34 : ℝ)/1000 < fraction ρ := by
  intro b
  obtain ⟨n,hn,V,add,mod,fd,ρ,ir,real,h⟩ := unbounded_margin (b+3)
  exact ⟨n,by omega,V,add,mod,fd,ρ,ir,real,quantitative ρ (by omega) h⟩

theorem not_eventual :
    ¬∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : Module.Finite ℂ V) (ρ : Representation ℂ (Perm (Fin n)) V),
      IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) ρ.asModule →
      (∀ g, (LinearMap.trace ℂ V (ρ g)).im = 0) →
      fraction ρ ≤ fraction (signRep n) := by
  rintro ⟨n₀,h⟩
  obtain ⟨n,hn,V,add,mod,fd,ρ,ir,real,_,_,win⟩ := cofinal n₀
  linarith only [win,h n hn V add mod fd ρ ir real]

end Miller

/-- Miller's nonzero-fraction comparison, using only standard symbols
in the statement. The sign character has no zero entries. -/
theorem unbounded_miller : ∀ b : ℕ, ∃ n ≥ b,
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
    0 < D ∧ (534 : ℝ)/1000 ≤ (N : ℝ)/D ∧
      (S : ℝ)/Nat.card (ConjClasses (Perm (Fin n))) + 34/1000 < (N : ℝ)/D := by
  intro b
  obtain ⟨n,hn,V,add,mod,fd,ρ,ir,real,pos,margin,win⟩ := Miller.cofinal b
  rw [Miller.sign_fraction] at win
  exact ⟨n,hn,V,add,mod,fd,ρ,ir,real,pos,margin,win⟩

#print axioms Miller.quantitative
#print axioms Miller.cofinal
#print axioms Miller.not_eventual
#check @unbounded_miller
#print axioms unbounded_miller
end OPAC038
