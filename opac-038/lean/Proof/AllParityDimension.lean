import QuantRateCount

/-! A one-dimensional representation of a symmetric group is trivial
on every even permutation. A negative trace in an even class therefore
forces dimension at least two. -/
noncomputable section
namespace OPAC038.Parity
open Equiv
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
variable (ρ : Representation ℂ (Perm (Fin n)) V)

theorem commutes (d : Module.finrank ℂ V ≤ 1) (f g : Perm (Fin n)) :
    ρ f * ρ g = ρ g * ρ f := by
  apply LinearMap.ext
  intro x
  by_cases z : x = 0
  · simp [z]
  haveI : Nontrivial V := ⟨x,0,z⟩
  have dp : 0 < Module.finrank ℂ V := Module.finrank_pos
  have d1 : Module.finrank ℂ V = 1 := by omega
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one d1 z (ρ f x)
  obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one d1 z (ρ g x)
  rw [Module.End.mul_apply,Module.End.mul_apply,← ha,← hb,map_smul,map_smul,← ha,← hb,
    smul_comm]

theorem swaps (d : Module.finrank ℂ V ≤ 1) {x y z w : Fin n}
    (h : x ≠ y) (k : z ≠ w) : ρ (swap x y) = ρ (swap z w) := by
  obtain ⟨τ,he⟩ := _root_.isConj_iff.mp (Perm.isConj_swap h k)
  rw [← he,map_mul,map_mul,commutes ρ d τ,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem parity_action (d : Module.finrank ℂ V ≤ 1) (g : Perm (Fin n)) :
    (Perm.sign g = 1 ∧ ρ g = 1) ∨
    (Perm.sign g = -1 ∧ ∀ x y : Fin n, x ≠ y → ρ g = ρ (swap x y)) := by
  induction g using Perm.swap_induction_on with
  | one => exact .inl ⟨map_one _,map_one _⟩
  | swap_mul g x y h ih =>
    rcases ih with ⟨s,e⟩ | ⟨s,e⟩
    · refine .inr ⟨by rw [map_mul,Perm.sign_swap h,s,mul_one],?_⟩
      intro z w k
      rw [map_mul,e,mul_one]
      exact swaps ρ d h k
    · refine .inl ⟨by rw [map_mul,Perm.sign_swap h,s,neg_mul_neg,one_mul],?_⟩
      rw [map_mul,e x y h,← map_mul,swap_mul_self,map_one]

theorem nonlinear {g : Perm (Fin n)} (even : 0 < (Perm.sign g : ℤ))
    (negative : (LinearMap.trace ℂ V (ρ g)).re < 0) : 1 < Module.finrank ℂ V := by
  by_contra! d
  rcases parity_action ρ d g with ⟨_,h⟩ | ⟨h,_⟩
  · rw [h,LinearMap.trace_one,Complex.natCast_re] at negative
    exact not_lt.mpr (Nat.cast_nonneg _) negative
  · rw [h] at even
    norm_num at even

#print axioms parity_action
#print axioms nonlinear
end OPAC038.Parity
