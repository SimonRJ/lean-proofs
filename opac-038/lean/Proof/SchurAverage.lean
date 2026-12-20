import CycleWeights
import CoupledClass
import Mathlib.Data.Fintype.Perm

/-!
# Evaluating the group norm from the cycle index
The reciprocal size of the centraliser is used only in the
group inner product. The sign-count problem itself uses one copy
of each conjugacy class.
-/
noncomputable section
namespace OPAC038.Fermion
open Equiv Finset SignCharacter CycleWeights

theorem sum_of_avg (n : ℕ) (F : (ℕ → ℕ) → ℚ) :
    (∑ g : Perm (Fin n), F (profile g)) =
      (Fintype.card (Perm (Fin n)) : ℚ) * avg n F := by
  classical
  have maps : ∀ g ∈ (univ : Finset (Perm (Fin n))), profile g ∈ rows n :=
    fun g _ => mem.mpr (valid g)
  rw [← sum_fiberwise_of_maps_to' maps F,avg,mul_sum,Fintype.card_perm,Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro f hf
  rw [sum_const,nsmul_eq_mul]
  have h : (univ.filter (fun g : Perm (Fin n) => profile g = f)).card * cost n f = n.factorial := by
    have t := CoupledClass.profile_size_mul_weight f (mem.mp hf)
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at t
    exact t
  have nz : cost n f ≠ 0 := by
    intro a
    rw [a,mul_zero] at h
    exact (Nat.factorial_ne_zero n) h.symm
  rw [← h,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast nz : (cost n f : ℚ) ≠ 0)]

theorem norm_of_avg (n : ℕ) (F : (ℕ → ℕ) → ℤ)
    (h : avg n (fun f => (F f : ℚ) * (F f : ℚ)) = 1) :
    (∑ g : Perm (Fin n), F (profile g) ^ 2) = (Fintype.card (Perm (Fin n)) : ℤ) := by
  have t := sum_of_avg n (fun f => (F f : ℚ) * (F f : ℚ))
  rw [h,mul_one] at t
  simp_rw [sq]
  exact_mod_cast t

#print axioms sum_of_avg
#print axioms norm_of_avg
end OPAC038.Fermion
