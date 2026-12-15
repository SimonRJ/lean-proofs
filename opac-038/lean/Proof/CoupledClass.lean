import SignCharacter
import Mathlib.GroupTheory.Perm.Centralizer

/-! Centralizer factors with fixed points counted at index one. -/
noncomputable section
open Equiv Equiv.Perm OPAC038.SignCharacter
namespace OPAC038.CoupledClass

variable {n : ℕ} (g : Perm (Fin n))

theorem cycle_subset : g.cycleType.toFinset ⊆ Finset.Icc 1 n := by
  intro i hi
  have h := Multiset.mem_toFinset.mp hi
  have b := Multiset.le_sum_of_mem h
  rw [sum_cycleType] at b
  have a := g.support.card_le_univ
  rw [Fintype.card_fin] at a
  exact Finset.mem_Icc.mpr ⟨(one_lt_of_mem_cycleType h).le, b.trans a⟩

theorem cycle_other {i : ℕ} (hi : i ≠ 1) :
    profile g i = g.cycleType.count i := by
  rw [profile,parts_partition,Multiset.count_add,Multiset.count_replicate,
    if_neg (Ne.symm hi), add_zero]

theorem power_product :
    (∏ i ∈ Finset.Icc 1 n, i ^ profile g i) = g.cycleType.prod := by
  rw [Finset.prod_multiset_count_of_subset g.cycleType _ (cycle_subset g)]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i = 1
  · simp [h]
  · rw [cycle_other g h]

theorem factorial_product :
    (∏ i ∈ Finset.Icc 1 n, (profile g i).factorial) =
      (n-g.cycleType.sum).factorial *
        ∏ i ∈ g.cycleType.toFinset, (g.cycleType.count i).factorial := by
  have f : profile g 1 = n - g.cycleType.sum := by
    rw [singleton,card_fixedPoints,Fintype.card_fin]
  have a : (∏ i ∈ Finset.Icc 1 n, if i=1 then (profile g 1).factorial else 1) =
      (profile g 1).factorial := by
    rw [Finset.prod_eq_single 1]
    · simp
    · intro i _ h; simp [h]
    · intro h
      have z : n < 1 := by simpa using h
      rw [(valid g).2.1 _ z]
      simp
  have b : (∏ i ∈ g.cycleType.toFinset, (g.cycleType.count i).factorial) =
      ∏ i ∈ Finset.Icc 1 n, (g.cycleType.count i).factorial := by
    apply Finset.prod_subset (cycle_subset g)
    intro i _ hi
    rw [Multiset.count_eq_zero.mpr (fun h => hi (Multiset.mem_toFinset.mpr h))]
    rfl
  rw [← f,← a,b,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i=1
  · have z : g.cycleType.count 1 = 0 :=
      Multiset.count_eq_zero.mpr (fun t => by have := two_le_of_mem_cycleType t; omega)
    simp [h,z]
  · simp [h,cycle_other g h]

theorem size_mul_weight :
    Nat.card {h : Perm (Fin n) // profile h = profile g} *
      (∏ i ∈ Finset.Icc 1 n, i ^ profile g i * (profile g i).factorial) = n.factorial := by
  have h := Equiv.Perm.card_isConj_mul_eq g
  have eq : (fun t : Perm (Fin n) => profile t = profile g) =
      fun t => IsConj g t := by
    funext t
    exact propext (eq_comm.trans (isConj_iff g t).symm)
  rw [Fintype.card_fin] at h
  rw [eq,Finset.prod_mul_distrib,power_product,factorial_product,
    ← mul_assoc g.cycleType.prod, mul_comm g.cycleType.prod]
  exact h

theorem profile_size_mul_weight (f : ℕ → ℕ) (hf : Profile n f) :
    Nat.card {h : Perm (Fin n) // profile h = f} *
      (∏ i ∈ Finset.Icc 1 n, i ^ f i * (f i).factorial) = n.factorial := by
  obtain ⟨σ,rfl⟩ := realised hf
  exact size_mul_weight σ

#print axioms power_product
#print axioms factorial_product
#print axioms size_mul_weight
#print axioms profile_size_mul_weight
end OPAC038.CoupledClass
