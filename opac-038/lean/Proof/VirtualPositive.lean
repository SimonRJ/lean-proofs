import VirtualDegree
import FermionBoundary

/-!
# Strict positivity at the identity

Choose the last index where the exponent lies above the descending
staircase. Decreasing that entry keeps the exponents strictly ordered.
It gives one strictly positive term of the nonnegative first-power sum.
-/

noncomputable section
open Finset Equiv
namespace OPAC038.Fermion
open FrobeniusPoly
variable {r : ℕ}

def basePoint (r : ℕ) : Vec (r+1) := fun i => ((r-i.val : ℕ):ℤ)

theorem basePoint_strict (r : ℕ) : StrictAnti (basePoint r) := by
  intro i j hij
  have h : i.val < j.val := hij
  unfold basePoint
  omega

theorem one_lower_step (x : Vec (r+1)) (ha : StrictAnti x)
    (hb : ∀ i, basePoint r i ≤ x i)
    (hs : (∑ i, basePoint r i) < ∑ i, x i) :
    ∃ k, StrictAnti (lower x k 1) ∧ ∀ i, basePoint r i ≤ lower x k 1 i := by
  let d := univ.filter fun i => basePoint r i < x i
  have hd : d.Nonempty := by
    by_contra! h
    have e (i) : x i ≤ basePoint r i := by
      by_contra! h'
      have z : i ∈ d := mem_filter.mpr ⟨mem_univ _, h'⟩
      exact h ⟨i,z⟩
    exact (not_le_of_gt hs) (sum_le_sum (fun i _ => e i))
  let k := d.max' hd
  have hk : basePoint r k < x k := (mem_filter.mp (d.max'_mem hd)).2
  refine ⟨k,?_,?_⟩
  · intro i j hij
    have c := ha hij
    by_cases he : i = k
    · subst i
      have hj : x j ≤ basePoint r j := by
        apply le_of_not_gt
        intro h
        exact (not_le_of_gt hij) (d.le_max' j (mem_filter.mpr ⟨mem_univ _,h⟩))
      have z := basePoint_strict r hij
      simp only [lower, if_neg hij.ne', if_pos rfl, Nat.cast_one]
      omega
    · simp only [lower, if_neg he, Nat.cast_one]
      split <;> omega
  · intro i
    by_cases he : i = k
    · subst i
      simp only [lower, if_pos rfl, Nat.cast_one]
      omega
    · simpa [lower,he] using hb i

theorem paths_positive (n : ℕ) (x : Vec (r+1)) (ha : StrictAnti x)
    (hb : ∀ i, basePoint r i ≤ x i)
    (hs : (∑ i, x i) = (∑ i, basePoint r i) + n) :
    0 < paths r n x := by
  induction n generalizing x with
  | zero =>
    have eq : x = basePoint r := by
      funext i
      by_contra h
      have b := sum_lt_sum (s:=univ) (f:=basePoint r) (g:=x)
        (fun j _ => hb j) ⟨i,mem_univ _,lt_of_le_of_ne (hb i) (Ne.symm h)⟩
      omega
    rw [eq,paths_zero]
    change 0 < K (basePoint r) (basePoint r)
    rw [K_self (basePoint r) (fun i => Nat.cast_nonneg _) (basePoint_strict r).injective]
    decide
  | succ n ih =>
    obtain ⟨k,hk,b⟩ := one_lower_step x ha hb (by omega)
    rw [paths_step]
    apply sum_pos'
    · exact fun i _ => paths_nonneg _ _ (lower_weak x ha i)
    · refine ⟨k,mem_univ _,ih _ hk b ?_⟩
      rw [lower_sum]
      omega

theorem identity_positive (n : ℕ) (hn : 0 < n) (row : List ℕ) (hrow : Reduction.Valid n row) :
    0 < Character.value n row (SignCharacter.profile (1 : Perm (Fin n))) := by
  rw [value_frobenius, Virtual.identity_cycleProduct _ n hn]
  refine paths_positive n _ (staircase_strict row hrow) ?_ ?_
  · intro i
    exact le_add_of_nonneg_left (Int.ofNat_nonneg _)
  · unfold exponent basePoint
    rw [sum_add_distrib,row_weight n hn row hrow,add_comm]

#print axioms one_lower_step
#print axioms paths_positive
#print axioms identity_positive
end OPAC038.Fermion
