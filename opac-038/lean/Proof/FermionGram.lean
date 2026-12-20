import FermionBoundary
import FermionMean
import SchurAverage
/-!
# The Frobenius coefficient Gram matrix
A simultaneous induction on degree over all pairs of exponents uses
the class-size factors from the actual symmetric group.
-/
noncomputable section
namespace OPAC038.Fermion
open FrobeniusPoly Equiv SignCharacter Finset
variable {r : ℕ}

theorem gram_exact (n : ℕ) (x y : E r) (hx : level n x) (hy : level n y) :
    gram n x y = (K x y : ℚ) := by
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [gram_zero,← vacuum_pair x y (by unfold level at hy; simpa using hy.symm),
        Int.cast_mul]
    apply mul_left_cancel₀ (show (n:ℚ) ≠ 0 by exact_mod_cast hn)
    rw [gram_rec]
    have e := congrArg (fun z : ℤ => (z:ℚ)) (level_eigen x y hx)
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast] at e
    rw [← e]
    apply sum_congr rfl
    intro k hk
    obtain ⟨a,b⟩ := mem_Icc.mp hk
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    exact ih (n-k) (by omega) _ _ (hx.lower i b) (hy.lower j b)

/-- The unnormalised norm is the size of the actual group. -/
theorem group_norm (n : ℕ) (hn : 0 < n) (row : List ℕ)
    (lev : level n (exponent row)) (inj : Function.Injective (exponent row)) :
    (∑ g : Perm (Fin n), Character.value n row (profile g) ^ 2) =
      (Fintype.card (Perm (Fin n)) : ℤ) := by
  apply norm_of_avg n (fun f => Character.value n row f)
  have nn : NN (exponent row) := by
    intro i
    unfold exponent Character.target
    exact add_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
  have e := gram_exact n _ _ lev lev
  rw [K_self _ nn inj, Int.cast_one] at e
  have eq (f : CycleWeights.ProfileFn) :
      (Character.value n row f : ℚ) = coeff n (exponent row) f := by
    rw [value_frobenius,coeff]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [cycles_eq]
  simp_rw [eq]
  exact e

#print axioms gram_exact
#print axioms group_norm
end OPAC038.Fermion
