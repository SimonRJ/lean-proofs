import FermionPair
import VirtualWords
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The alternating kernel in degree zero

Reversing the rows and columns at once preserves the determinant. The
resulting determinant has exponents decreasing in each column, matching
the staircase in the coefficient formula. No sign convention is assumed.
-/
noncomputable section
open Equiv Finset
namespace OPAC038.Fermion
open FrobeniusPoly

def revBase (r : ℕ) (i : Fin (r+1)) := X r (Fin.rev i).val

def vacuumMatrix (r : ℕ) : Matrix (Fin (r+1)) (Fin (r+1)) (Poly r) :=
  ((Matrix.vandermonde (revBase r)).submatrix Fin.revPerm Fin.revPerm).transpose

theorem vacuumMatrix_apply (r : ℕ) (i j : Fin (r+1)) :
    vacuumMatrix r i j = X r j.val ^ (r-i.val) := by
  rw [vacuumMatrix,Matrix.transpose_apply,Matrix.submatrix_apply,Matrix.vandermonde_apply]
  change X r (Fin.rev (Fin.rev j)).val ^ (Fin.rev i).val = _
  rw [Fin.rev_rev]
  congr 1
  rw [Fin.val_rev]
  omega

theorem vacuum_det (r : ℕ) : (vacuumMatrix r).det = FrobeniusPoly.vandermonde r := by
  classical
  rw [vacuumMatrix, Matrix.det_transpose, Matrix.det_submatrix_equiv_self, Matrix.det_vandermonde,
    FrobeniusPoly.vandermonde, ← List.prod_toFinset _ (Reflection.roots_nd _), prod_sigma']
  apply prod_bij (fun p _ => ((Fin.rev p.2).val,(Fin.rev p.1).val))
  · intro p hp
    have a := mem_Ioi.mp (mem_sigma.mp hp).2
    rw [List.mem_toFinset,Reflection.roots_spec]
    rw [Fin.val_rev,Fin.val_rev]
    omega
  · intro p hp q hq he
    have a := congrArg Prod.fst he
    have b := congrArg Prod.snd he
    simp only [Fin.val_rev] at a b
    obtain ⟨i,j⟩ := p
    obtain ⟨k,l⟩ := q
    have y : i = k := Fin.ext (by dsimp only at b;omega)
    have z : j = l := Fin.ext (by dsimp only at a;omega)
    rw [y,z]
  · rintro ⟨i,j⟩ h
    have a := (Reflection.roots_spec _ _ _).mp (List.mem_toFinset.mp h)
    let b : Fin (r+1) := ⟨r-j,by omega⟩
    let c : Fin (r+1) := ⟨r-i,by omega⟩
    refine ⟨⟨b,c⟩,mem_sigma.mpr ⟨mem_univ _,mem_Ioi.mpr ?_⟩,?_⟩
    · change r-j < r-i
      omega
    · simp only [Fin.val_rev,b,c]
      exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  · intro p _
    rfl

theorem monomial_product (r : ℕ) (k : Fin (r+1) → ℕ) :
    (∏ i, X r i.val ^ k i) = mono (fun i => (k i : ℤ)) := by
  have h (i : Fin (r+1)) : X r i.val ^ k i = mono ((k i) • basis r i.val) := by
    rw [X,mono,AddMonoidAlgebra.single_pow,one_pow,mono]
  simp_rw [h]
  rw [Virtual.mono_sum]
  apply congrArg mono
  funext j
  rw [Finset.sum_apply,sum_eq_single_of_mem j (mem_univ j)]
  · simp [basis]
  · intro i _ hij
    simp [basis,show i.val ≠ j.val from fun he => hij (Fin.ext he)]

theorem signed_coeff (r : ℕ) (m : ℤˣ) (P : Poly r) (a : E r) :
    (m • P) a = (m:ℤ) * P a := by
  rw [Units.smul_def]
  rw [Finsupp.smul_apply,smul_eq_mul]

theorem mono_hit (r : ℕ) (k : Fin (r+1) → ℕ) (a : Vec (r+1)) :
    mono (fun i => (k i : ℤ)) a = hit a (fun i => (k i : ℤ)) := by
  classical
  rw [mono,AddMonoidAlgebra.single_apply,hit]
  by_cases e : a = fun i => (k i : ℤ)
  · subst a
    have nn : NN (fun i => (k i : ℤ)) := fun i => Nat.cast_nonneg _
    simp [nn]
  · simp [e,Ne.symm e]

/-- Coefficients of the alternating difference product are exactly the
    signed matching kernel against the descending staircase. -/
theorem vacuum (r : ℕ) (a : Vec (r+1)) :
    (FrobeniusPoly.vandermonde r) a = K a (fun i => ((r-i.val:ℕ):ℤ)) := by
  classical
  rw [← vacuum_det,Matrix.det_apply,Virtual.coeff_sum,K]
  apply Finset.sum_congr rfl
  intro σ _
  rw [signed_coeff]
  simp_rw [vacuumMatrix_apply]
  rw [monomial_product,mono_hit]
  rfl

#print axioms vacuum_det
#print axioms vacuum
end OPAC038.Fermion
