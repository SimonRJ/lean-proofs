import SchurInner
import VirtualBase

/-! The permutation representation on the free complex vector space
of a finite group action has trace equal to its fixed-point count. -/

noncomputable section
open LinearMap Module Representation Equiv
namespace OPAC038.Schur
open Virtual
variable {n : ℕ}

def permSpace (A : Type) [Fintype A] [MulAction (Perm (Fin n)) A] :
    Space (Perm (Fin n)) where
  V := A →₀ ℂ
  ρ := Representation.ofMulAction ℂ _ A

theorem perm_trace (A : Type) [Fintype A] [MulAction (Perm (Fin n)) A] (g : Perm (Fin n)) :
    (permSpace (n:=n) A).χ g = (fixedCount A g : ℂ) := by
  classical
  let b : Basis A ℂ (A →₀ ℂ) := Finsupp.basisSingleOne
  change LinearMap.trace ℂ (A →₀ ℂ) (Representation.ofMulAction ℂ (Perm (Fin n)) A g) = _
  rw [trace_eq_matrix_trace ℂ b, Matrix.trace]
  have h (i : A) : b.repr (Representation.ofMulAction ℂ (Perm (Fin n)) A g (b i)) i =
      if g • i = i then (1:ℂ) else 0 := by
    change Representation.ofMulAction ℂ (Perm (Fin n)) A g (Finsupp.single i 1) i = _
    rw [Representation.ofMulAction_single,Finsupp.single_apply]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply,h]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,fixedCount,Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp

theorem perm_inv (A : Type) [Fintype A] [MulAction (Perm (Fin n)) A] (g : Perm (Fin n)) :
    fixedCount A g⁻¹ = fixedCount A g := by
  unfold fixedCount
  have h : (fun x : A => g⁻¹ • x = x) = (fun x : A => g • x = x) := by
    funext x
    exact propext (inv_smul_eq_iff.trans eq_comm)
  rw [h]

theorem signed_realise {F : Perm (Fin n) → ℤ} (h : Signed F) :
    (∀ g, F g⁻¹ = F g) ∧
    ∃ U W : Space (Perm (Fin n)), ∀ g, U.χ g - W.χ g = (F g : ℂ) := by
  obtain ⟨f,t,⟨A,_,_,hf⟩,⟨B,_,_,ht⟩,eq⟩ := h
  constructor
  · intro g
    rw [eq,eq,hf,hf,ht,ht,perm_inv,perm_inv]
  · refine ⟨permSpace A,permSpace B,fun g => ?_⟩
    rw [perm_trace,perm_trace,eq,hf,ht,Int.cast_sub]

#print axioms signed_realise
end OPAC038.Schur
