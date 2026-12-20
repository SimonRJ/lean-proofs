import FrobeniusPoly
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite

/-! # The product of power sums counts weighted colourings -/
noncomputable section
open Equiv Finset
namespace OPAC038.Virtual
open FrobeniusPoly
variable {r : ℕ} {α : Type} [Fintype α]

def content (r : ℕ) (w : α → ℕ) (x : α → Fin (r+1)) : E r :=
  ∑ a, (w a) • basis r (x a).val

omit [Fintype α] in
theorem mono_sum (s : Finset α) (v : α → E r) :
    (∏ a ∈ s, mono (v a)) = mono (∑ a ∈ s, v a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact AddMonoidAlgebra.one_def
  | @insert a s h ih => rw [prod_insert h,sum_insert h,ih,mono_mul]

theorem powers_mono (r k : ℕ) :
    powers r k = ∑ i : Fin (r+1), mono (k • basis r i.val) := by
  have h : powers r k = ∑ i : Fin (r+1), X r i.val ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun i => X r i ^ k)]
    have q : (List.range (r+1)).toFinset = Finset.range (r+1) := by ext i; simp
    rw [powers,← List.sum_toFinset _ List.nodup_range,q]
  rw [h]
  exact sum_congr rfl (fun i _ => by rw [X,mono,AddMonoidAlgebra.single_pow,one_pow,mono])

theorem word_sum [DecidableEq α] (r : ℕ) (w : α → ℕ) :
    (∏ a, powers r (w a)) = ∑ x : α → Fin (r+1), mono (content r w x) := by
  classical
  simp_rw [powers_mono]
  rw [Fintype.prod_sum]
  exact sum_congr rfl (fun x _ => mono_sum univ (fun a => w a • basis r (x a).val))

omit [Fintype α] in
theorem coeff_sum (s : Finset α) (v : α → Poly r) (e : E r) :
    (∑ i ∈ s, v i) e = ∑ i ∈ s, v i e := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; rfl
  | @insert a s h ih => rw [sum_insert h,sum_insert h,add_coeff,ih]

theorem word_count (r : ℕ) (w : α → ℕ) (e : E r) :
    (∏ a, powers r (w a)) e = (Nat.card {x : α → Fin (r+1) // content r w x = e} : ℤ) := by
  classical
  rw [word_sum,coeff_sum,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,
    Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  rw [mono,AddMonoidAlgebra.single_apply]
  split <;> simp

#print axioms word_count
end OPAC038.Virtual
