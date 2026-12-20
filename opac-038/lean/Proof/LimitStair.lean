import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace OPAC038.Fermion
open Finset
variable {m : ℕ}

private theorem stairs_sorted (x : Fin m → ℤ) (hi : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin m), StrictMono (fun i => x (σ i)) := by
  let S := univ.image x
  have hc : S.card = m := by unfold S; rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  let y := S.orderEmbOfFin hc
  have ex (i : Fin m) : ∃ j, x j = y i := by
    have t : y i ∈ univ.image x := S.orderEmbOfFin_mem hc i
    obtain ⟨j,_,h⟩ := mem_image.mp t
    exact ⟨j,h⟩
  choose f hf using ex
  have h : Function.Injective f := by
    intro i j h
    exact y.injective (by rw [← hf,← hf,h])
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp h)
  exact ⟨σ, by change StrictMono (fun i => x (f i)); simp_rw [hf]; exact y.strictMono⟩

private theorem stairs_lb (y : Fin m → ℤ) (hn : ∀ i, 0 ≤ y i) (hm : StrictMono y)
    (i : Fin m) : (i.val:ℤ) ≤ y i := by
  rcases i with ⟨i,hi⟩
  induction i with
  | zero => simpa using hn ⟨0,hi⟩
  | succ i ih =>
    have hi' : i < m := by omega
    have u := ih hi'
    have v : y ⟨i,hi'⟩ < y ⟨i+1,hi⟩ := hm (by exact Nat.lt_succ_self _)
    change (i:ℤ) ≤ y ⟨i,hi'⟩ at u
    change ((i+1:ℕ):ℤ) ≤ y ⟨i+1,hi⟩
    omega

private theorem stairs_sum (m : ℕ) : (m:ℤ)*(m-1) = 2 * ∑ i : Fin m, (i.val:ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, Nat.cast_succ]
    rw [mul_add,← ih]
    ring

theorem stair (x : Fin m → ℤ) (hn : ∀ i, 0 ≤ x i) (hi : Function.Injective x) :
    (m:ℤ)*(m-1) ≤ 2 * ∑ i, x i := by
  obtain ⟨σ,hσ⟩ := stairs_sorted x hi
  rw [stairs_sum, ← Equiv.sum_comp σ x]
  have l := sum_le_sum (s:=univ) (fun i _ => stairs_lb (fun j => x (σ j)) (fun _ => hn _) hσ i)
  omega

theorem stair_eq (x : Fin m → ℤ) (hn : ∀ i, 0 ≤ x i) (hi : Function.Injective x)
    (heq : (m:ℤ)*(m-1) = 2 * ∑ i, x i) :
    ∃ σ : Equiv.Perm (Fin m), x = (fun i : Fin m => ((m-1-i.val :ℕ):ℤ)) ∘ σ := by
  obtain ⟨σ,hσ⟩ := stairs_sorted x hi
  rw [stairs_sum, ← Equiv.sum_comp σ x] at heq
  have l := stairs_lb (fun j => x (σ j)) (fun _ => hn _) hσ
  have k (i : Fin m) : x (σ i) = (i.val:ℤ) := by
    by_contra h
    have v : (∑ i : Fin m, (i.val:ℤ)) < ∑ i, x (σ i) :=
      sum_lt_sum (fun j _ => l j) ⟨i,mem_univ i,lt_of_le_of_ne (l i) (Ne.symm h)⟩
    omega
  refine ⟨σ.symm.trans Fin.revPerm, ?_⟩
  funext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [k,Function.comp_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
  change (j.val:ℤ) = ((m-1-(m-(j.val+1)):ℕ):ℤ)
  omega

#print axioms stair
#print axioms stair_eq
end OPAC038.Fermion
