import FermionEigen
import LimitStair
import VirtualDet
/-!
# Boundary of the coefficient recurrence
Signed matching kills repeated entries. This both identifies the vacuum
and proves that all cycle terms with k above the degree vanish.
-/
noncomputable section
namespace OPAC038.Fermion
open Finset Equiv FrobeniusPoly
variable {m : ℕ} {x y : Vec m}

theorem sign_square (σ : Perm (Fin m)) : sg σ * sg σ = 1 := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [sg,h]

theorem perm_right (x y : Vec m) (τ : Perm (Fin m)) :
    K x (y ∘ τ) = sg τ * K x y := by
  have e := Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => sg σ * hit x (y ∘ σ))
  change (∑ σ : Perm (Fin m), sg (τ*σ) * hit x (y ∘ ⇑(τ*σ))) = K x y at e
  rw [← e,mul_sum,K]
  apply sum_congr rfl
  intro σ _
  rw [sg_mul,← mul_assoc,← mul_assoc,sign_square,one_mul]
  rfl

theorem K_self (x : Vec m) (hx : NN x) (hi : Function.Injective x) : K x x = 1 := by
  unfold K
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · have e : x ∘ ⇑(1 : Perm (Fin m)) = x := rfl
    rw [e];simp [sg,hit,hx]
  · intro σ _ hn
    have a : x ≠ x ∘ σ := by
      intro eq
      apply hn
      apply Equiv.ext
      intro i
      exact hi (congrFun eq i).symm
    simp [hit,a]

theorem K_left (x y : Vec m) (h : ¬ NN x) : K x y = 0 := by simp [K,hit,h]

theorem K_right (x y : Vec m) (h : ¬ NN y) : K x y = 0 := by
  apply sum_eq_zero
  intro σ _
  have e : ¬ (NN x ∧ x = y ∘ σ) := by
    rintro ⟨hx,rfl⟩
    apply h
    intro i
    simpa using hx (σ.symm i)
  rw [hit,if_neg e,mul_zero]

theorem repeat_right (x y : Vec m) (h : ¬ Function.Injective y) : K x y = 0 := by
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨i,l,e,ne⟩ := h
  have t : y ∘ swap i l = y := by
    funext b
    by_cases u : b=i
    · subst b;simp [e]
    by_cases v : b=l
    · subst b;simp [e]
    simp [swap_apply_of_ne_of_ne u v]
  have q := perm_right x y (swap i l)
  rw [t,sg_swap ne,neg_one_mul] at q
  omega

theorem repeat_left (x y : Vec m) (h : ¬ Function.Injective x) : K x y = 0 := by
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨i,l,e,ne⟩ := h
  apply cancel (hit x) y ne
  intro z
  have t : x ∘ swap i l = x := by
    funext b
    by_cases u : b=i
    · subst b;simp [e]
    by_cases v : b=l
    · subst b;simp [e]
    simp [swap_apply_of_ne_of_ne u v]
  have a : x = z ∘ swap i l ↔ x = z := by
    constructor
    · intro eq
      conv_lhs => rw [← t,eq]
      funext j; simp
    · rintro rfl;exact t.symm
  simp only [hit,a]

theorem vacuum_pair {r : ℕ} (a b : E r)
    (hb : ((r+1 : ℕ):ℤ)*(((r+1:ℕ):ℤ)-1) = 2 * ∑ i, b i) :
    vandermonde r a * vandermonde r b = K a b := by
  rw [vacuum,vacuum]
  by_cases nn : NN b
  · by_cases hi : Function.Injective b
    · obtain ⟨τ,eq⟩ := stair_eq b nn hi hb
      let z : Vec (r+1) := fun i => ((r-i.val : ℕ):ℤ)
      change b = z ∘ τ at eq
      have q := perm_right b z τ
      rw [← eq, K_self b nn hi] at q
      have l : K b z = sg τ := by
        calc
          _ = sg τ * (sg τ * K b z) := by rw [← mul_assoc,sign_square,one_mul]
          _ = sg τ := by rw [← q,mul_one]
      change K a z * K b z = _
      rw [l,eq,perm_right,mul_comm]
    · rw [repeat_left b _ hi,repeat_right a b hi,mul_zero]
  · rw [K_left b _ nn,K_right a b nn,mul_zero]

theorem lower_sum (x : Vec m) (i : Fin m) (k : ℕ) :
    (∑ j, lower x i k j) = (∑ j, x j) - k := by
  simp [lower,sum_sub_distrib]

def level (n : ℕ) (x : Vec m) := 2 * (∑ i, x i) = 2 * n + (m:ℤ) * (m-1)

theorem level.lower {n k : ℕ} (h : level n x) (i : Fin m) (le : k ≤ n) :
    level (n-k) (Fermion.lower x i k) := by
  unfold level at *
  rw [lower_sum,Nat.cast_sub le]
  linarith

theorem above {n k : ℕ} (h : level n x) (gt : n < k) (i : Fin m) (y : Vec m) :
    K (lower x i k) y = 0 := by
  by_cases nn : NN (lower x i k)
  · apply repeat_left
    intro hi
    have u := stair _ nn hi
    rw [lower_sum] at u
    unfold level at h
    omega
  exact K_left _ _ nn

theorem lower_nn (x : Vec m) (h : ¬ NN x) (i : Fin m) (k : ℕ) :
    ¬ NN (lower x i k) := by
  intro u
  apply h
  intro j
  have e := u j
  unfold lower at e
  split at e <;> omega

theorem level_eigen {n : ℕ} (x y : Vec m) (h : level n x) :
    (∑ k ∈ Icc 1 n, ∑ i, ∑ l, K (lower x i k) (lower y l k)) = n * K x y := by
  by_cases hx : NN x
  · by_cases hy : NN y
    · let T := n + (∑ i,x i).toNat
      have ht (i : Fin m) : x i ≤ T := by
        have u := single_le_sum (f:=x) (fun j _ => hx j) (mem_univ i)
        unfold T
        omega
      rw [← eigen x y hx hy ht n h]
      refine sum_subset ?_ ?_
      · intro k hk; rw [mem_Icc] at hk ⊢; unfold T; omega
      intro k hk hn
      have gt : n < k := by simp only [mem_Icc] at hk hn;omega
      exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => above h gt i _
    · rw [K_right x y hy,mul_zero]
      exact sum_eq_zero fun k _ => sum_eq_zero fun i _ =>
        sum_eq_zero fun j _ => K_right _ _ (lower_nn y hy j k)
  · rw [K_left x y hx,mul_zero]
    exact sum_eq_zero fun k _ => sum_eq_zero fun i _ =>
      sum_eq_zero fun j _ => K_left _ _ (lower_nn x hx i k)

#print axioms vacuum_pair
#print axioms level_eigen
end OPAC038.Fermion
