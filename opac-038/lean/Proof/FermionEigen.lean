import FermionPair
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
noncomputable section
namespace OPAC038.Fermion
open Equiv Finset
variable {m : ℕ}

theorem sg_mul (σ τ : Perm (Fin m)) : sg (σ * τ) = sg σ * sg τ := by
  simp [sg]
theorem sg_swap {i l : Fin m} (ne : i ≠ l) : sg (swap i l) = -1 := by
  simp [sg, Perm.sign_swap ne]

theorem cancel (F : Vec m → ℤ) (y : Vec m) {i l : Fin m} (ne : i ≠ l)
    (h : ∀ z, F (z ∘ swap i l) = F z) :
    ∑ σ : Perm (Fin m), sg σ * F (y ∘ σ) = 0 := by
  let t : Perm (Fin m) := swap i l
  have v := Equiv.sum_comp (Equiv.mulRight t) (fun σ => sg σ * F (y ∘ σ))
  have a (σ : Perm (Fin m)) :
      sg (σ*t) * F (y ∘ ⇑(σ*t)) = -(sg σ * F (y ∘ σ)) := by
    rw [sg_mul,show sg t = -1 from sg_swap ne,
      show y ∘ ⇑(σ*t) = (y ∘ σ) ∘ swap i l by rfl,h]
    ring
  change (∑ σ : Perm (Fin m), sg (σ*t) * F (y ∘ ⇑(σ*t))) = _ at v
  simp only [a,sum_neg_distrib] at v
  omega

def part (x : Vec m) (i l : Fin m) (z : Vec m) : ℤ :=
  if rest x z i l ∧ x i + x l = z i + z l then 1 else 0

theorem part_inv (x : Vec m) (i l : Fin m) (z : Vec m) :
    part x i l (z ∘ swap i l) = part x i l z := by
  have r : rest x (z ∘ swap i l) i l ↔ rest x z i l := by
    unfold rest
    constructor <;> intro h b u v <;>
      simpa only [Function.comp_apply,swap_apply_of_ne_of_ne u v] using h b u v
  simp only [part,r,Function.comp_apply,swap_apply_left,swap_apply_right,add_comm (z l)]

def V (T : ℕ) (x y : Vec m) (i l : Fin m) :=
  ∑ σ : Perm (Fin m), sg σ * sweep T x (y ∘ σ) i l

theorem V_add {T : ℕ} (x y : Vec m) (hx : NN x) (hy : NN y)
    (ht : ∀ i, x i ≤ T) (i l : Fin m) :
    V T x y i l + V T x y l i =
    (if i = l then 2 * x i * K x y else -K x y) := by
  by_cases e : i=l
  · subst l
    have v : V T x y i i = x i * K x y := by
      rw [V,K,mul_sum]
      apply sum_congr rfl
      intro σ _
      rw [diag x _ hx i (ht i)]
      ring
    rw [v,if_pos rfl]; ring
  rw [if_neg e,V,V,← sum_add_distrib]
  have h (σ : Perm (Fin m)) : sg σ * sweep T x (y ∘ σ) i l + sg σ * sweep T x (y ∘ σ) l i =
      sg σ * part x i l (y ∘ σ) - sg σ * hit x (y ∘ σ) := by
    rw [← mul_add,two_sweeps x (y ∘ σ) hx (fun j => hy _) ht i l e,mul_sub]
    rfl
  simp_rw [h]
  rw [sum_sub_distrib,cancel _ _ e (part_inv x i l),zero_sub,K]

theorem sumV (T : ℕ) (x y : Vec m) :
    (∑ i, ∑ l, V T x y i l) =
    ∑ k ∈ Icc 1 T, ∑ i, ∑ l, K (lower x i k) (lower y l k) := by
  have eql (σ : Perm (Fin m)) (l : Fin m) (k : ℕ) :
      (lower y (σ l) k) ∘ σ = lower (y ∘ σ) l k := by
    funext j
    simp [lower,σ.injective.eq_iff]
  rw [sum_comm (s:=Icc 1 T)]
  apply sum_congr rfl
  intro i _
  unfold V K sweep
  simp_rw [mul_sum]
  rw [sum_comm, sum_comm (s:=Icc 1 T)]
  conv_rhs =>
    arg 2; ext l; rw [sum_comm]
  rw [sum_comm (f:=fun l σ => ∑ k ∈ Icc 1 T, sg σ * hit (lower x i k) (lower y l k ∘ σ))]
  apply sum_congr rfl
  intro σ _
  rw [← Equiv.sum_comp σ (fun l => ∑ k ∈ Icc 1 T, sg σ * hit (lower x i k) (lower y l k ∘ σ))]
  simp_rw [eql]

theorem eigen {T : ℕ} (x y : Vec m) (hx : NN x) (hy : NN y)
    (ht : ∀ i, x i ≤ T) (n : ℕ)
    (hn : 2 * (∑ i, x i) = 2 * n + (m:ℤ) * (m-1)) :
    (∑ k ∈ Icc 1 T, ∑ i, ∑ l, K (lower x i k) (lower y l k)) = n * K x y := by
  rw [← sumV]
  have r (i : Fin m) :
      (∑ l, (V T x y i l + V T x y l i)) = (2*x i+1-m)*K x y := by
    simp_rw [V_add x y hx hy ht]
    have e (l : Fin m) : (if i=l then 2*x i*K x y else -K x y) =
        (if i=l then (2*x i+1)*K x y else 0) - K x y := by
      split <;> ring
    simp_rw [e]
    rw [sum_sub_distrib]
    simp [sub_mul]
  have S := sum_congr (s₁:=univ) rfl (fun i _ => r i)
  simp only [sum_add_distrib,← sum_mul,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,hn] at S
  have c : (∑ i, ∑ l, V T x y l i) = ∑ i, ∑ l, V T x y i l := sum_comm
  rw [c] at S
  linarith only [S]
end OPAC038.Fermion
