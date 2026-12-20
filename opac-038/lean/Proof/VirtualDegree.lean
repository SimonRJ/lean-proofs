import VirtualCycles
import VirtualDet
import FermionEigen
import FermionLower

/-! # Nonnegative value of the proposed character at the identity

Multiplication by the first power sum decrements one exponent. On a
strictly decreasing integer vector this preserves weak decrease. Every tie
has coefficient zero by antisymmetry. We allow negative entries throughout.
-/

noncomputable section
open Equiv Finset
namespace OPAC038.Fermion
open FrobeniusPoly
variable {m r n : ℕ}

theorem staircase_strict (row : List ℕ) (hrow : Reduction.Valid n row) :
    StrictAnti (exponent row) := by
  intro i j hij
  have hv : i.val < j.val := hij
  have hi : i.val < row.length := by omega
  have hj : j.val < row.length := by omega
  have a : row[i.val] ≥ row[j.val] :=
    List.pairwise_iff_getElem.mp hrow.2.1 i.val j.val hi hj hv
  have c (x : ℕ) : Int.ofNat x = (x:ℤ) := rfl
  simp only [exponent, Character.target,c, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some]
  omega

/-- Any strictly increasing endomap lies above the identity. -/
private theorem id_le {σ : Fin m → Fin m} (h : StrictMono σ) (i : Fin m) : i ≤ σ i := by
  obtain ⟨i,hi⟩ := i
  change i ≤ (σ ⟨i,hi⟩).val
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have a : i < m := by omega
    have t := ih a
    have e : (σ ⟨i,a⟩).val < (σ ⟨i+1,hi⟩).val := h (show (⟨i,a⟩ : Fin m) < ⟨i+1,hi⟩ from Nat.lt_succ_self _)
    omega

private theorem perm_strict_id (σ : Perm (Fin m)) (h : StrictMono σ) : σ = 1 := by
  have inv : StrictMono σ.symm := by
    intro i j hij
    by_contra! he
    have a := h.monotone he
    rw [apply_symm_apply, apply_symm_apply] at a
    exact (not_le_of_gt hij) a
  ext i
  have e := id_le inv (σ i)
  rw [symm_apply_apply] at e
  exact le_antisymm e (id_le h i)

theorem K_nonneg_strict (x y : Vec m) (hx : StrictAnti x) (hy : StrictAnti y) :
    0 ≤ K x y := by
  unfold K
  apply sum_nonneg
  intro σ _
  unfold hit
  split
  · rename_i h
    have b : StrictMono σ := by
      intro i j hij
      have v := hx hij
      rw [h.2] at v
      by_contra! he
      exact (not_le_of_gt v) (hy.antitone he)
    rw [perm_strict_id σ b]
    simp [sg]
  · simp

theorem hit_permute (x y : Vec m) (σ : Perm (Fin m)) :
    hit (x ∘ σ) (y ∘ σ) = hit x y := by
  have a : NN (x ∘ σ) ↔ NN x := by
    constructor
    · intro h i
      obtain ⟨j,rfl⟩ := σ.surjective i
      exact h j
    · exact fun h i => h (σ i)
  have b : x ∘ σ = y ∘ σ ↔ x = y := by
    constructor
    · intro h
      funext i
      obtain ⟨j,rfl⟩ := σ.surjective i
      exact congrFun h j
    · rintro rfl; rfl
  simp only [hit,a,b]

theorem K_first_permute (x y : Vec m) (σ : Perm (Fin m)) :
    K (x ∘ σ) y = sg σ * K x y := by
  rw [K,K,← Equiv.sum_comp (Equiv.mulRight σ)
    (fun τ : Perm (Fin m) => sg τ * hit (x ∘ σ) (y ∘ τ)), mul_sum]
  apply sum_congr rfl
  intro τ _
  change sg (τ*σ) * hit (x ∘ σ) ((y ∘ τ) ∘ σ) = _
  rw [sg_mul, hit_permute]
  ring

def paths (r k : ℕ) : Poly r := vandermonde r * powers r 1 ^ k

theorem paths_zero (x : Vec (r+1)) :
    paths r 0 x = K x (fun i => ((r-i.val:ℕ):ℤ)) := by
  rw [paths,pow_zero,mul_one,vacuum]

theorem paths_step (k : ℕ) (x : Vec (r+1)) :
    paths r (k+1) x = ∑ i, paths r k (lower x i 1) := by
  rw [paths,pow_succ,← mul_assoc,lowering]
  rfl

theorem paths_sign (k : ℕ) (x : Vec (r+1)) (σ : Perm (Fin (r+1))) :
    paths r k (x ∘ σ) = sg σ * paths r k x := by
  induction k generalizing x with
  | zero => rw [paths_zero,paths_zero,K_first_permute]
  | succ k ih =>
    rw [paths_step,paths_step,mul_sum,← Equiv.sum_comp σ
      (fun i => sg σ * paths r k (lower x i 1))]
    apply sum_congr rfl
    intro i _
    have a : lower (x ∘ σ) i 1 = lower x (σ i) 1 ∘ σ := by
      funext j
      simp [lower,σ.injective.eq_iff]
    rw [a,ih]

theorem paths_tie (k : ℕ) (x : Vec (r+1)) {i j : Fin (r+1)}
    (ne : i ≠ j) (e : x i = x j) : paths r k x = 0 := by
  have b : x ∘ swap i j = x := by
    funext h
    by_cases hi : h = i
    · subst h; simp [e]
    by_cases hj : h = j
    · subst h; simp [e]
    simp [swap_apply_of_ne_of_ne hi hj]
  have z := paths_sign k x (swap i j)
  rw [b,sg_swap ne,neg_one_mul] at z
  omega

theorem lower_weak (x : Vec m) (h : StrictAnti x) (i : Fin m) :
    Antitone (lower x i 1) := by
  intro j l hle
  rcases hle.eq_or_lt with a|a
  · subst l; exact le_rfl
  have b := h a
  unfold lower
  split_ifs <;> omega

theorem paths_nonneg (k : ℕ) (x : Vec (r+1)) (h : Antitone x) : 0 ≤ paths r k x := by
  induction k generalizing x with
  | zero =>
    by_cases hi : Function.Injective x
    · rw [paths_zero]
      apply K_nonneg_strict
      · exact fun _ _ a => lt_of_le_of_ne (h a.le) (hi.ne a.ne')
      · intro i j h
        have u : i.val < j.val := h
        change ((r-j.val : ℕ):ℤ) < ((r-i.val : ℕ):ℤ)
        omega
    · unfold Function.Injective at hi
      push_neg at hi
      obtain ⟨i,j,a,b⟩ := hi
      rw [paths_tie _ _ b a]
  | succ k ih =>
    by_cases hi : Function.Injective x
    · have hs : StrictAnti x := fun _ _ a => lt_of_le_of_ne (h a.le) (hi.ne a.ne')
      rw [paths_step]
      exact sum_nonneg (fun i _ => ih _ (lower_weak x hs i))
    · unfold Function.Injective at hi
      push_neg at hi
      obtain ⟨i,j,a,b⟩ := hi
      rw [paths_tie _ _ b a]

theorem identity_nonneg (n : ℕ) (hn : 0 < n) (row : List ℕ) (hrow : Reduction.Valid n row) :
    0 ≤ Character.value n row (SignCharacter.profile (1 : Perm (Fin n))) := by
  rw [value_frobenius]
  rw [Virtual.identity_cycleProduct _ n hn]
  exact paths_nonneg n _ (staircase_strict row hrow).antitone


private theorem twice_stair_sum (m : ℕ) :
    2 * (∑ i : Fin m, ((m-1-i.val : ℕ):ℤ)) = (m:ℤ) * ((m:ℤ)-1) := by
  have h : (∑ i : Fin m, ((m-1-i.val : ℕ):ℤ)) = ∑ i : Fin m, (i.val:ℤ) := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin m => (i.val:ℤ))]
    apply sum_congr rfl
    intro i _
    change ((m-1-i.val : ℕ):ℤ) = ((Fin.rev i).val:ℤ)
    rw [Fin.val_rev]
    omega
  rw [h]
  clear h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc,Fin.val_last,Nat.cast_succ]
    rw [mul_add,ih]
    ring

theorem row_weight (n : ℕ) (hn : 0 < n) (row : List ℕ) (hrow : Reduction.Valid n row) :
    (∑ i : Fin (row.length - 1 + 1), Character.target row i.val) = (n:ℤ) := by
  have hl : 0 < row.length := by
    by_contra! h
    have e : row = [] := List.length_eq_zero_iff.mp (by omega)
    have a := hrow.1
    rw [e,List.sum_nil] at a
    omega
  have h : row.length - 1 + 1 = row.length := by omega
  rw [h]
  have a (i : Fin row.length) : Character.target row i.val = (row.get i:ℤ) := by
    rw [Character.target,List.getElem?_eq_getElem i.isLt]
    rfl
  simp_rw [a]
  rw [← Nat.cast_sum,← List.sum_ofFn,List.ofFn_get,hrow.1]

theorem exponent_sum (n : ℕ) (hn : 0 < n) (row : List ℕ) (hrow : Reduction.Valid n row) :
    2 * (∑ i, FrobeniusPoly.exponent row i) =
      2 * n + ((row.length - 1 + 1:ℕ):ℤ) * (((row.length - 1 + 1:ℕ):ℤ)-1) := by
  unfold exponent
  rw [sum_add_distrib,mul_add,row_weight n hn row hrow,← twice_stair_sum]
  rfl

#print axioms exponent_sum

#print axioms staircase_strict
#print axioms paths_sign
#print axioms paths_nonneg
#print axioms identity_nonneg
end OPAC038.Fermion
