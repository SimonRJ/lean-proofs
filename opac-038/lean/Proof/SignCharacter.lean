import Reduction
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

noncomputable section
open Equiv Equiv.Perm Multiset
namespace OPAC038.SignCharacter
open OPAC038.Singletons OPAC038.SignRow OPAC038.Reduction

/-- Expand multiplicities, including one-cycles. -/
def expand : ℕ → (ℕ → ℕ) → Multiset ℕ
  | 0, _ => 0
  | m+1, f => expand m f + Multiset.replicate (f (m+1)) (m+1)

variable {n : ℕ}

theorem expand_count (m : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (expand m f).count i = if 0 < i ∧ i ≤ m then f i else 0 := by
  induction m with
  | zero => simp [expand]; split <;> omega
  | succ m ih =>
    rw [expand,Multiset.count_add,Multiset.count_replicate,ih]
    by_cases h : m+1=i
    · subst i
      simp
    · rw [if_neg h,add_zero]
      have k : (0 < i ∧ i ≤ m) ↔ (0 < i ∧ i ≤ m+1) := by omega
      simp only [k]

theorem expand_sum (m : ℕ) (f : ℕ → ℕ) : (expand m f).sum = weight m f := by
  unfold weight
  induction m with
  | zero => simp [expand,total]
  | succ m ih =>
    rw [expand,Multiset.sum_add,Multiset.sum_replicate,ih,total]
    simp [mul_comm]

theorem expand_card (m : ℕ) (f : ℕ → ℕ) : (expand m f).card = OPAC038.parts m f := by
  unfold OPAC038.parts
  induction m with
  | zero => simp [expand,total]
  | succ m ih => rw [expand,Multiset.card_add,Multiset.card_replicate,ih,total]

/-- Actual cycle counts of a permutation, with its fixed points included. -/
def profile (σ : Perm (Fin n)) (i : ℕ) := σ.partition.parts.count i

theorem full_sum (σ : Perm (Fin n)) : σ.partition.parts.sum = n := by
  rw [Nat.Partition.parts_sum,Fintype.card_fin]

theorem recover (σ : Perm (Fin n)) : expand n (profile σ) = σ.partition.parts := by
  apply Multiset.ext.mpr
  intro i
  rw [expand_count]
  split
  · rfl
  · rename_i h
    symm
    apply Multiset.count_eq_zero.mpr
    intro hi
    exact h ⟨σ.partition.parts_pos hi,(Multiset.le_sum_of_mem hi).trans_eq (full_sum σ)⟩

theorem valid (σ : Perm (Fin n)) : Profile n (profile σ) := by
  refine ⟨?_,?_,?_⟩
  · exact Multiset.count_eq_zero.mpr (fun h => Nat.lt_irrefl _ (σ.partition.parts_pos h))
  · intro i hi
    exact Multiset.count_eq_zero.mpr (fun h =>
      Nat.not_le.mpr hi ((Multiset.le_sum_of_mem h).trans_eq (full_sum σ)))
  · rw [← expand_sum,recover,full_sum]

theorem isConj_iff (σ τ : Perm (Fin n)) : IsConj σ τ ↔ profile σ = profile τ := by
  rw [partition_eq_of_isConj]
  constructor
  · intro h
    funext i
    simp only [profile,h]
  · intro h
    apply Nat.Partition.ext
    rw [← recover,← recover,h]

theorem singleton (σ : Perm (Fin n)) :
    profile σ 1 = Fintype.card (Function.fixedPoints σ) := by
  have no : σ.cycleType.count 1 = 0 :=
    Multiset.count_eq_zero.mpr (fun h => by have := two_le_of_mem_cycleType h; omega)
  rw [profile,parts_partition,Multiset.count_add,Multiset.count_replicate,no,
    card_fixedPoints,sum_cycleType]
  simp

theorem signExponent (σ : Perm (Fin n)) :
    (σ.cycleType.sum + σ.cycleType.card) % 2 =
      (n - OPAC038.parts n (profile σ)) % 2 := by
  have b : σ.partition.parts.card ≤ n := by
    apply le_trans _ (full_sum σ).le
    generalize h : σ.partition.parts = m
    have good : ∀ k ∈ m, 0 < k := by
      intro k hk
      exact σ.partition.parts_pos (h.symm ▸ hk)
    clear h
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      have ha := good a (Multiset.mem_cons_self _ _)
      have hs := ih (fun k hk => good k (Multiset.mem_cons_of_mem hk))
      rw [Multiset.card_cons,Multiset.sum_cons]
      omega
  rw [← expand_card,recover]
  have sup := σ.support.card_le_univ
  rw [Fintype.card_fin] at sup
  rw [parts_partition, Multiset.card_add, Multiset.card_replicate,Fintype.card_fin] at b ⊢
  rw [sum_cycleType]
  omega

theorem sign_value (σ : Perm (Fin n)) :
    (sign σ : ℤ) = (-1 : ℤ)^((n - OPAC038.parts n (profile σ)) % 2) := by
  rw [sign_of_cycleType]
  simp only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one]
  rw [neg_one_pow_eq_pow_mod_two,signExponent]

theorem sign_negative (σ : Perm (Fin n)) :
    signNeg n (profile σ) = true ↔ (sign σ : ℤ) < 0 := by
  rw [sign_value,signNeg,decide_eq_true_eq]
  generalize h : (n - OPAC038.parts n (profile σ)) % 2 = r
  have t : r = 0 ∨ r = 1 := by omega
  rcases t with rfl|rfl <;> simp

theorem count_of_profile {f : ℕ → ℕ} (hf : Profile n f) (i : ℕ) :
    (expand n f).count i = f i := by
  rw [expand_count]
  split
  · rfl
  · rename_i h
    by_cases h0 : i = 0
    · subst i; exact hf.1.symm
    · exact (hf.2.1 _ (by omega)).symm

/-- Every column is realised by a permutation, even for n=0. -/
theorem realised {f : ℕ → ℕ} (hf : Profile n f) :
    ∃ σ : Perm (Fin n), profile σ = f := by
  let m := (expand n f).filter (fun i => 2 ≤ i)
  have dec : m + Multiset.replicate (f 1) 1 = expand n f := by
    apply Multiset.ext.mpr
    intro i
    unfold m
    rw [Multiset.count_add,Multiset.count_replicate,Multiset.count_filter,count_of_profile hf]
    by_cases hi : 2 ≤ i
    · simp [hi,show 1 ≠ i by omega]
    · have b : i = 0 ∨ i = 1 := by omega
      rcases b with h|h <;> subst i <;> simp [hf.1]
  have ms : m.sum + f 1 = n := by
    have h := congrArg Multiset.sum dec
    rw [Multiset.sum_add,Multiset.sum_replicate,expand_sum,hf.2.2] at h
    simpa using h
  obtain ⟨σ, tau⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n) (m:=m)).mpr
    ⟨by rw [Fintype.card_fin]; omega, fun i hi => (Multiset.mem_filter.mp hi).2⟩
  refine ⟨σ,?_⟩
  have hs := sum_cycleType σ
  rw [tau] at hs
  funext i
  rw [profile,parts_partition,Fintype.card_fin,tau,show n - σ.support.card = f 1 by omega,
    dec,count_of_profile hf]

abbrev Classes (n : ℕ) := ConjClasses (Perm (Fin n))

def representative (C : Classes n) : Perm (Fin n) :=
  Classical.choose (ConjClasses.mk_surjective C)

theorem mk_repr (C : Classes n) : ConjClasses.mk (representative C) = C :=
  Classical.choose_spec (ConjClasses.mk_surjective C)

theorem class_eq (C D : Classes n) :
    profile (representative C) = profile (representative D) ↔ C = D := by
  rw [← isConj_iff, ← ConjClasses.mk_eq_mk_iff_isConj,mk_repr,mk_repr]

theorem class_profile (σ : Perm (Fin n)) :
    profile (representative (ConjClasses.mk σ)) = profile σ := by
  apply (isConj_iff _ _).mp
  rw [← ConjClasses.mk_eq_mk_iff_isConj,mk_repr]

/-- The exact equivalence of actual conjugacy classes and cycle profiles. -/
def classesEquiv (n : ℕ) : Classes n ≃ {f // Profile n f} := by
  apply Equiv.ofBijective (fun c : Classes n =>
    (⟨profile (representative c), valid _⟩ : {f // Profile n f}))
  constructor
  · exact fun c d h => (class_eq c d).mp (congrArg Subtype.val h)
  · rintro ⟨f,hf⟩
    obtain ⟨σ,hσ⟩ := realised hf
    exact ⟨ConjClasses.mk σ, Subtype.ext ((class_profile σ).trans hσ)⟩

/-- Counting any property of cycle types gives the class count, with
    no factor of the conjugacy class size. -/
theorem count_classes (n : ℕ) (b : (ℕ → ℕ) → Bool) :
    Nat.card {C : Classes n // b (profile (representative C)) = true} =
      ((columns n).filter b).length := by
  classical
  let U := ((columns n).filter b).toFinset
  have mem (f : ℕ → ℕ) : f ∈ U ↔ Profile n f ∧ b f = true := by
    rw [List.mem_toFinset,List.mem_filter,mem_columns]
  let V := {C : Classes n // b (profile (representative C)) = true}
  let p : V → {f // f ∈ U} := fun c =>
    ⟨profile (representative c.val),(mem _).mpr ⟨valid _,c.property⟩⟩
  have hp : Function.Bijective p := by
    constructor
    · intro c d h
      exact Subtype.ext ((class_eq c.val d.val).mp (congrArg Subtype.val h))
    · rintro ⟨f,hf⟩
      obtain ⟨v,t⟩ := (mem f).mp hf
      obtain ⟨σ,hσ⟩ := realised v
      have e := (class_profile σ).trans hσ
      exact ⟨⟨ConjClasses.mk σ, by rw [e]; exact t⟩,Subtype.ext e⟩
  refine (Nat.card_congr (Equiv.ofBijective p hp)).trans ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact List.toFinset_card_of_nodup ((columns_nd n).filter b)

/-- The project signCount counts exactly the distinct conjugacy classes
    on which the actual sign character is negative. -/
theorem signCount_eq (n : ℕ) :
    Nat.card {C : Classes n // (sign (representative C) : ℤ) < 0} = signCount n := by
  have h : (fun C : Classes n => (sign (representative C) : ℤ) < 0) =
      (fun C : Classes n => signNeg n (profile (representative C)) = true) :=
    funext (fun C => propext (sign_negative (representative C)).symm)
  rw [h]
  exact count_classes n (signNeg n)

#print axioms valid
#print axioms singleton
#print axioms isConj_iff
#print axioms sign_negative
#print axioms realised
#print axioms classesEquiv
#print axioms count_classes
#print axioms signCount_eq
end OPAC038.SignCharacter
