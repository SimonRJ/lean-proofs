import VirtualBase
import FrobeniusPoly
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Cycle labels for permutations, including fixed points -/
noncomputable section
open Equiv Equiv.Perm Finset
namespace OPAC038.Virtual
open FrobeniusPoly
variable {n r : ℕ} (g : Perm (Fin n))

abbrev Cyc := (g.cycleFactorsFinset : Type) ⊕ Function.fixedPoints g

def len : Cyc g → ℕ
  | .inl c => c.val.support.card
  | .inr _ => 1

def label (i : Fin n) : Cyc g :=
  if h : i ∈ g.support then Sum.inl ⟨g.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.mpr h⟩
  else Sum.inr ⟨i,not_mem_support.mp h⟩

theorem left_iff (i : Fin n) (c : g.cycleFactorsFinset) :
    label g i = Sum.inl c ↔ i ∈ c.val.support := by
  by_cases h : i ∈ g.support
  · rw [label,dif_pos h,Sum.inl.injEq,Subtype.ext_iff]
    exact eq_comm.trans (eq_cycleOf_of_mem_cycleFactorsFinset_iff g c.val c.property i)
  · have k : i ∉ c.val.support := fun hi => h (mem_cycleFactorsFinset_support_le c.property hi)
    simp [label,h,k]

theorem right_iff (i : Fin n) (x : Function.fixedPoints g) :
    label g i = Sum.inr x ↔ i = x.val := by
  by_cases h : i ∈ g.support
  · have b : i ≠ x.val := fun h' => mem_support.mp h (h'.symm ▸ (show g x.val = x.val from x.property))
    simp [label,h,b]
  · rw [label,dif_neg h,Sum.inr.injEq,Subtype.ext_iff]

theorem fibre (c : Cyc g) : (univ.filter (fun i => label g i = c)).card = len g c := by
  cases c with
  | inl c =>
    have t : univ.filter (fun i => label g i = Sum.inl c) = c.val.support := by
      ext i
      simp [left_iff]
    rw [t,len]
  | inr x =>
    have t : univ.filter (fun i => label g i = Sum.inr x) = {x.val} := by
      ext i
      simp [right_iff]
    rw [t,len,card_singleton]

theorem label_surj : Function.Surjective (label g) := by
  intro c
  cases c with
  | inl c =>
    obtain ⟨i,hi⟩ := (show c.val.support.Nonempty from
      nonempty_iff_ne_empty.mpr (fun h =>
        (mem_cycleFactorsFinset_iff.mp c.property).1.ne_one (support_eq_empty_iff.mp h)))
    exact ⟨i,(left_iff g i c).mpr hi⟩
  | inr x => exact ⟨x.val,(right_iff g _ x).mpr rfl⟩

theorem label_inv (i : Fin n) : label g (g i) = label g i := by
  by_cases h : i ∈ g.support
  · have k : g i ∈ g.support := mem_support.mpr (g.injective.ne (mem_support.mp h))
    rw [label,dif_pos k,label,dif_pos h,Sum.inl.injEq,Subtype.ext_iff]
    exact cycleOf_self_apply g i
  · rw [not_mem_support.mp h]

theorem label_eq {i j : Fin n} (a : label g i = label g j) : g.SameCycle i j := by
  generalize h : label g j = c at a
  cases c with
  | inl c =>
    have hi := (left_iff g i c).mp a
    have hj := (left_iff g j c).mp h
    exact (sameCycle_iff_cycleOf_eq_of_mem_support
      (mem_cycleFactorsFinset_support_le c.property hi)
      (mem_cycleFactorsFinset_support_le c.property hj)).mpr
        ((cycle_is_cycleOf hi c.property).symm.trans (cycle_is_cycleOf hj c.property))
  | inr x =>
    have e := ((right_iff g i x).mp a).trans ((right_iff g j x).mp h).symm
    exact e ▸ SameCycle.rfl

theorem label_constant {β : Type} (a : Fin n → β) (h : ∀ i, a (g i) = a i)
    {i j : Fin n} (e : label g i = label g j) : a i = a j := by
  obtain ⟨m,hm⟩ := (label_eq g e).exists_nat_pow_eq
  subst j
  clear e
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',mul_apply,h,ih]

theorem by_lengths {M : Type} [CommMonoid M] (p : ℕ → M) :
    (∏ c : Cyc g, p (len g c)) = (g.partition.parts.map p).prod := by
  classical
  rw [Fintype.prod_sum_type,parts_partition,Multiset.map_add,Multiset.prod_add,
    Multiset.map_replicate,Multiset.prod_replicate]
  apply congrArg₂ (· * ·)
  · rw [cycleType_def,Multiset.map_map]
    exact (Finset.prod_attach g.cycleFactorsFinset (fun c => p c.support.card))
  · simp only [len,prod_const,card_univ,card_fixedPoints,sum_cycleType]

theorem by_profile (r n : ℕ) (f : ℕ → ℕ) :
    allCycles r n f = ((SignCharacter.expand n f).map (powers r)).prod := by
  induction n with
  | zero => simp [allCycles,SignCharacter.expand]
  | succ n ih =>
    unfold allCycles at ih ⊢
    rw [List.range_succ,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
      ih,SignCharacter.expand,Multiset.map_add,Multiset.prod_add,Multiset.map_replicate,
      Multiset.prod_replicate]

theorem cycles_product (r : ℕ) (hn : 0 < n) :
    cycleProduct r n (SignCharacter.profile g) = ∏ c : Cyc g, powers r (len g c) := by
  rw [by_lengths]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [cycles_eq,by_profile,SignCharacter.recover]

/-- The identity permutation has n cycles of length one. -/
theorem identity_cycles (r n : ℕ) :
    allCycles r n (SignCharacter.profile (1 : Perm (Fin n))) = powers r 1 ^ n := by
  rw [by_profile, SignCharacter.recover, parts_partition, cycleType_one, zero_add,
    support_one, card_empty, Nat.sub_zero, Fintype.card_fin, Multiset.map_replicate,
    Multiset.prod_replicate]

theorem identity_cycleProduct (r n : ℕ) (hn : 0 < n) :
    cycleProduct r n (SignCharacter.profile (1 : Perm (Fin n))) = powers r 1 ^ n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [cycles_eq,identity_cycles]

#print axioms identity_cycles
#print axioms cycles_product
#print axioms label_constant
#print axioms fibre
end OPAC038.Virtual
