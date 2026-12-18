/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# A verified list enumeration of partitions

Mathlib's `Fintype (Nat.Partition n)` instance goes through compositions, so it is far too
slow for the kernel to evaluate beyond very small `n`. This file defines a direct
enumeration `gen f k n` of weakly decreasing lists and proves it is sound, complete and
duplicate-free. The bridge theorem `card_rankClass_eq` turns the size of a rank class into
the length of a filtered list, which `decide +kernel` can then evaluate.
-/
import OPAC001.Rank

namespace OPAC001

open Finset

/-- `gen f k n` lists the weakly decreasing lists of positive integers, each at most `k`,
with sum `n`. The fuel `f` must be at least `n`. -/
def gen : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, n => if n = 0 then [[]] else []
  | f + 1, k, n =>
    if n = 0 then [[]] else
      (List.range' 1 (min k n)).flatMap fun j => (gen f j (n - j)).map (j :: ·)

/-- The predicate described by `gen`. -/
def Valid (k n : ℕ) (l : List ℕ) : Prop :=
  l.Sorted (· ≥ ·) ∧ (∀ x ∈ l, 0 < x ∧ x ≤ k) ∧ l.sum = n

theorem valid_of_mem_gen : ∀ (f k n : ℕ) (l : List ℕ), l ∈ gen f k n → Valid k n l
  | 0, k, n, l, h => by
    by_cases hn : n = 0
    · simp only [gen, hn, if_true, List.mem_singleton] at h
      subst h hn
      simp [Valid]
    · simp [gen, hn] at h
  | f + 1, k, n, l, h => by
    by_cases hn : n = 0
    · simp only [gen, hn, if_true, List.mem_singleton] at h
      subst h hn
      simp [Valid]
    · simp only [gen, hn, if_false, List.mem_flatMap, List.mem_range'_1, List.mem_map] at h
      obtain ⟨j, ⟨hj1, hj2⟩, t, ht, rfl⟩ := h
      obtain ⟨hs, hb, hsum⟩ := valid_of_mem_gen f j (n - j) t ht
      have hjk : j ≤ k := by omega
      have hjn : j ≤ n := by omega
      refine ⟨List.sorted_cons.2 ⟨fun b hb' => (hb b hb').2, hs⟩, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨by omega, hjk⟩
        · exact ⟨(hb x hx).1, (hb x hx).2.trans hjk⟩
      · simp only [List.sum_cons, hsum]
        omega

theorem eq_nil_of_valid_zero {k : ℕ} {l : List ℕ} (h : Valid k 0 l) : l = [] := by
  rcases l with _ | ⟨x, t⟩
  · rfl
  · obtain ⟨_, hb, hsum⟩ := h
    have := (hb x (List.mem_cons_self)).1
    simp only [List.sum_cons] at hsum
    omega

theorem mem_gen_of_valid : ∀ (f k n : ℕ) (l : List ℕ), Valid k n l → n ≤ f → l ∈ gen f k n
  | 0, k, n, l, h, hf => by
    have hn : n = 0 := by omega
    subst hn
    rw [eq_nil_of_valid_zero h]
    simp [gen]
  | f + 1, k, n, l, h, hf => by
    rcases l with _ | ⟨x, t⟩
    · obtain ⟨_, _, hsum⟩ := h
      simp only [List.sum_nil] at hsum
      subst hsum
      simp [gen]
    · obtain ⟨hs, hb, hsum⟩ := h
      obtain ⟨hxt, ht⟩ := List.sorted_cons.1 hs
      have hx := hb x (List.mem_cons_self)
      simp only [List.sum_cons] at hsum
      have hn : n ≠ 0 := by omega
      simp only [gen, hn, if_false, List.mem_flatMap, List.mem_range'_1, List.mem_map]
      refine ⟨x, ⟨hx.1, by omega⟩, t, ?_, rfl⟩
      refine mem_gen_of_valid f x (n - x) t ⟨ht, ?_, by omega⟩ (by omega)
      intro y hy
      exact ⟨(hb y (List.mem_cons_of_mem _ hy)).1, hxt y hy⟩

theorem nodup_gen : ∀ (f k n : ℕ), (gen f k n).Nodup
  | 0, k, n => by
    by_cases hn : n = 0 <;> simp [gen, hn]
  | f + 1, k, n => by
    by_cases hn : n = 0
    · simp [gen, hn]
    · simp only [gen, hn, if_false]
      rw [List.nodup_flatMap]
      refine ⟨fun j _ => (nodup_gen f j (n - j)).map (List.cons_injective), ?_⟩
      refine (List.nodup_range' (s := 1) (n := min k n)).imp ?_
      intro a b hab l hla hlb
      simp only [List.mem_map] at hla hlb
      obtain ⟨_, _, rfl⟩ := hla
      obtain ⟨_, _, h⟩ := hlb
      exact hab (List.cons.inj h).1.symm

/-! ### From lists to `Nat.Partition` -/

/-- Dyson's rank of a list of parts: its maximum minus its length. -/
def lrank (l : List ℕ) : ℤ := (l.foldr max 0 : ℕ) - (l.length : ℤ)

theorem foldr_max_eq_sup (l : List ℕ) : l.foldr max 0 = (l : Multiset ℕ).sup := by
  rw [Multiset.sup_coe]
  rfl

/-- The partition with the given list of parts. -/
def toPartition {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos := fun hi => hpos _ hi
  parts_sum := by simpa using hsum

theorem rank_toPartition {n : ℕ} (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) :
    rank (toPartition l hpos hsum) = lrank l := by
  unfold rank lrank toPartition
  simp only [foldr_max_eq_sup, Multiset.coe_card]

/-- **Bridge theorem.** The size of a rank class equals the length of a filtered list. -/
theorem card_rankClass_eq (m n : ℕ) (a : ZMod m) :
    (rankClass m n a).card =
      ((gen n n n).filter fun l => decide (((lrank l : ℤ) : ZMod m) = a)).length := by
  set L := (gen n n n).filter fun l => decide (((lrank l : ℤ) : ZMod m) = a)
  have hL : L.Nodup := (nodup_gen n n n).filter _
  have hmem : ∀ l ∈ L, Valid n n l := fun l hl =>
    valid_of_mem_gen n n n l (List.mem_of_mem_filter hl)
  rw [← List.toFinset_card_of_nodup hL]
  symm
  refine Finset.card_bij
    (fun l hl => toPartition l (fun x hx => ((hmem l (List.mem_toFinset.1 hl)).2.1 x hx).1)
      (hmem l (List.mem_toFinset.1 hl)).2.2) ?_ ?_ ?_
  · intro l hl
    have hl' := List.mem_toFinset.1 hl
    simp only [rankClass, mem_filter, mem_univ, true_and, rank_toPartition]
    simpa [L] using (List.mem_filter.1 hl').2
  · intro l₁ hl₁ l₂ hl₂ h
    have h1 := hmem l₁ (List.mem_toFinset.1 hl₁)
    have h2 := hmem l₂ (List.mem_toFinset.1 hl₂)
    have hp : (l₁ : Multiset ℕ) = l₂ := congrArg Nat.Partition.parts h
    exact List.eq_of_perm_of_sorted (Multiset.coe_eq_coe.1 hp) h1.1 h2.1
  · intro p hp
    simp only [rankClass, mem_filter, mem_univ, true_and] at hp
    set l := p.parts.sort (· ≥ ·) with hl
    have hcoe : (l : Multiset ℕ) = p.parts := Multiset.sort_eq _ _
    have hpos : ∀ x ∈ l, 0 < x := fun x hx =>
      p.parts_pos (by rw [← hcoe]; exact Multiset.mem_coe.2 hx)
    have hle : ∀ x ∈ l, x ≤ n := fun x hx => by
      have hx' : x ∈ p.parts := by rw [← hcoe]; exact Multiset.mem_coe.2 hx
      calc x ≤ p.parts.sum := Multiset.le_sum_of_mem hx'
        _ = n := p.parts_sum
    have hsum : l.sum = n := by
      rw [← Multiset.sum_coe, hcoe, p.parts_sum]
    have hv : Valid n n l := ⟨Multiset.sort_sorted _ _, fun x hx => ⟨hpos x hx, hle x hx⟩, hsum⟩
    have hrank : lrank l = rank p := by
      have : toPartition l hpos hsum = p := Nat.Partition.ext hcoe
      rw [← rank_toPartition l hpos hsum, this]
    refine ⟨l, ?_, Nat.Partition.ext hcoe⟩
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨mem_gen_of_valid n n n l hv le_rfl, by simpa [hrank] using hp⟩

/-- The number of partitions of `n` equals the length of `gen n n n`. -/
theorem card_partition_eq (n : ℕ) : Fintype.card (Nat.Partition n) = (gen n n n).length := by
  have h := card_rankClass_eq 1 n 0
  have h1 : rankClass 1 n 0 = univ := by
    ext p
    simp [rankClass, Subsingleton.elim (((rank p : ℤ) : ZMod 1)) 0]
  have h2 : ((gen n n n).filter fun l => decide (((lrank l : ℤ) : ZMod 1) = 0)) = gen n n n := by
    rw [List.filter_eq_self]
    intro l _
    simp [Subsingleton.elim (((lrank l : ℤ) : ZMod 1)) 0]
  rw [h1, h2, Finset.card_univ] at h
  exact h

end OPAC001
