/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Same-size cycles for the `m = 7` starPerm residual at Durfee size 6

The proof of `SevenCycles.lean`, for the 4,906 cycles of `SixTable` (Durfee size 6, corner sizes
`7k + 5` only). The decoding lemmas and region points (`pt`, `rep`, …) are reused from
`SevenCycles.lean`.
-/
import OPAC001.SixTable
import OPAC001.SevenCycles

namespace OPAC001
namespace InertSeven
namespace Six

open Finset

/-! ### The table -/

theorem cycles_len {c : List ℕ} (hc : c ∈ cycles) : c.length = 7 := (cycFact c hc).1

theorem good_keys (x : ℕ) (hx : x ∈ keys) : GoodKey x := by
  obtain ⟨c, hc, hxc⟩ := List.mem_flatten.1 hx
  exact (cycFact c hc).2.1 x hxc

theorem nxt_of_zip {c : List ℕ} (hc : c ∈ cycles) {x y : ℕ} (h : (x, y) ∈ c.zip (c.rotate 1)) :
    nxt x = y := by
  have := ((cycFact c hc).2.2 _ h).2
  unfold nxt
  rw [show look (pairs.getD (x % 97) []) x = some y from this]
  rfl

theorem key_cycle {x : ℕ} (hx : x ∈ keys) :
    ∃ x0 x1 x2 x3 x4 x5 x6, [x0, x1, x2, x3, x4, x5, x6] ∈ cycles ∧
      x ∈ [x0, x1, x2, x3, x4, x5, x6] := by
  obtain ⟨c, hc, hxc⟩ := List.mem_flatten.1 hx
  have hl := cycles_len hc
  match c, hl, hc, hxc with
  | [x0, x1, x2, x3, x4, x5, x6], _, hc, hxc => exact ⟨x0, x1, x2, x3, x4, x5, x6, hc, hxc⟩

theorem zip7 (x0 x1 x2 x3 x4 x5 x6 : ℕ) :
    [x0, x1, x2, x3, x4, x5, x6].zip ([x0, x1, x2, x3, x4, x5, x6].rotate 1) =
      [(x0, x1), (x1, x2), (x2, x3), (x3, x4), (x4, x5), (x5, x6), (x6, x0)] := rfl

theorem cycle_nxt {x0 x1 x2 x3 x4 x5 x6 : ℕ} (hc : [x0, x1, x2, x3, x4, x5, x6] ∈ cycles) :
    nxt x0 = x1 ∧ nxt x1 = x2 ∧ nxt x2 = x3 ∧ nxt x3 = x4 ∧ nxt x4 = x5 ∧ nxt x5 = x6 ∧
      nxt x6 = x0 := by
  refine ⟨nxt_of_zip hc ?_, nxt_of_zip hc ?_, nxt_of_zip hc ?_, nxt_of_zip hc ?_,
    nxt_of_zip hc ?_, nxt_of_zip hc ?_, nxt_of_zip hc ?_⟩ <;> rw [zip7] <;> simp

theorem pair_zip {x : ℕ} (hx : x ∈ keys) :
    ∃ c ∈ cycles, (x, nxt x) ∈ c.zip (c.rotate 1) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, hc, hxc⟩ := key_cycle hx
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := cycle_nxt hc
  refine ⟨_, hc, ?_⟩
  rw [zip7]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc
  rcases hxc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3, h4, h5, h6]

theorem nxt_mem {x : ℕ} (hx : x ∈ keys) : nxt x ∈ keys := by
  obtain ⟨c, hc, h⟩ := pair_zip hx
  exact List.mem_flatten.2 ⟨c, hc, (List.mem_rotate).1 (List.of_mem_zip h).2⟩

theorem nxt_seven {x : ℕ} (hx : x ∈ keys) : nxt^[7] x = x := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, hc, hxc⟩ := key_cycle hx
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := cycle_nxt hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc
  rcases hxc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      h0, h1, h2, h3, h4, h5, h6]


/-- Every key is found in its hash bucket. -/
theorem look_of_key {x : ℕ} (hx : x ∈ keys) : look (pairs.getD (x % 97) []) x = some (nxt x) := by
  obtain ⟨c, hc, h⟩ := pair_zip hx
  exact ((cycFact c hc).2.2 _ h).2

/-- So a code missing from its bucket is not a key (a check of one bucket only). -/
theorem not_key_of_look {x : ℕ} (h : look (pairs.getD (x % 97) []) x = none) : x ∉ keys :=
  fun hx => by rw [look_of_key hx] at h; cases h

theorem good_pair {x : ℕ} (hx : x ∈ keys) : GoodPair x (nxt x) := by
  obtain ⟨c, hc, h⟩ := pair_zip hx
  exact ((cycFact c hc).2.2 _ h).1

/-- Membership in the Durfee-6 table. -/
def SameIn (l : List ℕ) : Prop :=
  durf l ≤ 9 ∧ Res7 (durf l) (armOf l) (legOf l) ∧ codeOf (durf l) (armOf l) (legOf l) ∈ keys

instance : DecidablePred SameIn := fun l => by unfold SameIn; infer_instance

/-- The same-size move on lists. -/
def sameMove (l : List ℕ) : List ℕ :=
  if SameIn l then
    dlist (durf l)
      (fun j => 7 * ((armOf l j + legOf l j) / 7) +
        decA (nxt (codeOf (durf l) (armOf l) (legOf l))) j)
      (decB (nxt (codeOf (durf l) (armOf l) (legOf l))))
  else l

theorem sameIn_pt {x : ℕ} {t : ℕ → ℕ} (hx : x ∈ keys) (ht : Supp (dig x 0) t)
    (hl : ∀ j, InertFive.Low (dig x 0) j → t j = 0) :
    SameIn (pt x t) ∧ sameMove (pt x t) = pt (nxt x) t := by
  obtain ⟨hd, hres, hcode⟩ := good_keys x hx
  have hA := supp_ptA ht
  have hB := supp_decB x
  have hcd : codeOf (dig x 0) (fun j => 7 * t j + decA x j) (decB x) = x := by
    rw [codeOf_add7, hcode]
  have hin : SameIn (pt x t) := by
    unfold SameIn pt
    rw [durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB, hcd]
    exact ⟨hd, (res7_region (decA x) (decB x) _ t rfl ht hl).2 hres, hx⟩
  refine ⟨hin, ?_⟩
  have hdn : dig (nxt x) 0 = dig x 0 := (good_pair hx).1
  unfold sameMove
  rw [if_pos hin]
  unfold pt
  rw [durf_dlist, armOf_dlist _ hA, legOf_dlist _ hB, hcd, hdn]
  congr 1
  funext j
  beta_reduce
  have := decAB_le x j
  omega

theorem sameMove_iter {x : ℕ} {t : ℕ → ℕ} (hx : x ∈ keys) (ht : Supp (dig x 0) t)
    (hl : ∀ j, InertFive.Low (dig x 0) j → t j = 0) :
    ∀ k, sameMove^[k] (pt x t) = pt (nxt^[k] x) t ∧ nxt^[k] x ∈ keys ∧
      dig (nxt^[k] x) 0 = dig x 0
  | 0 => ⟨rfl, hx, rfl⟩
  | k + 1 => by
    obtain ⟨e, hk, hd⟩ := sameMove_iter hx ht hl k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
    rw [← hd] at ht hl
    refine ⟨(sameIn_pt hk ht hl).2, nxt_mem hk, ?_⟩
    rw [(good_pair hk).1, hd]

/-! ### Every partition in the domain is a region point -/

theorem pt_of_sameIn {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x)
    (h : SameIn l) : ∃ x t, x ∈ keys ∧ Supp (dig x 0) t ∧
      (∀ j, InertFive.Low (dig x 0) j → t j = 0) ∧ l = pt x t := by
  obtain ⟨hd, hres, hk⟩ := h
  obtain ⟨h0, ha, hb⟩ := rep hd (armOf_supp l) (legOf_supp l) hres
  refine ⟨_, fun j => (armOf l j + legOf l j) / 7, hk, ?_, ?_, ?_⟩
  · intro i hi
    rw [h0] at hi
    simp [armOf_supp l i hi, legOf_supp l i hi]
  · rw [h0]; exact low_zero hres
  · conv_lhs => rw [← dlist_data hs hpos]
    unfold pt
    rw [h0, ← ha, ← hb]

/-! ### The move on lists -/

theorem sameMove_valid {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x) :
    (sameMove l).Sorted (· ≥ ·) ∧ (∀ x ∈ sameMove l, 0 < x) ∧ (sameMove l).sum = l.sum := by
  by_cases h : SameIn l
  · obtain ⟨x, t, hx, ht, hl, rfl⟩ := pt_of_sameIn hs hpos h
    rw [(sameIn_pt hx ht hl).2]
    refine ⟨dlist_sorted _ _ _, fun _ hm => dlist_pos hm, ?_⟩
    rw [sum_pt, sum_pt, (good_pair hx).1, (good_pair hx).2.1]
  · unfold sameMove; rw [if_neg h]; exact ⟨hs, hpos, rfl⟩

theorem sameMove_iterate_self {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x) :
    sameMove^[7] l = l := by
  by_cases h : SameIn l
  · obtain ⟨x, t, hx, ht, hl, rfl⟩ := pt_of_sameIn hs hpos h
    rw [(sameMove_iter hx ht hl 7).1, nxt_seven hx]
  · have : sameMove l = l := by unfold sameMove; rw [if_neg h]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, this]

theorem sameIn_sameMove {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x)
    (h : SameIn l) : SameIn (sameMove l) := by
  obtain ⟨x, t, hx, ht, hl, rfl⟩ := pt_of_sameIn hs hpos h
  rw [(sameIn_pt hx ht hl).2]
  have hdn : dig (nxt x) 0 = dig x 0 := (good_pair hx).1
  rw [← hdn] at ht hl
  exact (sameIn_pt (nxt_mem hx) ht hl).1

theorem lrank_sameMove {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x)
    (h : SameIn l) : ((lrank (sameMove l) : ℤ) : ZMod 7) = ((lrank l : ℤ) : ZMod 7) + 1 := by
  obtain ⟨x, t, hx, ht, hl, rfl⟩ := pt_of_sameIn hs hpos h
  rw [(sameIn_pt hx ht hl).2, lrank_pt, lrank_pt, (good_pair hx).1]
  have h7 := (good_pair hx).2.2
  have key : RK (nxt x) = RK x + 1 + 7 * ((RK (nxt x) - RK x) / 7) := by
    have := Int.emod_add_ediv (RK (nxt x) - RK x) 7; omega
  rw [key]
  push_cast
  have : (7 : ZMod 7) = 0 := rfl
  rw [this]; ring

/-! ### The permutation of `Nat.Partition n` -/

def sameFun (n : ℕ) (p : Nat.Partition n) : Nat.Partition n :=
  toPartition (sameMove (sortedParts p))
    (sameMove_valid (sortedParts_sorted p) (sortedParts_pos p)).2.1
    (by rw [(sameMove_valid (sortedParts_sorted p) (sortedParts_pos p)).2.2, sortedParts_sum])

theorem sortedParts_sameFun {n : ℕ} (p : Nat.Partition n) :
    sortedParts (sameFun n p) = sameMove (sortedParts p) :=
  sortedParts_toPartition (sameMove_valid (sortedParts_sorted p) (sortedParts_pos p)).1 _ _

theorem sortedParts_sameFun_iterate {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    sortedParts ((sameFun n)^[j] p) = sameMove^[j] (sortedParts p) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      sortedParts_sameFun, ih]

theorem sameFun_iterate_self {n : ℕ} (p : Nat.Partition n) : (sameFun n)^[7] p = p := by
  apply Nat.Partition.ext
  rw [← coe_sortedParts, sortedParts_sameFun_iterate,
    sameMove_iterate_self (sortedParts_sorted p) (sortedParts_pos p), coe_sortedParts]

/-- **The Durfee-6 same-size permutation for `m = 7`** on the partitions of `n`. -/
def samePerm (n : ℕ) : Equiv.Perm (Nat.Partition n) where
  toFun := sameFun n
  invFun := (sameFun n)^[6]
  left_inv p := by
    show (sameFun n)^[6] (sameFun n p) = p
    exact (Function.iterate_succ_apply (sameFun n) 6 p).symm.trans (sameFun_iterate_self p)
  right_inv p := by
    show sameFun n ((sameFun n)^[6] p) = p
    exact (Function.iterate_succ_apply' (sameFun n) 6 p).symm.trans (sameFun_iterate_self p)

/-- The partitions the same-size permutation moves. -/
def SameDom {n : ℕ} (p : Nat.Partition n) : Prop := SameIn (sortedParts p)

instance {n : ℕ} : DecidablePred (SameDom (n := n)) := fun p =>
  inferInstanceAs (Decidable (SameIn (sortedParts p)))

theorem samePerm_of_not {n : ℕ} {p : Nat.Partition n} (h : ¬ SameDom p) : samePerm n p = p := by
  show sameFun n p = p
  apply Nat.Partition.ext
  rw [← coe_sortedParts, sortedParts_sameFun]
  unfold sameMove; rw [if_neg (show ¬ SameIn (sortedParts p) from h), coe_sortedParts]

theorem sameDom_iff {n : ℕ} (p : Nat.Partition n) : SameDom p ↔ SameDom (samePerm n p) := by
  constructor
  · intro h
    show SameIn (sortedParts (sameFun n p))
    rw [sortedParts_sameFun]
    exact sameIn_sameMove (sortedParts_sorted p) (sortedParts_pos p) h
  · intro h
    by_contra hp
    rw [samePerm_of_not hp] at h
    exact hp h

theorem rank_samePerm {n : ℕ} {p : Nat.Partition n} (h : SameDom p) :
    ((rank (samePerm n p) : ℤ) : ZMod 7) = ((rank p : ℤ) : ZMod 7) + 1 := by
  show ((rank (sameFun n p) : ℤ) : ZMod 7) = _
  rw [rank_eq_lrank, rank_eq_lrank, sortedParts_sameFun]
  exact lrank_sameMove (sortedParts_sorted p) (sortedParts_pos p) h

theorem samePerm_pow (n : ℕ) : samePerm n ^ 7 = 1 := by
  refine Equiv.ext fun p => ?_
  rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
  exact sameFun_iterate_self p

/-- The Durfee-6 same-size cycles as a `RankPermM 7`. -/
def sameRP (n : ℕ) : RankPermM 7 n where
  perm := samePerm n
  dom := SameDom
  decDom := inferInstance
  rank_up := fun _ h => rank_samePerm h
  dom_iff := sameDom_iff
  fix := fun _ h => samePerm_of_not h
  pow := samePerm_pow n

/-- **Disjoint from `starPerm` (`m = 7`).** -/
theorem not_sd7_of_sameDom {n : ℕ} {p : Nat.Partition n} (h : SameDom p) : ¬ SD7 p :=
  (not_sd7_iff p (dlist_data (sortedParts_sorted p) (sortedParts_pos p)).symm (armOf_supp _)
    (legOf_supp _)).2 h.2.1

end Six
end InertSeven
end OPAC001
