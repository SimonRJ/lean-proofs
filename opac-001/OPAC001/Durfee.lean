/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Durfee data

A weakly decreasing list of positive integers (a partition) is described by its Durfee
square side `d` and two multiplicity functions:

* `a i` is the number of columns of height `i + 1` to the right of the square (the arm);
* `b i` is the number of rows of length `i + 1` below the square (the leg).

Rows `0, …, d - 1` are `d + ∑_{i ≥ j} a i`; the remaining rows list the leg. This file
builds the list from the data (`dlist`), computes its sum, length and largest part, and
recovers the data from any partition (`durf`, `armOf`, `legOf`), proving both round trips.
-/
import OPAC001.Enumerate
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.GetD
import Mathlib.Order.Interval.Finset.Nat

namespace OPAC001

open Finset

/-- Row `j` (0-based) of the top `d` rows. -/
def topRow (d : ℕ) (a : ℕ → ℕ) (j : ℕ) : ℕ := d + ∑ i ∈ Ico j d, a i

/-- The top `d` rows. -/
def topList (d : ℕ) (a : ℕ → ℕ) : List ℕ := (List.range d).map (topRow d a)

/-- The leg: `b i` rows of length `i + 1`, longest first. -/
def legList (d : ℕ) (b : ℕ → ℕ) : List ℕ :=
  (List.range d).reverse.flatMap fun i => List.replicate (b i) (i + 1)

/-- The partition with Durfee data `(d, a, b)`. -/
def dlist (d : ℕ) (a b : ℕ → ℕ) : List ℕ := topList d a ++ legList d b

/-! ### Basic facts about `dlist` -/

theorem topRow_antitone (d : ℕ) (a : ℕ → ℕ) {j k : ℕ} (h : j ≤ k) :
    topRow d a k ≤ topRow d a j := by
  unfold topRow
  have : Ico k d ⊆ Ico j d := Finset.Ico_subset_Ico_left h
  have := Finset.sum_le_sum_of_subset (f := a) this
  omega

theorem le_topRow (d : ℕ) (a : ℕ → ℕ) (j : ℕ) : d ≤ topRow d a j := by
  unfold topRow; omega

theorem mem_legList {d : ℕ} {b : ℕ → ℕ} {x : ℕ} (h : x ∈ legList d b) : 1 ≤ x ∧ x ≤ d := by
  simp only [legList, List.mem_flatMap, List.mem_reverse, List.mem_range,
    List.mem_replicate] at h
  obtain ⟨i, hi, -, rfl⟩ := h
  omega

theorem legList_sorted (d : ℕ) (b : ℕ → ℕ) : (legList d b).Sorted (· ≥ ·) := by
  induction d with
  | zero => simp [legList]
  | succ d ih =>
    have : legList (d + 1) b = List.replicate (b d) (d + 1) ++ legList d b := by
      simp [legList, List.range_succ, List.reverse_append]
    rw [this, List.Sorted, List.pairwise_append]
    refine ⟨?_, ih, ?_⟩
    · exact List.pairwise_replicate.2 (Or.inr le_rfl)
    · intro x hx y hy
      rw [List.eq_of_mem_replicate hx]
      exact le_trans (mem_legList hy).2 (Nat.le_succ d)

theorem topList_sorted (d : ℕ) (a : ℕ → ℕ) : (topList d a).Sorted (· ≥ ·) := by
  unfold topList
  rw [List.Sorted, List.pairwise_map]
  exact (List.pairwise_lt_range (n := d)).imp fun h => topRow_antitone d a h.le

theorem dlist_sorted (d : ℕ) (a b : ℕ → ℕ) : (dlist d a b).Sorted (· ≥ ·) := by
  unfold dlist
  rw [List.Sorted, List.pairwise_append]
  refine ⟨topList_sorted d a, legList_sorted d b, ?_⟩
  intro x hx y hy
  simp only [topList, List.mem_map] at hx
  obtain ⟨j, -, rfl⟩ := hx
  exact le_trans (mem_legList hy).2 (le_topRow d a j)

theorem dlist_pos {d : ℕ} {a b : ℕ → ℕ} {x : ℕ} (h : x ∈ dlist d a b) : 0 < x := by
  unfold dlist at h
  rcases List.mem_append.1 h with h | h
  · simp only [topList, List.mem_map, List.mem_range] at h
    obtain ⟨j, hj, rfl⟩ := h
    have := le_topRow d a j
    omega
  · exact (mem_legList h).1

theorem legList_sum (d : ℕ) (b : ℕ → ℕ) :
    (legList d b).sum = ∑ i ∈ range d, (i + 1) * b i := by
  induction d with
  | zero => simp [legList]
  | succ d ih =>
    have : legList (d + 1) b = List.replicate (b d) (d + 1) ++ legList d b := by
      simp [legList, List.range_succ, List.reverse_append]
    rw [this, List.sum_append, ih, Finset.sum_range_succ, List.sum_replicate, smul_eq_mul]
    ring

theorem legList_length (d : ℕ) (b : ℕ → ℕ) :
    (legList d b).length = ∑ i ∈ range d, b i := by
  induction d with
  | zero => simp [legList]
  | succ d ih =>
    have : legList (d + 1) b = List.replicate (b d) (d + 1) ++ legList d b := by
      simp [legList, List.range_succ, List.reverse_append]
    rw [this, List.length_append, ih, Finset.sum_range_succ, List.length_replicate]
    ring

theorem list_range_map_sum (f : ℕ → ℕ) (d : ℕ) :
    ((List.range d).map f).sum = ∑ j ∈ range d, f j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem topList_sum (d : ℕ) (a : ℕ → ℕ) :
    (topList d a).sum = d * d + ∑ i ∈ range d, (i + 1) * a i := by
  unfold topList topRow
  rw [list_range_map_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, Finset.range_eq_Ico, Finset.sum_Ico_Ico_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.sub_zero]

theorem topList_length (d : ℕ) (a : ℕ → ℕ) : (topList d a).length = d := by
  simp [topList]

theorem dlist_sum (d : ℕ) (a b : ℕ → ℕ) :
    (dlist d a b).sum = d * d + ∑ i ∈ range d, (i + 1) * (a i + b i) := by
  rw [dlist, List.sum_append, topList_sum, legList_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

theorem dlist_length (d : ℕ) (a b : ℕ → ℕ) :
    (dlist d a b).length = d + ∑ i ∈ range d, b i := by
  rw [dlist, List.length_append, topList_length, legList_length]

/-- For a weakly decreasing list, `foldr max 0` is the first entry. -/
theorem foldr_max_of_sorted : ∀ {l : List ℕ}, l.Sorted (· ≥ ·) → l.foldr max 0 = l.headD 0
  | [], _ => rfl
  | x :: t, h => by
    obtain ⟨hx, ht⟩ := List.sorted_cons.1 h
    rw [List.foldr_cons, foldr_max_of_sorted ht]
    simp only [List.headD_cons]
    rcases t with _ | ⟨y, t⟩
    · simp
    · simp only [List.headD_cons]
      exact max_eq_left (hx y (List.mem_cons_self))

theorem dlist_head {d : ℕ} (hd : 1 ≤ d) (a b : ℕ → ℕ) :
    (dlist d a b).headD 0 = d + ∑ i ∈ range d, a i := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [dlist, topList, List.range_succ_eq_map, List.map_cons, List.cons_append, List.headD_cons,
    topRow, Finset.range_eq_Ico]

/-- Dyson's rank of `dlist d a b` is `∑ a - ∑ b`. -/
theorem lrank_dlist (d : ℕ) (a b : ℕ → ℕ) :
    lrank (dlist d a b) = (∑ i ∈ range d, a i : ℕ) - (∑ i ∈ range d, b i : ℕ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [lrank, dlist, topList, legList]
  · rw [lrank, foldr_max_of_sorted (dlist_sorted d a b), dlist_head hd, dlist_length]
    push_cast; ring

/-! ### Recovering the data -/

/-- The Durfee size of a weakly decreasing list: the largest `j` with `l[j-1] ≥ j`. -/
def durf (l : List ℕ) : ℕ := Nat.findGreatest (fun j => j ≤ l.getD (j - 1) 0) l.length

/-- Arm multiplicities read off from a list with Durfee size `durf l`. -/
def armOf (l : List ℕ) (i : ℕ) : ℕ :=
  if i + 1 < durf l then l.getD i 0 - l.getD (i + 1) 0
  else if i + 1 = durf l then l.getD i 0 - durf l else 0

/-- Leg multiplicities: how many rows below the square have length `i + 1`. -/
def legOf (l : List ℕ) (i : ℕ) : ℕ :=
  if i < durf l then (l.drop (durf l)).count (i + 1) else 0

/-! ### Round trip: data → list → data -/

theorem legList_succ (d : ℕ) (b : ℕ → ℕ) :
    legList (d + 1) b = List.replicate (b d) (d + 1) ++ legList d b := by
  simp [legList, List.range_succ, List.reverse_append]

theorem count_legList (d : ℕ) (b : ℕ → ℕ) (x : ℕ) :
    (legList d b).count x = if 1 ≤ x ∧ x ≤ d then b (x - 1) else 0 := by
  induction d with
  | zero =>
    simp only [legList, List.range_zero, List.reverse_nil, List.flatMap_nil, List.count_nil]
    split_ifs <;> omega
  | succ d ih =>
    rw [legList_succ, List.count_append, ih, List.count_replicate]
    by_cases hx : x = d + 1
    · subst hx; simp
    · have h1 : ((d + 1) == x) = false := by simpa using Ne.symm hx
      simp only [h1, Bool.false_eq_true, if_false, zero_add]
      by_cases h2 : 1 ≤ x ∧ x ≤ d
      · rw [if_pos h2, if_pos ⟨h2.1, by omega⟩]
      · rw [if_neg h2, if_neg (by omega)]

theorem dlist_getD_top {d : ℕ} (a b : ℕ → ℕ) {j : ℕ} (hj : j < d) :
    (dlist d a b).getD j 0 = topRow d a j := by
  rw [dlist, List.getD_append _ _ _ _ (by rw [topList_length]; exact hj)]
  simp [topList, hj]

theorem dlist_getD_leg {d : ℕ} (a b : ℕ → ℕ) {j : ℕ} (hj : d ≤ j) :
    (dlist d a b).getD j 0 = (legList d b).getD (j - d) 0 := by
  rw [dlist, List.getD_append_right _ _ _ _ (by rw [topList_length]; exact hj), topList_length]

theorem legList_getD_le (d : ℕ) (b : ℕ → ℕ) (k : ℕ) : (legList d b).getD k 0 ≤ d := by
  rcases Nat.lt_or_ge k (legList d b).length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk]
    exact (mem_legList (List.getElem_mem hk)).2
  · rw [List.getD_eq_default _ _ hk]; exact Nat.zero_le _

theorem durf_dlist (d : ℕ) (a b : ℕ → ℕ) : durf (dlist d a b) = d := by
  unfold durf
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [dlist_length]; omega
  · intro hd
    rw [dlist_getD_top a b (by omega)]
    exact le_topRow d a _
  · intro k hk _ hP
    rw [dlist_getD_leg a b (by omega)] at hP
    have := legList_getD_le d b (k - 1 - d)
    omega

/-- Data supported on `[0, d)`. -/
def Supp (d : ℕ) (f : ℕ → ℕ) : Prop := ∀ i, d ≤ i → f i = 0

theorem legOf_dlist {d : ℕ} (a : ℕ → ℕ) {b : ℕ → ℕ} (hb : Supp d b) :
    legOf (dlist d a b) = b := by
  funext i
  unfold legOf
  rw [durf_dlist]
  split_ifs with hi
  · rw [dlist, List.drop_left' (topList_length d a), count_legList]
    rw [if_pos (by omega)]
    simp
  · exact (hb i (by omega)).symm

theorem topRow_sub_succ (d : ℕ) (a : ℕ → ℕ) {i : ℕ} (hi : i < d) :
    topRow d a i = topRow d a (i + 1) + a i := by
  unfold topRow
  rw [Finset.sum_eq_sum_Ico_succ_bot hi]
  ring

theorem topRow_last (d : ℕ) (a : ℕ → ℕ) {i : ℕ} (hi : i + 1 = d) :
    topRow d a i = d + a i := by
  rw [topRow_sub_succ d a (by omega)]
  unfold topRow
  rw [show i + 1 = d from hi, Finset.Ico_self, Finset.sum_empty]
  ring

theorem armOf_dlist {d : ℕ} {a : ℕ → ℕ} (b : ℕ → ℕ) (ha : Supp d a) :
    armOf (dlist d a b) = a := by
  funext i
  unfold armOf
  rw [durf_dlist]
  split_ifs with h1 h2
  · rw [dlist_getD_top a b (by omega), dlist_getD_top a b h1, topRow_sub_succ d a (by omega)]
    omega
  · rw [dlist_getD_top a b (by omega), topRow_last d a h2]
    omega
  · exact (ha i (by omega)).symm

/-! ### Round trip: list → data → list -/

theorem armOf_supp (l : List ℕ) : Supp (durf l) (armOf l) := by
  intro i hi; unfold armOf; rw [if_neg (by omega), if_neg (by omega)]

theorem legOf_supp (l : List ℕ) : Supp (durf l) (legOf l) := by
  intro i hi; unfold legOf; rw [if_neg (by omega)]

theorem getD_antitone {l : List ℕ} (hs : l.Sorted (· ≥ ·)) {i j : ℕ} (hij : i ≤ j) :
    l.getD j 0 ≤ l.getD i 0 := by
  rcases Nat.lt_or_ge j l.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (lt_of_le_of_lt hij hj)]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.1 hs i j _ _ hlt
  · rw [List.getD_eq_default _ _ hj]; exact Nat.zero_le _

theorem durf_le_length (l : List ℕ) : durf l ≤ l.length := Nat.findGreatest_le _

theorem le_getD_of_lt_durf {l : List ℕ} (hs : l.Sorted (· ≥ ·)) {j : ℕ} (hj : j < durf l) :
    durf l ≤ l.getD j 0 := by
  have hP : durf l ≤ l.getD (durf l - 1) 0 :=
    Nat.findGreatest_of_ne_zero (P := fun j => j ≤ l.getD (j - 1) 0) rfl (by omega)
  exact hP.trans (getD_antitone hs (by omega))

theorem getD_le_of_durf_le {l : List ℕ} (hs : l.Sorted (· ≥ ·)) {k : ℕ} (hk : durf l ≤ k) :
    l.getD k 0 ≤ durf l := by
  rcases Nat.lt_or_ge (durf l) l.length with hlt | hge
  · have hnot : ¬ (durf l + 1 ≤ l.getD (durf l + 1 - 1) 0) :=
      Nat.findGreatest_is_greatest (P := fun j => j ≤ l.getD (j - 1) 0) (Nat.lt_succ_self _)
        (by omega)
    simp only [Nat.add_sub_cancel] at hnot
    exact (getD_antitone hs hk).trans (by omega)
  · have : l.length ≤ k := le_trans hge hk
    rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

theorem topList_armOf {l : List ℕ} (hs : l.Sorted (· ≥ ·)) :
    topList (durf l) (armOf l) = l.take (durf l) := by
  set d := durf l with hd
  have key : ∀ m j, j + m + 1 = d → topRow d (armOf l) j = l.getD j 0 := by
    intro m
    induction m with
    | zero =>
      intro j hj
      rw [topRow_last d _ (by omega)]
      unfold armOf
      rw [← hd, if_neg (by omega), if_pos (by omega)]
      have := le_getD_of_lt_durf hs (j := j) (by omega)
      omega
    | succ m ih =>
      intro j hj
      rw [topRow_sub_succ d _ (by omega), ih (j + 1) (by omega)]
      unfold armOf
      rw [← hd, if_pos (by omega)]
      have h1 := getD_antitone hs (show j ≤ j + 1 by omega)
      omega
  apply List.ext_getElem
  · simp only [topList, List.length_map, List.length_range, List.length_take]
    exact (Nat.min_eq_left (durf_le_length l)).symm
  · intro j h1 h2
    simp only [topList, List.getElem_map, List.getElem_range, List.getElem_take]
    have hj : j < d := by simpa [topList] using h1
    rw [key (d - 1 - j) j (by omega), List.getD_eq_getElem]

theorem legList_legOf {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x) :
    legList (durf l) (legOf l) = l.drop (durf l) := by
  set d := durf l with hd
  have hmem : ∀ y ∈ l.drop d, 1 ≤ y ∧ y ≤ d := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    rw [List.getElem_drop]
    refine ⟨hpos _ (List.getElem_mem _), ?_⟩
    have := getD_le_of_durf_le hs (k := d + k) (by omega)
    rwa [List.getD_eq_getElem] at this
  apply List.eq_of_perm_of_sorted (r := (· ≥ ·)) _ (legList_sorted d _) (hs.sublist (List.drop_sublist _ _))
  rw [List.perm_iff_count]
  intro x
  rw [count_legList]
  split_ifs with hx
  · unfold legOf; rw [← hd, if_pos (by omega), Nat.sub_add_cancel hx.1]
  · symm
    rw [List.count_eq_zero]
    intro hx'
    exact hx ⟨(hmem x hx').1, (hmem x hx').2⟩

/-- **Round trip.** Every partition (weakly decreasing positive list) is `dlist` of its data. -/
theorem dlist_data {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x) :
    dlist (durf l) (armOf l) (legOf l) = l := by
  rw [dlist, topList_armOf hs, legList_legOf hs hpos, List.take_append_drop]

end OPAC001
