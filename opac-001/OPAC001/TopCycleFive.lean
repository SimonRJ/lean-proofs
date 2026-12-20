/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# The top cycle for `m = 5`: a first rank cycle between Durfee sizes

For `n = 5k + 4`, the four "top" hooks `(n), (n−1, 1), (n−2, 1, 1), (n−3, 1, 1, 1)` have ranks
`3, 1, 4, 2` modulo 5. Their partner is `(n/2, n/2)` when `n` is even (Durfee size 2) and
`((n−3)/2, (n−3)/2, 3)` when `n` is odd (Durfee size 3); its rank is `0` modulo 5. None of the five
is moved by `starPerm`, and together they form an explicit rank 5-cycle between Durfee sizes.
This is the carry `S₂ = −x/(1−x²)` of `research/RESEARCH.md`, section 15, made explicit.
-/
import OPAC001.GlaisherStarFive
import Mathlib.GroupTheory.Perm.List

namespace OPAC001

open Finset

/-- Arm data of the hook `(n − j, 1^j)` (Durfee size 1). -/
def hookA (n j : ℕ) : ℕ → ℕ := fun i => if i = 0 then n - 1 - j else 0
/-- Leg data of the hook `(n − j, 1^j)`. -/
def hookB (j : ℕ) : ℕ → ℕ := fun i => if i = 0 then j else 0
/-- Arm data with `N` columns of height 2 and nothing else. -/
def twoA (N : ℕ) : ℕ → ℕ := fun i => if i = 1 then N else 0
def zeroF : ℕ → ℕ := fun _ => 0

/-- Durfee size, arm and leg data of the partner. -/
def partD (k : ℕ) : ℕ := if k % 2 = 0 then 2 else 3
def partA (k : ℕ) : ℕ → ℕ := twoA (5 * (k / 2))

theorem supp_hookA (n j : ℕ) : Supp 1 (hookA n j) := fun i hi => by
  simp only [hookA, if_neg (show i ≠ 0 by omega)]
theorem supp_hookB (j : ℕ) : Supp 1 (hookB j) := fun i hi => by
  simp only [hookB, if_neg (show i ≠ 0 by omega)]
theorem supp_partA (k : ℕ) : Supp (partD k) (partA k) := fun i hi => by
  unfold partD at hi; unfold partA twoA
  rw [if_neg (by split_ifs at hi <;> omega)]
theorem supp_zeroF (d : ℕ) : Supp d zeroF := fun _ _ => rfl

theorem hookA_zero (n j : ℕ) : hookA n j 0 = n - 1 - j := by simp [hookA]
theorem hookB_zero (j : ℕ) : hookB j 0 = j := by simp [hookB]

theorem sum_hook (k j : ℕ) (hj : j ≤ 3) :
    (dlist 1 (hookA (5 * k + 4) j) (hookB j)).sum = 5 * k + 4 := by
  rw [dlist_sum, Finset.sum_range_one, hookA_zero, hookB_zero]; omega

theorem sum_part (k : ℕ) : (dlist (partD k) (partA k) zeroF).sum = 5 * k + 4 := by
  rw [dlist_sum]
  unfold partD partA twoA zeroF
  split_ifs with h
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; omega
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num; omega

/-- The partition with Durfee data `(d, a, b)`, as a partition of `n`. -/
def ofData {n d : ℕ} (a b : ℕ → ℕ) (h : (dlist d a b).sum = n) : Nat.Partition n :=
  toPartition (dlist d a b) (fun _ hx => dlist_pos hx) h

theorem sortedParts_ofData {n d : ℕ} {a b : ℕ → ℕ} (h : (dlist d a b).sum = n) :
    sortedParts (ofData a b h) = dlist d a b :=
  sortedParts_toPartition (dlist_sorted d a b) _ _

/-- The hook `(n − j, 1^j)` of `n = 5k + 4`. -/
def hookP (k j : ℕ) (hj : j ≤ 3) : Nat.Partition (5 * k + 4) :=
  ofData (hookA (5 * k + 4) j) (hookB j) (sum_hook k j hj)

/-- The partner of the top hooks. -/
def partP (k : ℕ) : Nat.Partition (5 * k + 4) := ofData (partA k) zeroF (sum_part k)

/-! ### Ranks -/

theorem rank_ofData {n d : ℕ} {a b : ℕ → ℕ} (h : (dlist d a b).sum = n) :
    rank (ofData a b h) = (∑ i ∈ range d, a i : ℕ) - (∑ i ∈ range d, b i : ℕ) := by
  rw [rank_eq_lrank, sortedParts_ofData, lrank_dlist]

theorem rank_hookP (k j : ℕ) (hj : j ≤ 3) :
    ((rank (hookP k j hj) : ℤ) : ZMod 5) = ((3 - 2 * j : ℤ) : ZMod 5) := by
  unfold hookP
  rw [rank_ofData, Finset.sum_range_one, Finset.sum_range_one, hookA_zero, hookB_zero]
  rw [show ((5 * k + 4 - 1 - j : ℕ) : ℤ) - (j : ℤ) = (3 - 2 * j : ℤ) + 5 * k by omega]
  push_cast
  rw [show (5 : ZMod 5) = 0 from rfl]; ring

theorem sums_part (k : ℕ) : (∑ i ∈ range (partD k), partA k i) = 5 * (k / 2) ∧
    (∑ i ∈ range (partD k), zeroF i) = 0 := by
  unfold partD partA twoA zeroF
  split_ifs with h
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num

theorem rank_partP (k : ℕ) : ((rank (partP k) : ℤ) : ZMod 5) = 0 := by
  unfold partP
  rw [rank_ofData, (sums_part k).1, (sums_part k).2]
  push_cast
  rw [show (5 : ZMod 5) = 0 from rfl]; ring

/-! ### None of the five is moved by `starPerm` -/

theorem scan_total_le (r c : ℕ → ℕ) : ∀ i, (∀ j < i, c j ≤ r j) →
    (scan r c i).1 + (scan r c i).2 ≤ ∑ j ∈ range i, r j
  | 0, _ => by simp [scan]
  | i + 1, h => by
    have ih := scan_total_le r c i (fun j hj => h j (by omega))
    have hi := h i (by omega)
    rw [scan_succ, Finset.sum_range_succ]
    simp only [sstep]
    omega

theorem not_crystalAtO_of_small {m d : ℕ} {a b : ℕ → ℕ} (O : DOrder)
    (hnb : ∀ j < d, ¬ InBlock m (a j + b j) (a j))
    (hsmall : ∑ j ∈ range d, rrO O m d a b j + 1 < m) : ¬ CrystalAtO O m d a b := by
  rintro ⟨-, h⟩
  have := scan_total_le (rrO O m d a b) (ccO O m d a b) d (ccO_le_rrO O hnb)
  unfold InBlock at h
  unfold sigO at h
  have h0 : ((scan (rrO O m d a b) (ccO O m d a b) d).1 +
      (scan (rrO O m d a b) (ccO O m d a b) d).2 + 1) / m = 0 := Nat.div_eq_of_lt (by omega)
  rw [h0] at h; omega

theorem rrO_le {m d : ℕ} {a b : ℕ → ℕ} (O : DOrder) {R : ℕ} (hR : ∀ i < d, rr m a b i ≤ R)
    {j : ℕ} (hj : j < d) : rrO O m d a b j ≤ R := hR _ (O.σ_lt hj)

theorem star_fixed_of {k : ℕ} (p : Nat.Partition (5 * k + 4))
    (h : ¬ StarDomain sTable52 sTable53 starOrder p) :
    starPerm sTable52 sTable53 starOrder starOrder_adj2 starOrder_adj3 (by norm_num) _ p = p :=
  star_of_not _ _ _ _ _ _ h

theorem hookP_fixed (k j : ℕ) (hj : j ≤ 3) : ¬ StarDomain sTable52 sTable53 starOrder (hookP k j hj) := by
  unfold StarDomain BlockDomain GDomainS CrystalDomainO hookP
  rw [sortedParts_ofData, durf_dlist, armOf_dlist _ (supp_hookA _ _), legOf_dlist _ (supp_hookB _)]
  have hnb : ∀ i < 1, ¬ InBlock 5 (hookA (5 * k + 4) j i + hookB j i) (hookA (5 * k + 4) j i) := by
    intro i hi
    have : i = 0 := by omega
    subst this; unfold InBlock; rw [hookA_zero, hookB_zero]; omega
  refine not_or.2 ⟨fun ⟨i, hi, hb⟩ => hnb i hi hb, not_or.2 ⟨?_, not_or.2 ⟨?_, ?_⟩⟩⟩
  · rintro ⟨-, -, p, hp, -⟩; have : cand2 1 p := hp; unfold cand2 at this; omega
  · rintro ⟨-, -, p, hp, -⟩; have : cand3 1 p := hp; unfold cand3 at this; omega
  · rintro ⟨hc, -⟩
    refine not_crystalAtO_of_small starOrder hnb ?_ hc
    have h0 : rrO starOrder 5 1 (hookA (5 * k + 4) j) (hookB j) 0 ≤ 3 :=
      rrO_le starOrder (fun i hi => by
        have : i = 0 := by omega
        subst this; rw [rr_apply]; unfold base; rw [hookA_zero, hookB_zero]; omega) (by omega)
    simp only [Finset.range_one, Finset.sum_singleton]; omega

theorem partP_fixed (k : ℕ) : ¬ StarDomain sTable52 sTable53 starOrder (partP k) := by
  unfold StarDomain BlockDomain GDomainS CrystalDomainO partP
  rw [sortedParts_ofData, durf_dlist, armOf_dlist _ (supp_partA _), legOf_dlist _ (supp_zeroF _)]
  have hs : ∀ i, partA k i + zeroF i = if i = 1 then 5 * (k / 2) else 0 := fun i => by
    unfold partA twoA zeroF; split_ifs <;> simp
  have hnb : ∀ i < partD k, ¬ InBlock 5 (partA k i + zeroF i) (partA k i) := by
    intro i hi
    unfold InBlock; rw [hs i]
    have ea : partA k i = if i = 1 then 5 * (k / 2) else 0 := by unfold partA twoA; rfl
    rw [ea]
    split_ifs <;> omega
  have hd : partD k = 2 ∨ partD k = 3 := by unfold partD; split_ifs <;> simp
  have hM : gMs 5 2 (sz (partA k) zeroF) 0 = 0 := by
    unfold gMs; simp only [sz]; rw [hs, hs]; unfold pq; simp
  have hE : gE0 5 2 (partA k) zeroF 0 = (0, 0, 0) := by
    unfold gE0; simp only [sz]; rw [hs, hs]; unfold pq partA twoA
    norm_num
  have hCM : ¬ sTable52.CM 0 (0, 0, 0) := by decide
  refine not_or.2 ⟨fun ⟨i, hi, hb⟩ => hnb i hi hb, not_or.2 ⟨?_, not_or.2 ⟨?_, ?_⟩⟩⟩
  · rintro ⟨-, -, p, hp, hQ⟩
    have hp' : cand2 (partD k) p := hp
    have : p = 0 := by unfold cand2 at hp'; rcases hd with h | h <;> rw [h] at hp' <;> omega
    subst this
    exact hCM (by have := hQ; simp only [layerS2] at this; rwa [hM, hE] at this)
  · rintro ⟨-, -, p, hp, -⟩
    have hp' : cand3 (partD k) p := hp
    unfold cand3 at hp'; rcases hd with h | h <;> rw [h] at hp' <;> omega
  · rintro ⟨hc, -⟩
    refine not_crystalAtO_of_small starOrder hnb ?_ hc
    have h0 : ∀ j < partD k, rrO starOrder 5 (partD k) (partA k) zeroF j ≤ 0 := fun j hj =>
      rrO_le starOrder (fun i _ => by
        rw [rr_apply]; have e := hs i; unfold base; rw [e]; split_ifs <;> omega) hj
    have : ∑ j ∈ range (partD k), rrO starOrder 5 (partD k) (partA k) zeroF j = 0 :=
      Finset.sum_eq_zero fun j hj => Nat.le_zero.1 (h0 j (Finset.mem_range.1 hj))
    omega

/-! ### The top 5-cycle -/

/-- The five, in the order of their ranks `0, 1, 2, 3, 4` modulo 5. -/
def topCycle (k : ℕ) : List (Nat.Partition (5 * k + 4)) :=
  [partP k, hookP k 1 (by norm_num), hookP k 3 (by norm_num), hookP k 0 (by norm_num),
    hookP k 2 (by norm_num)]

theorem topCycle_res (k : ℕ) (i : ℕ) (hi : i < (topCycle k).length) :
    ((rank (topCycle k)[i] : ℤ) : ZMod 5) = (i : ZMod 5) := by
  simp only [topCycle, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact rank_partP k
  · rw [show (topCycle k)[1] = hookP k 1 (by norm_num) from rfl, rank_hookP]; decide
  · rw [show (topCycle k)[2] = hookP k 3 (by norm_num) from rfl, rank_hookP]; decide
  · rw [show (topCycle k)[3] = hookP k 0 (by norm_num) from rfl, rank_hookP]; decide
  · rw [show (topCycle k)[4] = hookP k 2 (by norm_num) from rfl, rank_hookP]; decide

/-- Shape key: number of parts and largest part. -/
def shapeKey {n : ℕ} (p : Nat.Partition n) : ℕ × ℕ :=
  ((sortedParts p).length, (sortedParts p).headD 0)

theorem shapeKey_hookP (k j : ℕ) (hj : j ≤ 3) : shapeKey (hookP k j hj) = (1 + j, 5 * k + 4 - j) := by
  unfold shapeKey hookP
  rw [sortedParts_ofData, dlist_length, dlist_head (le_refl 1), Finset.sum_range_one,
    Finset.sum_range_one, hookA_zero, hookB_zero]
  ext <;> simp <;> omega

theorem shapeKey_partP (k : ℕ) : shapeKey (partP k) = (partD k, partD k + 5 * (k / 2)) := by
  unfold shapeKey partP
  have hd : 1 ≤ partD k := by unfold partD; split_ifs <;> norm_num
  rw [sortedParts_ofData, dlist_length, dlist_head hd, (sums_part k).1, (sums_part k).2]
  simp

theorem topCycle_nodup (k : ℕ) : (topCycle k).Nodup := by
  apply List.Nodup.of_map shapeKey
  simp only [topCycle, List.map_cons, List.map_nil, shapeKey_hookP, shapeKey_partP]
  have hd : partD k = 2 ∨ partD k = 3 := by unfold partD; split_ifs <;> simp
  have hodd : partD k = 3 → 1 ≤ k := by unfold partD; split_ifs with h <;> omega
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    List.nodup_nil, and_true, Prod.mk.injEq, not_or]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> rcases hd with h | h <;> (try rw [h]) <;>
    first | omega | (have := hodd h; omega) | simp

/-- **The top permutation**: a 5-cycle on the top list, the identity elsewhere. -/
def topPerm (k : ℕ) : Equiv.Perm (Nat.Partition (5 * k + 4)) := (topCycle k).formPerm

theorem topPerm_pow (k : ℕ) : topPerm k ^ 5 = 1 := by
  have := List.formPerm_pow_length_eq_one_of_nodup (l := topCycle k) (topCycle_nodup k)
  exact this

theorem rank_topPerm (k : ℕ) {p : Nat.Partition (5 * k + 4)} (hp : p ∈ topCycle k) :
    ((rank (topPerm k p) : ℤ) : ZMod 5) = ((rank p : ℤ) : ZMod 5) + 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  unfold topPerm
  rw [List.formPerm_apply_getElem _ (topCycle_nodup k), topCycle_res, topCycle_res]
  have h5 : (topCycle k).length = 5 := rfl
  rw [h5] at hi ⊢
  interval_cases i <;> decide

theorem topPerm_of_not (k : ℕ) {p : Nat.Partition (5 * k + 4)} (hp : p ∉ topCycle k) :
    topPerm k p = p := List.formPerm_apply_of_not_mem hp

theorem topPerm_mem (k : ℕ) {p : Nat.Partition (5 * k + 4)} (hp : p ∈ topCycle k) :
    topPerm k p ∈ topCycle k := List.formPerm_apply_mem_of_mem hp

theorem not_star_of_top (k : ℕ) {p : Nat.Partition (5 * k + 4)} (hp : p ∈ topCycle k) :
    ¬ StarDomain sTable52 sTable53 starOrder p := by
  simp only [topCycle, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact partP_fixed k
  all_goals exact hookP_fixed _ _ _

/-! ### `starPerm` and the top cycle together -/

theorem five_pos : 0 < 5 := by norm_num

/-- The `m = 5` rule on partitions of `5k + 4`. -/
def starPerm5 (k : ℕ) : Equiv.Perm (Nat.Partition (5 * k + 4)) :=
  starPerm sTable52 sTable53 starOrder starOrder_adj2 starOrder_adj3 five_pos (5 * k + 4)

/-- Where `starPerm` acts, for `m = 5`. -/
def SD5 {n : ℕ} (p : Nat.Partition n) : Prop := StarDomain sTable52 sTable53 starOrder p

instance {n : ℕ} : DecidablePred (SD5 (n := n)) := fun p =>
  inferInstanceAs (Decidable (StarDomain sTable52 sTable53 starOrder p))

theorem starPerm5_of_not (k : ℕ) {p : Nat.Partition (5 * k + 4)} (h : ¬ SD5 p) :
    starPerm5 k p = p :=
  star_of_not sTable52 sTable53 starOrder starOrder_adj2 starOrder_adj3 five_pos h

theorem sd5_iff (k : ℕ) (p : Nat.Partition (5 * k + 4)) : SD5 p ↔ SD5 (starPerm5 k p) :=
  starDomain_iff sTable52 sTable53 starOrder starOrder_adj2 starOrder_adj3 five_pos p

theorem rank_starPerm5 (k : ℕ) {p : Nat.Partition (5 * k + 4)} (h : SD5 p) :
    ((rank (starPerm5 k p) : ℤ) : ZMod 5) = ((rank p : ℤ) : ZMod 5) + 1 :=
  rank_starPerm sTable52 sTable53 starOrder starOrder_adj2 starOrder_adj3 (m := 5) ⟨2, rfl⟩ h

theorem starPerm5_pow (k : ℕ) : starPerm5 k ^ 5 = 1 :=
  starPerm_pow sTable52 sTable53 starOrder starOrder_adj2 starOrder_adj3 five_pos _

theorem not_sd5_of_top (k : ℕ) {p : Nat.Partition (5 * k + 4)} (hp : p ∈ topCycle k) :
    ¬ SD5 p := not_star_of_top k hp

/-- **`starPerm`, then the top cycle.** -/
def fullPerm5 (k : ℕ) : Equiv.Perm (Nat.Partition (5 * k + 4)) := (starPerm5 k).trans (topPerm k)

theorem fullPerm5_apply (k : ℕ) (p : Nat.Partition (5 * k + 4)) :
    fullPerm5 k p = topPerm k (starPerm5 k p) := by
  unfold fullPerm5; exact Equiv.trans_apply _ _ _

def FullDomain5 {k : ℕ} (p : Nat.Partition (5 * k + 4)) : Prop := SD5 p ∨ p ∈ topCycle k

instance {k : ℕ} : DecidablePred (FullDomain5 (k := k)) := fun p =>
  inferInstanceAs (Decidable (SD5 p ∨ p ∈ topCycle k))

theorem full5_of_star (k : ℕ) {p : Nat.Partition (5 * k + 4)} (h : SD5 p) :
    fullPerm5 k p = starPerm5 k p := by
  rw [fullPerm5_apply]
  exact topPerm_of_not k fun hm => not_sd5_of_top k hm ((sd5_iff k p).1 h)

theorem full5_of_top (k : ℕ) {p : Nat.Partition (5 * k + 4)} (h : p ∈ topCycle k) :
    fullPerm5 k p = topPerm k p := by
  rw [fullPerm5_apply, starPerm5_of_not k (not_sd5_of_top k h)]

theorem full5_of_not (k : ℕ) {p : Nat.Partition (5 * k + 4)} (h : ¬ FullDomain5 p) :
    fullPerm5 k p = p := by
  have h1 : ¬ SD5 p := fun hh => h (Or.inl hh)
  have h2 : p ∉ topCycle k := fun hh => h (Or.inr hh)
  rw [fullPerm5_apply, starPerm5_of_not k h1, topPerm_of_not k h2]

theorem fullDomain5_iff (k : ℕ) (p : Nat.Partition (5 * k + 4)) :
    FullDomain5 p ↔ FullDomain5 (fullPerm5 k p) := by
  constructor
  · rintro (h | h)
    · rw [full5_of_star k h]
      exact Or.inl ((sd5_iff k p).1 h)
    · rw [full5_of_top k h]; exact Or.inr (topPerm_mem k h)
  · intro h; by_contra hp; rw [full5_of_not k hp] at h; exact hp h

theorem rank_fullPerm5 (k : ℕ) {p : Nat.Partition (5 * k + 4)} (h : FullDomain5 p) :
    ((rank (fullPerm5 k p) : ℤ) : ZMod 5) = ((rank p : ℤ) : ZMod 5) + 1 := by
  rcases h with h | h
  · rw [full5_of_star k h]
    exact rank_starPerm5 k h
  · rw [full5_of_top k h]; exact rank_topPerm k h

theorem fullPerm5_pow (k : ℕ) : fullPerm5 k ^ 5 = 1 := by
  refine Equiv.ext fun p => ?_
  rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
  by_cases hs : SD5 p
  · rw [iterate_agree (f := starPerm5 k) (g := fullPerm5 k)
      (P := SD5) (fun x hx => full5_of_star k hx) (fun x hx => (sd5_iff k x).1 hx)
      hs 5, Equiv.Perm.iterate_eq_pow, starPerm5_pow, Equiv.Perm.one_apply]
  by_cases ht : p ∈ topCycle k
  · rw [iterate_agree (f := topPerm k) (g := fullPerm5 k) (P := fun x => x ∈ topCycle k)
      (fun x hx => full5_of_top k hx) (fun x hx => topPerm_mem k hx) ht 5,
      Equiv.Perm.iterate_eq_pow, topPerm_pow, Equiv.Perm.one_apply]
  · have hn : ¬ FullDomain5 p := by rintro (h | h) <;> contradiction
    have key : ∀ j, (fullPerm5 k)^[j] p = p := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, full5_of_not k hn]
    exact key 5

/-- **For `m = 5` and every `n = 5k + 4`:** the block rule, string pairing across Glaisher
groups, the reordered crystal rule and the top cycle between Durfee sizes together form an
explicit permutation of order 5 that raises Dyson's rank by 1 modulo 5 on the partitions they
move; those partitions are equidistributed. -/
theorem full_five_equidistributed (k : ℕ) (x y : ZMod 5) :
    (Finset.univ.filter fun p : {p : Nat.Partition (5 * k + 4) // FullDomain5 p} =>
        ((rank p.1 : ℤ) : ZMod 5) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition (5 * k + 4) // FullDomain5 p} =>
        ((rank p.1 : ℤ) : ZMod 5) = y).card := by
  let σ : Equiv.Perm {p : Nat.Partition (5 * k + 4) // FullDomain5 p} :=
    (fullPerm5 k).subtypePerm (fullDomain5_iff k)
  have hσ : ∀ q, ((rank (σ q).1 : ℤ) : ZMod 5) = ((rank q.1 : ℤ) : ZMod 5) + 1 := fun q => by
    simp only [σ, Equiv.Perm.subtypePerm_apply]
    exact rank_fullPerm5 k q.2
  have := card_fiber_eq_of_perm (fun p : {p : Nat.Partition (5 * k + 4) // FullDomain5 p} => ((rank p.1 : ℤ) : ZMod 5)) σ hσ x y
  exact this

end OPAC001
