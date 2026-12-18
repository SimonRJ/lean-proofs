/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# The top cycle for `m = 7`: a rank 7-cycle between Durfee sizes

For `n = 7k + 5`, write `k = 2q + e` with `e ∈ {0, 1}`. The five "top" hooks
`(n − j, 1^j)`, `j = 0, …, 4`, have ranks `4, 2, 0, 5, 3` modulo 7. Their two partners have
Durfee size 2:

* `e = 0`: `(7q + 3, 7q + 2)` (rank `1`) and `(7q + 2, 7q + 2, 1)` (rank `6`);
* `e = 1`: `(7q + 5, 7q + 5, 1, 1)` (rank `1`) and `(7q + 4, 7q + 4, 2, 1, 1)` (rank `6`).

None of the seven is moved by the `m = 7` rule `starPerm`, and together they form an explicit
rank 7-cycle between Durfee sizes 1 and 2. Combined with `starPerm`, this gives an explicit
permutation of order 7 that raises Dyson's rank by 1 modulo 7 on every partition it moves.
-/
import OPAC001.TopCycleFive
import OPAC001.GlaisherStarSeven

namespace OPAC001

open Finset

/-- Data supported on `{0, 1}`. -/
def f2 (x y : ℕ) : ℕ → ℕ := fun i => if i = 0 then x else if i = 1 then y else 0

theorem supp_f2 (x y : ℕ) : Supp 2 (f2 x y) := fun i hi => by
  simp only [f2, if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega)]
@[simp] theorem f2_zero (x y : ℕ) : f2 x y 0 = x := rfl
@[simp] theorem f2_one (x y : ℕ) : f2 x y 1 = y := rfl

theorem sum_range_two (f : ℕ → ℕ) : ∑ i ∈ range 2, f i = f 0 + f 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]

/-! ### A fixedness criterion for `m = 7` and Durfee size at most 2 -/

theorem sum_rrO (O : DOrder) (m d : ℕ) (a b : ℕ → ℕ) :
    ∑ j ∈ range d, rrO O m d a b j = ∑ j ∈ range d, rr m a b j := by
  have h : (∑ j ∈ range d, (rrO O m d a b j : ℤ)) = ∑ j ∈ range d, (rr m a b j : ℤ) :=
    O.sum_σ (fun j => (rr m a b j : ℤ))
  exact_mod_cast h

/-- A partition with Durfee size at most 2 is left alone by the `m = 7` rule when no chain is
in a complete block, the doubling string is not cycled, and the leftover pieces are short. -/
theorem not_sd7_of {n d : ℕ} {a b : ℕ → ℕ} (p : Nat.Partition n) (hp : sortedParts p = dlist d a b)
    (ha : Supp d a) (hb : Supp d b) (hd : d ≤ 2)
    (hnb : ∀ i < d, ¬ InBlock 7 (a i + b i) (a i))
    (h2 : d = 2 → ¬ sTable72.CM (gMs 7 2 (sz a b) 0) (gE0 7 2 a b 0))
    (hsmall : ∑ j ∈ range d, rr 7 a b j + 1 < 7) :
    ¬ StarDomain sTable72 sTable73 starOrder p := by
  unfold StarDomain BlockDomain GDomainS CrystalDomainO
  rw [hp, durf_dlist, armOf_dlist _ ha, legOf_dlist _ hb]
  refine not_or.2 ⟨fun ⟨i, hi, hb'⟩ => hnb i hi hb', not_or.2 ⟨?_, not_or.2 ⟨?_, ?_⟩⟩⟩
  · rintro ⟨-, -, q, hq, hQ⟩
    have hq' : cand2 d q := hq
    unfold cand2 at hq'
    have hd2 : d = 2 := by omega
    have hq0 : q = 0 := by omega
    subst hq0
    exact h2 hd2 hQ
  · rintro ⟨-, -, q, hq, -⟩
    have hq' : cand3 d q := hq
    unfold cand3 at hq'; omega
  · rintro ⟨hc, -⟩
    refine not_crystalAtO_of_small starOrder hnb ?_ hc
    rw [sum_rrO]; exact hsmall

theorem triple_eq {x y z x' y' z' : ℕ} (h1 : x = x') (h2 : y = y') (h3 : z = z') :
    (x, y, z) = (x', y', z') := by rw [h1, h2, h3]

/-! ### The seven partitions -/

theorem sum_hook7 (k j : ℕ) (hj : j ≤ 4) :
    (dlist 1 (hookA (7 * k + 5) j) (hookB j)).sum = 7 * k + 5 := by
  rw [dlist_sum, Finset.sum_range_one, hookA_zero, hookB_zero]; omega

/-- The hook `(n − j, 1^j)` of `n = 7k + 5`. -/
def hook7 (k j : ℕ) (hj : j ≤ 4) : Nat.Partition (7 * k + 5) :=
  ofData (hookA (7 * k + 5) j) (hookB j) (sum_hook7 k j hj)

/-- Arm and leg data of the rank-1 partner. -/
def p1A (k : ℕ) : ℕ → ℕ := f2 (1 - k % 2) (7 * (k / 2) + 3 * (k % 2))
def p1B (k : ℕ) : ℕ → ℕ := f2 (2 * (k % 2)) 0
/-- Arm and leg data of the rank-6 partner. -/
def p6A (k : ℕ) : ℕ → ℕ := f2 0 (7 * (k / 2) + 2 * (k % 2))
def p6B (k : ℕ) : ℕ → ℕ := f2 (1 + k % 2) (k % 2)

theorem sum_p1 (k : ℕ) : (dlist 2 (p1A k) (p1B k)).sum = 7 * k + 5 := by
  rw [dlist_sum, sum_range_two]; simp only [p1A, p1B, f2_zero, f2_one]; omega

theorem sum_p6 (k : ℕ) : (dlist 2 (p6A k) (p6B k)).sum = 7 * k + 5 := by
  rw [dlist_sum, sum_range_two]; simp only [p6A, p6B, f2_zero, f2_one]; omega

def part1 (k : ℕ) : Nat.Partition (7 * k + 5) := ofData (p1A k) (p1B k) (sum_p1 k)
def part6 (k : ℕ) : Nat.Partition (7 * k + 5) := ofData (p6A k) (p6B k) (sum_p6 k)

/-! ### Ranks -/

theorem rank_hook7 (k j : ℕ) (hj : j ≤ 4) :
    ((rank (hook7 k j hj) : ℤ) : ZMod 7) = ((4 - 2 * j : ℤ) : ZMod 7) := by
  unfold hook7
  rw [rank_ofData, Finset.sum_range_one, Finset.sum_range_one, hookA_zero, hookB_zero]
  rw [show ((7 * k + 5 - 1 - j : ℕ) : ℤ) - (j : ℤ) = (4 - 2 * j : ℤ) + 7 * k by omega]
  push_cast
  rw [show (7 : ZMod 7) = 0 from rfl]; ring

theorem rank_part1 (k : ℕ) : ((rank (part1 k) : ℤ) : ZMod 7) = 1 := by
  unfold part1
  rw [rank_ofData, sum_range_two, sum_range_two]
  simp only [p1A, p1B, f2_zero, f2_one]
  rw [show ((1 - k % 2 + (7 * (k / 2) + 3 * (k % 2)) : ℕ) : ℤ) - ((2 * (k % 2) + 0 : ℕ) : ℤ) =
    1 + 7 * ((k / 2 : ℕ) : ℤ) by omega]
  push_cast
  rw [show (7 : ZMod 7) = 0 from rfl]; ring

theorem rank_part6 (k : ℕ) : ((rank (part6 k) : ℤ) : ZMod 7) = 6 := by
  unfold part6
  rw [rank_ofData, sum_range_two, sum_range_two]
  simp only [p6A, p6B, f2_zero, f2_one]
  rw [show ((0 + (7 * (k / 2) + 2 * (k % 2)) : ℕ) : ℤ) - ((1 + k % 2 + k % 2 : ℕ) : ℤ) =
    6 + 7 * ((k / 2 : ℕ) : ℤ) - 7 by omega]
  push_cast
  rw [show (7 : ZMod 7) = 0 from rfl]; ring

/-! ### None of the seven is moved by `starPerm` -/

theorem hook7_fixed (k j : ℕ) (hj : j ≤ 4) :
    ¬ StarDomain sTable72 sTable73 starOrder (hook7 k j hj) := by
  refine not_sd7_of _ (sortedParts_ofData _) (supp_hookA _ _) (supp_hookB _) (by norm_num) ?_
    (fun h => absurd h (by norm_num)) ?_
  · intro i hi
    have : i = 0 := by omega
    subst this; unfold InBlock; rw [hookA_zero, hookB_zero]; omega
  · rw [Finset.sum_range_one, rr_apply]; unfold base; rw [hookA_zero, hookB_zero]; omega

theorem part1_fixed (k : ℕ) : ¬ StarDomain sTable72 sTable73 starOrder (part1 k) := by
  refine not_sd7_of _ (sortedParts_ofData _) (supp_f2 _ _) (supp_f2 _ _) le_rfl ?_ (fun _ => ?_) ?_
  · intro i hi
    unfold InBlock
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
      interval_cases i <;> simp only [p1A, p1B, f2_zero, f2_one, h] <;> omega
  · have hM : gMs 7 2 (sz (p1A k) (p1B k)) 0 = 1 + 7 * (k % 2) := by
      unfold gMs pq; simp only [sz, p1A, p1B, show (2 * (0 + 1) - 1 : ℕ) = 1 from rfl, f2_zero, f2_one]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp only [h] <;> omega
    have hE : gE0 7 2 (p1A k) (p1B k) 0 = (3 * (k % 2), 1 - k % 2, 3 * (k % 2)) := by
      unfold gE0 pq; simp only [sz, p1A, p1B, show (2 * (0 + 1) - 1 : ℕ) = 1 from rfl, f2_zero, f2_one]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp only [h] <;>
        exact triple_eq (by omega) (by omega) (by omega)
    rw [hM, hE]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> decide
  · rw [sum_range_two, rr_apply, rr_apply]; unfold base
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
      simp only [p1A, p1B, f2_zero, f2_one, h] <;> omega

theorem part6_fixed (k : ℕ) : ¬ StarDomain sTable72 sTable73 starOrder (part6 k) := by
  refine not_sd7_of _ (sortedParts_ofData _) (supp_f2 _ _) (supp_f2 _ _) le_rfl ?_ (fun _ => ?_) ?_
  · intro i hi
    unfold InBlock
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
      interval_cases i <;> simp only [p6A, p6B, f2_zero, f2_one, h] <;> omega
  · have hM : gMs 7 2 (sz (p6A k) (p6B k)) 0 = 1 + 7 * (k % 2) := by
      unfold gMs pq; simp only [sz, p6A, p6B, show (2 * (0 + 1) - 1 : ℕ) = 1 from rfl, f2_zero, f2_one]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp only [h] <;> omega
    have hE : gE0 7 2 (p6A k) (p6B k) 0 = (3 * (k % 2), 0, 2 * (k % 2)) := by
      unfold gE0 pq; simp only [sz, p6A, p6B, show (2 * (0 + 1) - 1 : ℕ) = 1 from rfl, f2_zero, f2_one]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp only [h] <;>
        exact triple_eq (by omega) (by omega) (by omega)
    rw [hM, hE]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> decide
  · rw [sum_range_two, rr_apply, rr_apply]; unfold base
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
      simp only [p6A, p6B, f2_zero, f2_one, h] <;> omega

/-! ### The top 7-cycle -/

/-- The seven, in the order of their ranks `0, 1, …, 6` modulo 7. -/
def topCycle7 (k : ℕ) : List (Nat.Partition (7 * k + 5)) :=
  [hook7 k 2 (by norm_num), part1 k, hook7 k 1 (by norm_num), hook7 k 4 (by norm_num),
    hook7 k 0 (by norm_num), hook7 k 3 (by norm_num), part6 k]

theorem topCycle7_res (k : ℕ) (i : ℕ) (hi : i < (topCycle7 k).length) :
    ((rank (topCycle7 k)[i] : ℤ) : ZMod 7) = (i : ZMod 7) := by
  simp only [topCycle7, List.length_cons, List.length_nil] at hi
  interval_cases i
  · rw [show (topCycle7 k)[0] = hook7 k 2 (by norm_num) from rfl, rank_hook7]; decide
  · exact rank_part1 k
  · rw [show (topCycle7 k)[2] = hook7 k 1 (by norm_num) from rfl, rank_hook7]; decide
  · rw [show (topCycle7 k)[3] = hook7 k 4 (by norm_num) from rfl, rank_hook7]; decide
  · rw [show (topCycle7 k)[4] = hook7 k 0 (by norm_num) from rfl, rank_hook7]; decide
  · rw [show (topCycle7 k)[5] = hook7 k 3 (by norm_num) from rfl, rank_hook7]; decide
  · exact rank_part6 k

theorem shapeKey_hook7 (k j : ℕ) (hj : j ≤ 4) :
    shapeKey (hook7 k j hj) = (1 + j, 7 * k + 5 - j) := by
  unfold shapeKey hook7
  rw [sortedParts_ofData, dlist_length, dlist_head (le_refl 1), Finset.sum_range_one,
    Finset.sum_range_one, hookA_zero, hookB_zero]
  ext <;> simp <;> omega

theorem shapeKey_part1 (k : ℕ) :
    shapeKey (part1 k) = (2 + 2 * (k % 2), 3 + 7 * (k / 2) + 2 * (k % 2)) := by
  unfold shapeKey part1
  rw [sortedParts_ofData, dlist_length, dlist_head (by norm_num), sum_range_two, sum_range_two]
  simp only [p1A, p1B, f2_zero, f2_one, Prod.mk.injEq]
  constructor <;> omega

theorem shapeKey_part6 (k : ℕ) :
    shapeKey (part6 k) = (3 + 2 * (k % 2), 2 + 7 * (k / 2) + 2 * (k % 2)) := by
  unfold shapeKey part6
  rw [sortedParts_ofData, dlist_length, dlist_head (by norm_num), sum_range_two, sum_range_two]
  simp only [p6A, p6B, f2_zero, f2_one, Prod.mk.injEq]
  constructor <;> omega

theorem topCycle7_nodup (k : ℕ) : (topCycle7 k).Nodup := by
  apply List.Nodup.of_map shapeKey
  simp only [topCycle7, List.map_cons, List.map_nil, shapeKey_hook7, shapeKey_part1, shapeKey_part6]
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    List.nodup_nil, and_true, Prod.mk.injEq, not_or]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ?_, not_false⟩ <;> omega

/-- **The top permutation for `m = 7`**: a 7-cycle on the top list, the identity elsewhere. -/
def topPerm7 (k : ℕ) : Equiv.Perm (Nat.Partition (7 * k + 5)) := (topCycle7 k).formPerm

theorem topPerm7_pow (k : ℕ) : topPerm7 k ^ 7 = 1 :=
  List.formPerm_pow_length_eq_one_of_nodup (l := topCycle7 k) (topCycle7_nodup k)

theorem rank_topPerm7 (k : ℕ) {p : Nat.Partition (7 * k + 5)} (hp : p ∈ topCycle7 k) :
    ((rank (topPerm7 k p) : ℤ) : ZMod 7) = ((rank p : ℤ) : ZMod 7) + 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  unfold topPerm7
  rw [List.formPerm_apply_getElem _ (topCycle7_nodup k), topCycle7_res, topCycle7_res]
  have h7 : (topCycle7 k).length = 7 := rfl
  rw [h7] at hi ⊢
  interval_cases i <;> decide

theorem topPerm7_of_not (k : ℕ) {p : Nat.Partition (7 * k + 5)} (hp : p ∉ topCycle7 k) :
    topPerm7 k p = p := List.formPerm_apply_of_not_mem hp

theorem topPerm7_mem (k : ℕ) {p : Nat.Partition (7 * k + 5)} (hp : p ∈ topCycle7 k) :
    topPerm7 k p ∈ topCycle7 k := List.formPerm_apply_mem_of_mem hp

/-! ### `starPerm` and the top cycle together -/

theorem seven_pos : 0 < 7 := by norm_num

/-- The `m = 7` rule on partitions of `7k + 5`. -/
def starPerm7 (k : ℕ) : Equiv.Perm (Nat.Partition (7 * k + 5)) :=
  starPerm sTable72 sTable73 starOrder starOrder_adj2 starOrder_adj3 seven_pos (7 * k + 5)

/-- Where `starPerm` acts, for `m = 7`. -/
def SD7 {n : ℕ} (p : Nat.Partition n) : Prop := StarDomain sTable72 sTable73 starOrder p

instance {n : ℕ} : DecidablePred (SD7 (n := n)) := fun p =>
  inferInstanceAs (Decidable (StarDomain sTable72 sTable73 starOrder p))

theorem starPerm7_of_not (k : ℕ) {p : Nat.Partition (7 * k + 5)} (h : ¬ SD7 p) :
    starPerm7 k p = p :=
  star_of_not sTable72 sTable73 starOrder starOrder_adj2 starOrder_adj3 seven_pos h

theorem sd7_iff (k : ℕ) (p : Nat.Partition (7 * k + 5)) : SD7 p ↔ SD7 (starPerm7 k p) :=
  starDomain_iff sTable72 sTable73 starOrder starOrder_adj2 starOrder_adj3 seven_pos p

theorem rank_starPerm7 (k : ℕ) {p : Nat.Partition (7 * k + 5)} (h : SD7 p) :
    ((rank (starPerm7 k p) : ℤ) : ZMod 7) = ((rank p : ℤ) : ZMod 7) + 1 :=
  rank_starPerm sTable72 sTable73 starOrder starOrder_adj2 starOrder_adj3 (m := 7) ⟨3, rfl⟩ h

theorem starPerm7_pow (k : ℕ) : starPerm7 k ^ 7 = 1 :=
  starPerm_pow sTable72 sTable73 starOrder starOrder_adj2 starOrder_adj3 seven_pos _

theorem not_sd7_of_top (k : ℕ) {p : Nat.Partition (7 * k + 5)} (hp : p ∈ topCycle7 k) :
    ¬ SD7 p := by
  simp only [topCycle7, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hook7_fixed _ _ _
  · exact part1_fixed k
  · exact hook7_fixed _ _ _
  · exact hook7_fixed _ _ _
  · exact hook7_fixed _ _ _
  · exact hook7_fixed _ _ _
  · exact part6_fixed k

/-- **`starPerm`, then the top cycle**, for `m = 7`. -/
def fullPerm7 (k : ℕ) : Equiv.Perm (Nat.Partition (7 * k + 5)) := (starPerm7 k).trans (topPerm7 k)

theorem fullPerm7_apply (k : ℕ) (p : Nat.Partition (7 * k + 5)) :
    fullPerm7 k p = topPerm7 k (starPerm7 k p) := by
  unfold fullPerm7; exact Equiv.trans_apply _ _ _

def FullDomain7 {k : ℕ} (p : Nat.Partition (7 * k + 5)) : Prop := SD7 p ∨ p ∈ topCycle7 k

instance {k : ℕ} : DecidablePred (FullDomain7 (k := k)) := fun p =>
  inferInstanceAs (Decidable (SD7 p ∨ p ∈ topCycle7 k))

theorem full7_of_star (k : ℕ) {p : Nat.Partition (7 * k + 5)} (h : SD7 p) :
    fullPerm7 k p = starPerm7 k p := by
  rw [fullPerm7_apply]
  exact topPerm7_of_not k fun hm => not_sd7_of_top k hm ((sd7_iff k p).1 h)

theorem full7_of_top (k : ℕ) {p : Nat.Partition (7 * k + 5)} (h : p ∈ topCycle7 k) :
    fullPerm7 k p = topPerm7 k p := by
  rw [fullPerm7_apply, starPerm7_of_not k (not_sd7_of_top k h)]

theorem full7_of_not (k : ℕ) {p : Nat.Partition (7 * k + 5)} (h : ¬ FullDomain7 p) :
    fullPerm7 k p = p := by
  have h1 : ¬ SD7 p := fun hh => h (Or.inl hh)
  have h2 : p ∉ topCycle7 k := fun hh => h (Or.inr hh)
  rw [fullPerm7_apply, starPerm7_of_not k h1, topPerm7_of_not k h2]

theorem fullDomain7_iff (k : ℕ) (p : Nat.Partition (7 * k + 5)) :
    FullDomain7 p ↔ FullDomain7 (fullPerm7 k p) := by
  constructor
  · rintro (h | h)
    · rw [full7_of_star k h]; exact Or.inl ((sd7_iff k p).1 h)
    · rw [full7_of_top k h]; exact Or.inr (topPerm7_mem k h)
  · intro h; by_contra hp; rw [full7_of_not k hp] at h; exact hp h

theorem rank_fullPerm7 (k : ℕ) {p : Nat.Partition (7 * k + 5)} (h : FullDomain7 p) :
    ((rank (fullPerm7 k p) : ℤ) : ZMod 7) = ((rank p : ℤ) : ZMod 7) + 1 := by
  rcases h with h | h
  · rw [full7_of_star k h]; exact rank_starPerm7 k h
  · rw [full7_of_top k h]; exact rank_topPerm7 k h

theorem fullPerm7_pow (k : ℕ) : fullPerm7 k ^ 7 = 1 := by
  refine Equiv.ext fun p => ?_
  rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
  by_cases hs : SD7 p
  · rw [iterate_agree (f := starPerm7 k) (g := fullPerm7 k)
      (P := SD7) (fun x hx => full7_of_star k hx) (fun x hx => (sd7_iff k x).1 hx)
      hs 7, Equiv.Perm.iterate_eq_pow, starPerm7_pow, Equiv.Perm.one_apply]
  by_cases ht : p ∈ topCycle7 k
  · rw [iterate_agree (f := topPerm7 k) (g := fullPerm7 k) (P := fun x => x ∈ topCycle7 k)
      (fun x hx => full7_of_top k hx) (fun x hx => topPerm7_mem k hx) ht 7,
      Equiv.Perm.iterate_eq_pow, topPerm7_pow, Equiv.Perm.one_apply]
  · have hn : ¬ FullDomain7 p := by rintro (h | h) <;> contradiction
    have key : ∀ j, (fullPerm7 k)^[j] p = p := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, full7_of_not k hn]
    exact key 7

/-- **For `m = 7` and every `n = 7k + 5`:** the block rule, string pairing across Glaisher
groups, the reordered crystal rule and the top cycle between Durfee sizes together form an
explicit permutation of order 7 that raises Dyson's rank by 1 modulo 7 on the partitions they
move; those partitions are equidistributed. -/
theorem full_seven_equidistributed (k : ℕ) (x y : ZMod 7) :
    (Finset.univ.filter fun p : {p : Nat.Partition (7 * k + 5) // FullDomain7 p} =>
        ((rank p.1 : ℤ) : ZMod 7) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition (7 * k + 5) // FullDomain7 p} =>
        ((rank p.1 : ℤ) : ZMod 7) = y).card := by
  let σ : Equiv.Perm {p : Nat.Partition (7 * k + 5) // FullDomain7 p} :=
    (fullPerm7 k).subtypePerm (fullDomain7_iff k)
  have hσ : ∀ q, ((rank (σ q).1 : ℤ) : ZMod 7) = ((rank q.1 : ℤ) : ZMod 7) + 1 := fun q => by
    simp only [σ, Equiv.Perm.subtypePerm_apply]
    exact rank_fullPerm7 k q.2
  have := card_fiber_eq_of_perm
    (fun p : {p : Nat.Partition (7 * k + 5) // FullDomain7 p} => ((rank p.1 : ℤ) : ZMod 7)) σ hσ x y
  exact this

end OPAC001
