/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# A second carry family for `m = 5`: Durfee size 5 to Durfee size 6

For `n = 44 + 30t` (that is `n = 5k + 4` with `k = 8 + 6t`):

* `P₀`: Durfee size 5, arm data `(2, 1, 10t, 1, 2)`, leg data `(1, 0, 0, 0, 0)` (rank `5 + 10t ≡ 0`);
* `R(a₀, b₀)`: Durfee size 6, arm data `(a₀, 1, 0, 0, 0, 5t)`, leg data `(b₀, 0, 1, 0, 0, 0)` with
  `a₀ + b₀ = 3` (rank `a₀ − b₀ + 5t`), taken in the order `(2, 1), (0, 3), (3, 0), (1, 2)`
  (ranks `1, 2, 3, 4` modulo 5).

At `t = 0` these are `(11, 9, 8, 8, 7, 1)` and `(9, 7, 6⁴, 3, 1)`, `(7, 7, 6⁴, 3, 1³)`,
`(10, 7, 6⁴, 3)`, `(8, 7, 6⁴, 3, 1²)`. None of them is moved by `starPerm`, lies in the top
cycle or in a carry cycle of `CarryFive`, so the cycle is added to `fullPermC`. (The family was
proposed in an outside write-up and checked and proved here.)
-/
import OPAC001.CarryFive
import OPAC001.Combine

namespace OPAC001

open Finset

/-! ### The rule so far, as a `RankPerm5` -/

/-- `starPerm`, the top cycle and the carry cycles, packaged. -/
def fullC5 (k : ℕ) : RankPerm5 (5 * k + 4) where
  perm := fullPermC k
  dom := FullDomainC
  decDom := inferInstance
  rank_up := fun _ h => rank_fullPermC k h
  dom_iff := fullDomainC_iff k
  fix := fun _ h => fullC_of_not k h
  pow := fullPermC_pow k

/-! ### Data -/

/-- `k = 8 + 6t`. -/
def BValid (k : ℕ) : Prop := 8 ≤ k ∧ (k - 8) % 6 = 0

instance (k : ℕ) : Decidable (BValid k) := by unfold BValid; infer_instance

def bt (k : ℕ) : ℕ := (k - 8) / 6

def b5A (k : ℕ) : ℕ → ℕ := fl [2, 1, 10 * bt k, 1, 2]
def b5B : ℕ → ℕ := fl [1, 0, 0, 0, 0]
def b6A (k a0 : ℕ) : ℕ → ℕ := fl [a0, 1, 0, 0, 0, 5 * bt k]
def b6B (b0 : ℕ) : ℕ → ℕ := fl [b0, 0, 1, 0, 0, 0]

theorem supp_b5A (k : ℕ) : Supp 5 (b5A k) := supp_fl [2, 1, 10 * bt k, 1, 2]
theorem supp_b5B : Supp 5 b5B := supp_fl [1, 0, 0, 0, 0]
theorem supp_b6A (k a0 : ℕ) : Supp 6 (b6A k a0) := supp_fl [a0, 1, 0, 0, 0, 5 * bt k]
theorem supp_b6B (b0 : ℕ) : Supp 6 (b6B b0) := supp_fl [b0, 0, 1, 0, 0, 0]

theorem sum_b5 {k : ℕ} (h : BValid k) : (dlist 5 (b5A k) b5B).sum = 5 * k + 4 := by
  obtain ⟨h1, h2⟩ := h
  rw [dlist_sum]; simp [Finset.sum_range_succ, b5A, b5B, fl]; unfold bt; omega

theorem sum_b6 {k a0 b0 : ℕ} (h : BValid k) (h0 : a0 + b0 = 3) :
    (dlist 6 (b6A k a0) (b6B b0)).sum = 5 * k + 4 := by
  obtain ⟨h1, h2⟩ := h
  rw [dlist_sum]; simp [Finset.sum_range_succ, b6A, b6B, fl]; unfold bt; omega

def bP0 (k : ℕ) (h : BValid k) : Nat.Partition (5 * k + 4) := ofData _ _ (sum_b5 h)
def bR (k a0 b0 : ℕ) (hs : (dlist 6 (b6A k a0) (b6B b0)).sum = 5 * k + 4) :
    Nat.Partition (5 * k + 4) := ofData _ _ hs

/-! ### Not moved by `starPerm` -/

theorem not_crystal_of_notInBlock {O : DOrder} {m d : ℕ} {a b : ℕ → ℕ}
    (h : ¬ InBlock m ((sigO O m d a b).1 + (sigO O m d a b).2) (sigO O m d a b).2) :
    ¬ CrystalAtO O m d a b := fun hc => h hc.2

theorem starOrd_six : starOrd 6 = [0, 4, 1, 3, 2, 5] := by decide

theorem starOrder_σ6 (j : ℕ) : starOrder.σ 6 j = [0, 4, 1, 3, 2, 5].getD j 0 := by
  show (starOrd 6).getD j 0 = _
  rw [starOrd_six]

theorem bP0_fixed {k : ℕ} (h : BValid k) : ¬ SD5 (bP0 k h) := by
  have hnb : ∀ i < 5, ¬ InBlock 5 (b5A k i + b5B i) (b5A k i) := by
    intro i hi; unfold InBlock
    interval_cases i <;> simp [b5A, b5B, fl] <;> omega
  refine not_sd5_of _ (sortedParts_ofData _) (supp_b5A _) supp_b5B hnb ?_ ?_ ?_
  · intro q hq
    have : q = 1 := by unfold cand2 at hq; omega
    subst this
    have hM : gMs 5 2 (sz (b5A k) b5B) 1 = 3 := by
      unfold gMs pq; simp [sz, b5A, b5B, fl]
    have hE : gE0 5 2 (b5A k) b5B 1 = (1, 1, 1) := by
      unfold gE0 pq; simp [sz, b5A, b5B, fl]
    rw [hM, hE]; decide
  · intro q hq
    have : q = 0 := by unfold cand3 at hq; omega
    subst this
    have hM : gMs 5 3 (sz (b5A k) b5B) 0 = 3 := by
      unfold gMs pq; simp [sz, b5A, b5B, fl] <;> omega
    have hE : gE0 5 3 (b5A k) b5B 0 = (0, 2, 0) := by
      unfold gE0 pq; simp [sz, b5A, b5B, fl]
      all_goals first | omega | exact triple_eq (by omega) (by omega) (by omega)
    rw [hM, hE]; decide
  · apply not_crystal_of_notInBlock
    have hr : ∀ j < 5, rrO starOrder 5 5 (b5A k) b5B j = fl [2, 1, 1, 3, 0] j := by
      intro j hj
      unfold rrO; rw [starOrder_σ5, rr_apply]; unfold base
      interval_cases j <;> simp [b5A, b5B, fl] <;> omega
    have hc : ∀ j < 5, ccO starOrder 5 5 (b5A k) b5B j = fl [2, 1, 1, 2, 0] j := by
      intro j hj
      rw [ccO_apply, starOrder_σ5, cc_apply]; unfold base
      interval_cases j <;> simp [b5A, b5B, fl] <;> omega
    unfold sigO
    rw [scan_congr₂ hr hc]
    decide

theorem bR_fixed {k a0 b0 : ℕ} (hs : (dlist 6 (b6A k a0) (b6B b0)).sum = 5 * k + 4)
    (h0 : a0 + b0 = 3) : ¬ SD5 (bR k a0 b0 hs) := by
  have ha0 : a0 ≤ 3 := by omega
  have hnb : ∀ i < 6, ¬ InBlock 5 (b6A k a0 i + b6B b0 i) (b6A k a0 i) := by
    intro i hi; unfold InBlock
    interval_cases i <;> simp [b6A, b6B, fl] <;> omega
  refine not_sd5_of _ (sortedParts_ofData _) (supp_b6A _ _) (supp_b6B _) hnb ?_ ?_ ?_
  · intro q hq
    have hq' : q = 1 ∨ q = 2 := by unfold cand2 at hq; omega
    rcases hq' with rfl | rfl
    · have hM : gMs 5 2 (sz (b6A k a0) (b6B b0)) 1 = 1 := by
        unfold gMs pq; simp [sz, b6A, b6B, fl]
      have hE : gE0 5 2 (b6A k a0) (b6B b0) 1 = (0, 1, 0) := by
        unfold gE0 pq; simp [sz, b6A, b6B, fl]
      rw [hM, hE]; decide
    · have hM : gMs 5 2 (sz (b6A k a0) (b6B b0)) 2 = 1 := by
        unfold gMs pq; simp [sz, b6A, b6B, fl] <;> omega
      have hE : gE0 5 2 (b6A k a0) (b6B b0) 2 = (0, 0, 0) := by
        unfold gE0 pq; simp [sz, b6A, b6B, fl]
        all_goals first | omega | exact triple_eq (by omega) (by omega) (by omega)
      rw [hM, hE]; decide
  · intro q hq; unfold cand3 at hq; omega
  · apply not_crystal_of_sig
    have hr : ∀ j < 6, rrO starOrder 5 6 (b6A k a0) (b6B b0) j = fl [3, 0, 1, 0, 1, 0] j := by
      intro j hj
      unfold rrO; rw [starOrder_σ6, rr_apply]; unfold base
      interval_cases j <;> simp [b6A, b6B, fl] <;> omega
    have hc : ∀ j < 6, ccO starOrder 5 6 (b6A k a0) (b6B b0) j = fl [a0, 0, 1, 0, 0, 0] j := by
      intro j hj
      rw [ccO_apply, starOrder_σ6, cc_apply]; unfold base
      interval_cases j <;> simp [b6A, b6B, fl] <;> omega
    unfold sigO
    rw [scan_congr₂ hr hc]
    interval_cases a0 <;> decide

/-! ### The cycle -/

/-- The family-(b) cycle, in rank order `0, 1, 2, 3, 4`. -/
def cycBL (k : ℕ) (h : BValid k) : List (Nat.Partition (5 * k + 4)) :=
  [bP0 k h, bR k 2 1 (sum_b6 h rfl), bR k 0 3 (sum_b6 h rfl), bR k 3 0 (sum_b6 h rfl),
    bR k 1 2 (sum_b6 h rfl)]

theorem rank_bP0 {k : ℕ} (h : BValid k) : ((rank (bP0 k h) : ℤ) : ZMod 5) = ((0 : ℕ) : ZMod 5) := by
  unfold bP0; rw [rank_ofData]; apply zmod5_eq
  simp [Finset.sum_range_succ, b5A, b5B, fl] <;> omega

theorem rank_bR {k a0 b0 : ℕ} (hs : (dlist 6 (b6A k a0) (b6B b0)).sum = 5 * k + 4) :
    rank (bR k a0 b0 hs) = ((a0 + 1 + 5 * bt k : ℕ) : ℤ) - ((b0 + 1 : ℕ) : ℤ) := by
  unfold bR; rw [rank_ofData]; simp [Finset.sum_range_succ, b6A, b6B, fl] <;> ring

theorem plen_bP0 {k : ℕ} (h : BValid k) : plen (bP0 k h) = 6 := by
  unfold plen bP0; rw [sortedParts_ofData, dlist_length]; simp [Finset.sum_range_succ, b5B, fl]

theorem plen_bR {k a0 b0 : ℕ} (hs : (dlist 6 (b6A k a0) (b6B b0)).sum = 5 * k + 4) :
    plen (bR k a0 b0 hs) = 7 + b0 := by
  unfold plen bR; rw [sortedParts_ofData, dlist_length]; simp [Finset.sum_range_succ, b6B, fl]
  omega

def cycB (k : ℕ) (h : BValid k) : RankPerm5.Cyc5 (5 * k + 4) where
  L := cycBL k h
  nodup := by
    apply List.Nodup.of_map plen
    simp only [cycBL, List.map_cons, List.map_nil, plen_bP0, plen_bR]
    decide
  len := rfl
  res := by
    intro i hi
    simp only [cycBL, List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact rank_bP0 h
    all_goals
      simp only [cycBL, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [rank_bR]; apply zmod5_eq; omega

/-! ### Disjoint from the rule so far -/

/-- Every member of a carry cycle of `CarryFive` has Durfee size at most 4, or Durfee size 5
and no column of height 5. -/
def CarryShape {n : ℕ} (p : Nat.Partition n) : Prop :=
  durf (sortedParts p) ≤ 4 ∨ (durf (sortedParts p) = 5 ∧ armOf (sortedParts p) 4 = 0)

theorem carryShape_of_mem {k B : ℕ} {p : Nat.Partition (5 * k + 4)} (hp : p ∈ cycL k B) :
    CarryShape p := by
  unfold cycL at hp
  split_ifs at hp with h he
  · simp only [cyc4, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · left; unfold csrc; rw [sortedParts_ofData, durf_dlist]; norm_num
    all_goals left; unfold c4; rw [sortedParts_ofData, durf_dlist]
  · simp only [cyc5, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · left; unfold csrc; rw [sortedParts_ofData, durf_dlist]; norm_num
    all_goals
      right; unfold c5
      rw [sortedParts_ofData, durf_dlist, armOf_dlist _ (supp_d5A _ _ _ _)]
      exact ⟨rfl, rfl⟩
  · cases hp

theorem cycB_disj {k : ℕ} (h : BValid k) : ∀ p ∈ (cycB k h).L, ¬ (fullC5 k).dom p := by
  intro p hp
  have hshape : ¬ TopShape p ∧ ¬ CarryShape p ∧ ¬ SD5 p := by
    simp only [cycB, cycBL, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_, bP0_fixed h⟩
      · unfold TopShape bP0; rw [sortedParts_ofData, durf_dlist]; omega
      · unfold CarryShape bP0; rw [sortedParts_ofData, durf_dlist, armOf_dlist _ (supp_b5A _)]
        simp [b5A, fl]
    all_goals
      refine ⟨?_, ?_, bR_fixed _ rfl⟩
      · unfold TopShape bR; rw [sortedParts_ofData, durf_dlist]; omega
      · unfold CarryShape bR; rw [sortedParts_ofData, durf_dlist]; omega
  obtain ⟨hT, hC, hS⟩ := hshape
  rintro ((hs | ht) | ⟨B, hB⟩)
  · exact hS hs
  · exact hT (topShape_of_top ht)
  · exact hC (carryShape_of_mem hB)

/-! ### All together -/

/-- **`starPerm`, the top cycle, the carry cycles and the family-(b) cycle**, on the partitions of
`5k + 4`. -/
def fullB5 (k : ℕ) : RankPerm5 (5 * k + 4) :=
  if h : BValid k then (fullC5 k).addCycle (cycB k h) (cycB_disj h) else fullC5 k

/-- **For every `n = 5k + 4`:** the combined rule is a permutation of order 5 that raises the rank
by 1 modulo 5 on what it moves; those partitions are equidistributed. -/
theorem fullB5_equidistributed (k : ℕ) (x y : ZMod 5) :
    (Finset.univ.filter fun p : {p : Nat.Partition (5 * k + 4) // (fullB5 k).dom p} =>
        ((rank p.1 : ℤ) : ZMod 5) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition (5 * k + 4) // (fullB5 k).dom p} =>
        ((rank p.1 : ℤ) : ZMod 5) = y).card :=
  (fullB5 k).equidistributed x y

theorem fullB5_pow (k : ℕ) : (fullB5 k).perm ^ 5 = 1 := (fullB5 k).pow

end OPAC001
