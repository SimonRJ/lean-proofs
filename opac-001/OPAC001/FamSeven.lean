/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Carry cycles for `m = 7`

For `n = 7k + 5`, after `starPerm` and the top cycle, the leftovers contain complete 7-cycles
across Durfee sizes 2 and 3. Durfee data are written `a = (a₀, a₁, …)`, `b = (b₀, b₁, …)`.

* **`k = 2u + 1` (family M1).** Ranks `0, …, 6` in order:
  `d = 3: a = (1, 7u, 0), b = (0, 1, 0)`; `d = 3: a = (0, 7u, 1), b = 0`;
  `d = 2: a = (0, 7u), b = (2, 3)`; `d = 2: a = (1, 3 + 7u), b = (1, 0)`;
  `d = 2: a = (0, 1 + 7u), b = (2, 2)`; `d = 2: a = (2, 3 + 7u), b = 0`;
  `d = 3: a = (0, 7u, 0), b = (0, 0, 1)`.
  At `u = 0` these are `(4,3,3,2), (4,4,4), (2⁵,1,1), (6,5,1), (3,3,2,2,1,1), (7,5), (3⁴)`.
* **`k = 2u + 4` (families M2a and M2b)**, all Durfee size 3; see `cycM2a`, `cycM2b`.

None of them is moved by `starPerm7` or lies in the top cycle, and the three families are
disjoint. They are added to `fullPerm7` with `RankPermM.addCycle`.
-/
import OPAC001.CarryFive
import OPAC001.CombineM

namespace OPAC001

open Finset

/-! ### The rule so far, as a `RankPermM 7` -/

def base7 (k : ℕ) : RankPermM 7 (7 * k + 5) where
  perm := fullPerm7 k
  dom := FullDomain7
  decDom := inferInstance
  rank_up := fun _ h => rank_fullPerm7 k h
  dom_iff := fullDomain7_iff k
  fix := fun _ h => full7_of_not k h
  pow := fullPerm7_pow k

/-! ### A fixedness criterion for `m = 7` at Durfee size at most 3 -/

theorem not_sd7_of3 {n d : ℕ} {a b : ℕ → ℕ} (p : Nat.Partition n)
    (hp : sortedParts p = dlist d a b) (ha : Supp d a) (hb : Supp d b) (hd : d ≤ 3)
    (hnb : ∀ i < d, ¬ InBlock 7 (a i + b i) (a i))
    (h2 : 2 ≤ d → ¬ sTable72.CM (gMs 7 2 (sz a b) 0) (gE0 7 2 a b 0))
    (hsmall : ∑ j ∈ range d, rr 7 a b j + 1 < 7) : ¬ SD7 p := by
  unfold SD7 StarDomain BlockDomain GDomainS CrystalDomainO
  rw [hp, durf_dlist, armOf_dlist _ ha, legOf_dlist _ hb]
  refine not_or.2 ⟨fun ⟨i, hi, hb'⟩ => hnb i hi hb', not_or.2 ⟨?_, not_or.2 ⟨?_, ?_⟩⟩⟩
  · rintro ⟨-, -, q, hq, hQ⟩
    have hq' : cand2 d q := hq
    unfold cand2 at hq'
    have hq0 : q = 0 := by omega
    subst hq0
    exact h2 (by omega) hQ
  · rintro ⟨-, -, q, hq, -⟩
    have hq' : cand3 d q := hq
    unfold cand3 at hq'; omega
  · rintro ⟨hc, -⟩
    refine not_crystalAtO_of_small starOrder hnb ?_ hc
    rw [sum_rrO]; exact hsmall

/-- A partition of `7k + 5` from arm and leg lists. -/
def mk7 (k d : ℕ) (al bl : List ℕ) (hs : (dlist d (fl al) (fl bl)).sum = 7 * k + 5) :
    Nat.Partition (7 * k + 5) := ofData (fl al) (fl bl) hs

theorem mk7_fixed {k d : ℕ} (al bl : List ℕ) (hs : (dlist d (fl al) (fl bl)).sum = 7 * k + 5)
    (hla : al.length = d) (hlb : bl.length = d) (hd : d ≤ 3)
    (hnb : ∀ i < d, ¬ InBlock 7 (fl al i + fl bl i) (fl al i))
    {M : ℕ} {e : ℕ × ℕ × ℕ}
    (hM : 2 ≤ d → gMs 7 2 (sz (fl al) (fl bl)) 0 = M)
    (hE : 2 ≤ d → gE0 7 2 (fl al) (fl bl) 0 = e) (hCM : ¬ sTable72.CM M e)
    (hsmall : ∑ j ∈ range d, rr 7 (fl al) (fl bl) j + 1 < 7) : ¬ SD7 (mk7 k d al bl hs) :=
  not_sd7_of3 _ (sortedParts_ofData _) (hla ▸ supp_fl al) (hlb ▸ supp_fl bl) hd hnb
    (fun h => by rw [hM h, hE h]; exact hCM) hsmall

theorem zmod7_eq {x : ℤ} {r : ℕ} (h : (x - r) % 7 = 0) : (x : ZMod 7) = (r : ZMod 7) := by
  have h0 : ((x - r : ℤ) : ZMod 7) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 (Int.dvd_of_emod_eq_zero h)
  push_cast at h0
  exact sub_eq_zero.1 h0

theorem rank_mk7_2 {k x0 x1 y0 y1 : ℕ}
    (hs : (dlist 2 (fl [x0, x1]) (fl [y0, y1])).sum = 7 * k + 5) :
    rank (mk7 k 2 [x0, x1] [y0, y1] hs) = ((x0 + x1 : ℕ) : ℤ) - ((y0 + y1 : ℕ) : ℤ) := by
  unfold mk7; rw [rank_ofData]; simp [Finset.sum_range_succ, fl]

theorem rank_mk7_3 {k x0 x1 x2 y0 y1 y2 : ℕ}
    (hs : (dlist 3 (fl [x0, x1, x2]) (fl [y0, y1, y2])).sum = 7 * k + 5) :
    rank (mk7 k 3 [x0, x1, x2] [y0, y1, y2] hs) =
      ((x0 + x1 + x2 : ℕ) : ℤ) - ((y0 + y1 + y2 : ℕ) : ℤ) := by
  unfold mk7; rw [rank_ofData]; simp [Finset.sum_range_succ, fl] <;> ring

theorem key_mk7_2 {k x0 x1 y0 y1 : ℕ}
    (hs : (dlist 2 (fl [x0, x1]) (fl [y0, y1])).sum = 7 * k + 5) :
    shapeKey (mk7 k 2 [x0, x1] [y0, y1] hs) = (2 + (y0 + y1), 2 + (x0 + x1)) := by
  unfold shapeKey mk7
  rw [sortedParts_ofData, dlist_length, dlist_head (by norm_num)]
  simp [Finset.sum_range_succ, fl]

theorem key_mk7_3 {k x0 x1 x2 y0 y1 y2 : ℕ}
    (hs : (dlist 3 (fl [x0, x1, x2]) (fl [y0, y1, y2])).sum = 7 * k + 5) :
    shapeKey (mk7 k 3 [x0, x1, x2] [y0, y1, y2] hs) =
      (3 + (y0 + y1 + y2), 3 + (x0 + x1 + x2)) := by
  unfold shapeKey mk7
  rw [sortedParts_ofData, dlist_length, dlist_head (by norm_num)]
  simp [Finset.sum_range_succ, fl] <;> omega

/-- Keys of the top cycle. -/
theorem key_top7 {k : ℕ} {q : Nat.Partition (7 * k + 5)} (hq : q ∈ topCycle7 k) :
    shapeKey q = (1, 7 * k + 5) ∨ shapeKey q = (2, 7 * k + 4) ∨ shapeKey q = (3, 7 * k + 3) ∨
    shapeKey q = (4, 7 * k + 2) ∨ shapeKey q = (5, 7 * k + 1) ∨
    shapeKey q = (2 + 2 * (k % 2), 3 + 7 * (k / 2) + 2 * (k % 2)) ∨
    shapeKey q = (3 + 2 * (k % 2), 2 + 7 * (k / 2) + 2 * (k % 2)) := by
  simp only [topCycle7, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [shapeKey_hook7, shapeKey_part1, shapeKey_part6, Prod.mk.injEq, true_and,
      and_true, or_true, true_or, not_true_eq_false, false_and, and_false, or_false, false_or, not_false_eq_true, and_self] <;> omega

theorem not_top7_of_key {k : ℕ} {p : Nat.Partition (7 * k + 5)}
    (h : shapeKey p ≠ (1, 7 * k + 5) ∧ shapeKey p ≠ (2, 7 * k + 4) ∧ shapeKey p ≠ (3, 7 * k + 3) ∧
      shapeKey p ≠ (4, 7 * k + 2) ∧ shapeKey p ≠ (5, 7 * k + 1) ∧
      shapeKey p ≠ (2 + 2 * (k % 2), 3 + 7 * (k / 2) + 2 * (k % 2)) ∧
      shapeKey p ≠ (3 + 2 * (k % 2), 2 + 7 * (k / 2) + 2 * (k % 2))) : p ∉ topCycle7 k := by
  intro hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rcases key_top7 hp with h' | h' | h' | h' | h' | h' | h' <;> contradiction

/-! ### Family M1 (`k` odd) -/

section M1

variable {k : ℕ} (hk : k % 2 = 1)
include hk

def m1u (k : ℕ) : ℕ := k / 2

theorem m1_s0 : (dlist 3 (fl [1, 7 * m1u k, 0]) (fl [0, 1, 0])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m1u; omega
theorem m1_s1 : (dlist 3 (fl [0, 7 * m1u k, 1]) (fl [0, 0, 0])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m1u; omega
theorem m1_s2 : (dlist 2 (fl [0, 7 * m1u k]) (fl [2, 3])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m1u; omega
theorem m1_s3 : (dlist 2 (fl [1, 3 + 7 * m1u k]) (fl [1, 0])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m1u; omega
theorem m1_s4 : (dlist 2 (fl [0, 1 + 7 * m1u k]) (fl [2, 2])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m1u; omega
theorem m1_s5 : (dlist 2 (fl [2, 3 + 7 * m1u k]) (fl [0, 0])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m1u; omega
theorem m1_s6 : (dlist 3 (fl [0, 7 * m1u k, 0]) (fl [0, 0, 1])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m1u; omega

/-- **Family M1**, in rank order `0, …, 6`. -/
def m1L : List (Nat.Partition (7 * k + 5)) :=
  [mk7 k 3 _ _ (m1_s0 hk), mk7 k 3 _ _ (m1_s1 hk), mk7 k 2 _ _ (m1_s2 hk), mk7 k 2 _ _ (m1_s3 hk),
    mk7 k 2 _ _ (m1_s4 hk), mk7 k 2 _ _ (m1_s5 hk), mk7 k 3 _ _ (m1_s6 hk)]

theorem m1_keys : (m1L hk).map shapeKey =
    [(4, 4 + 7 * m1u k), (3, 4 + 7 * m1u k), (7, 2 + 7 * m1u k), (3, 6 + 7 * m1u k),
      (6, 3 + 7 * m1u k), (2, 7 + 7 * m1u k), (4, 3 + 7 * m1u k)] := by
  simp only [m1L, List.map_cons, List.map_nil, key_mk7_2, key_mk7_3, List.cons.injEq,
    Prod.mk.injEq, true_and, and_true]
  omega

def m1C : RankPermM.Cyc 7 (7 * k + 5) where
  L := m1L hk
  nodup := by
    apply List.Nodup.of_map shapeKey
    rw [m1_keys hk]
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, Prod.mk.injEq, not_or, true_and, not_and, or_true, true_or, not_true_eq_false, false_and, and_false, or_false, false_or, not_false_eq_true, and_self]
    omega
  len := rfl
  res := by
    intro i hi
    simp only [m1L, List.length_cons, List.length_nil] at hi
    interval_cases i <;>
      simp only [m1L, List.getElem_cons_succ, List.getElem_cons_zero, rank_mk7_2, rank_mk7_3] <;>
      apply zmod7_eq <;> omega

theorem m1_fixed : ∀ p ∈ m1L hk, ¬ SD7 p := by
  intro p hp
  simp only [m1L, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  have hnb : ∀ (d : ℕ) (al bl : List ℕ), (∀ i < d, ¬ InBlock 7 (fl al i + fl bl i) (fl al i)) →
      ∀ i < d, ¬ InBlock 7 (fl al i + fl bl i) (fl al i) := fun _ _ _ h => h
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 3) (e := (1, 1, 0)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 0) (e := (0, 0, 0)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 8) (e := (3, 0, 0)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 8) (e := (3, 1, 3)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 8) (e := (3, 0, 1)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 8) (e := (3, 2, 3)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 0) (e := (0, 0, 0)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega

theorem m1_notTop : ∀ p ∈ m1L hk, p ∉ topCycle7 k := by
  intro p hp
  have hkey : shapeKey p ∈ (m1L hk).map shapeKey := List.mem_map_of_mem hp
  rw [m1_keys hk] at hkey
  apply not_top7_of_key
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hkey
  unfold m1u at hkey
  rcases hkey with h | h | h | h | h | h | h <;> rw [h] <;>
    simp only [ne_eq, Prod.mk.injEq] <;> omega

theorem m1_disj : ∀ p ∈ (m1C hk).L, ¬ (base7 k).dom p := by
  intro p hp h
  rcases h with h | h
  · exact m1_fixed hk p hp h
  · exact m1_notTop hk p hp h

end M1

/-! ### Families M2a and M2b (`k` even, `k ≥ 4`) -/

section M2

variable {k : ℕ} (hk : k % 2 = 0 ∧ 4 ≤ k)
include hk

def m2u (k : ℕ) : ℕ := (k - 4) / 2

theorem m2a_s0 : (dlist 3 (fl [1, 7 * m2u k, 7]) (fl [0, 1, 0])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m2u; omega
theorem m2a_s1 : (dlist 3 (fl [0, 10 + 7 * m2u k, 0]) (fl [1, 0, 1])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m2u; omega
theorem m2a_s2 : (dlist 3 (fl [0, 7 + 7 * m2u k, 0]) (fl [1, 3, 1])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m2u; omega
theorem m2a_s3 : (dlist 3 (fl [1, 10 + 7 * m2u k, 0]) (fl [0, 0, 1])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m2u; omega
theorem m2a_s4 : (dlist 3 (fl [0, 8 + 7 * m2u k, 0]) (fl [1, 2, 1])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m2u; omega
theorem m2a_s5 : (dlist 3 (fl [1, 10 + 7 * m2u k, 1]) (fl [0, 0, 0])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m2u; omega
theorem m2a_s6 : (dlist 3 (fl [0, 9 + 7 * m2u k, 0]) (fl [1, 1, 1])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m2u; omega

theorem m2b_s0 : (dlist 3 (fl [1, 7 + 7 * m2u k, 1]) (fl [0, 0, 2])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m2u; omega
theorem m2b_s1 : (dlist 3 (fl [0, 7 * m2u k, 8]) (fl [0, 0, 0])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m2u; omega
theorem m2b_s2 : (dlist 3 (fl [1, 7 + 7 * m2u k, 2]) (fl [0, 0, 1])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m2u; omega
theorem m2b_s3 : (dlist 3 (fl [0, 7 + 7 * m2u k, 0]) (fl [1, 0, 3])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m2u; omega
theorem m2b_s4 : (dlist 3 (fl [1, 7 + 7 * m2u k, 3]) (fl [0, 0, 0])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m2u; omega
theorem m2b_s5 : (dlist 3 (fl [1, 7 + 7 * m2u k, 0]) (fl [0, 0, 3])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m2u; omega
theorem m2b_s6 : (dlist 3 (fl [0, 7 * m2u k, 7]) (fl [0, 0, 1])).sum = 7 * k + 5 := by
  rw [dlist_sum]; simp [Finset.sum_range_succ, fl]; unfold m2u; omega

/-- **Family M2a** (a length-1 piece and a length-6 piece), in rank order `0, …, 6`. -/
def m2aL : List (Nat.Partition (7 * k + 5)) :=
  [mk7 k 3 _ _ (m2a_s0 hk), mk7 k 3 _ _ (m2a_s1 hk), mk7 k 3 _ _ (m2a_s2 hk),
    mk7 k 3 _ _ (m2a_s3 hk), mk7 k 3 _ _ (m2a_s4 hk), mk7 k 3 _ _ (m2a_s5 hk),
    mk7 k 3 _ _ (m2a_s6 hk)]

/-- **Family M2b** (a length-2 piece and a length-5 piece), in rank order `0, …, 6`. -/
def m2bL : List (Nat.Partition (7 * k + 5)) :=
  [mk7 k 3 _ _ (m2b_s0 hk), mk7 k 3 _ _ (m2b_s1 hk), mk7 k 3 _ _ (m2b_s2 hk),
    mk7 k 3 _ _ (m2b_s3 hk), mk7 k 3 _ _ (m2b_s4 hk), mk7 k 3 _ _ (m2b_s5 hk),
    mk7 k 3 _ _ (m2b_s6 hk)]

theorem m2a_keys : (m2aL hk).map shapeKey =
    [(4, 11 + 7 * m2u k), (5, 13 + 7 * m2u k), (8, 10 + 7 * m2u k), (4, 14 + 7 * m2u k),
      (7, 11 + 7 * m2u k), (3, 15 + 7 * m2u k), (6, 12 + 7 * m2u k)] := by
  simp only [m2aL, List.map_cons, List.map_nil, key_mk7_3, List.cons.injEq, Prod.mk.injEq, true_and,
    and_true]
  omega

theorem m2b_keys : (m2bL hk).map shapeKey =
    [(5, 12 + 7 * m2u k), (3, 11 + 7 * m2u k), (4, 13 + 7 * m2u k), (7, 10 + 7 * m2u k),
      (3, 14 + 7 * m2u k), (6, 11 + 7 * m2u k), (4, 10 + 7 * m2u k)] := by
  simp only [m2bL, List.map_cons, List.map_nil, key_mk7_3, List.cons.injEq, Prod.mk.injEq, true_and,
    and_true]
  omega

def m2aC : RankPermM.Cyc 7 (7 * k + 5) where
  L := m2aL hk
  nodup := by
    apply List.Nodup.of_map shapeKey
    rw [m2a_keys hk]
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, Prod.mk.injEq, not_or, true_and, not_and, or_true, true_or, not_true_eq_false, false_and, and_false, or_false, false_or, not_false_eq_true, and_self]
    omega
  len := rfl
  res := by
    intro i hi
    simp only [m2aL, List.length_cons, List.length_nil] at hi
    interval_cases i <;>
      simp only [m2aL, List.getElem_cons_succ, List.getElem_cons_zero, rank_mk7_3] <;>
      apply zmod7_eq <;> omega

def m2bC : RankPermM.Cyc 7 (7 * k + 5) where
  L := m2bL hk
  nodup := by
    apply List.Nodup.of_map shapeKey
    rw [m2b_keys hk]
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, Prod.mk.injEq, not_or, true_and, not_and, or_true, true_or, not_true_eq_false, false_and, and_false, or_false, false_or, not_false_eq_true, and_self]
    omega
  len := rfl
  res := by
    intro i hi
    simp only [m2bL, List.length_cons, List.length_nil] at hi
    interval_cases i <;>
      simp only [m2bL, List.getElem_cons_succ, List.getElem_cons_zero, rank_mk7_3] <;>
      apply zmod7_eq <;> omega

theorem m2a_fixed : ∀ p ∈ m2aL hk, ¬ SD7 p := by
  intro p hp
  simp only [m2aL, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 3) (e := (1, 1, 0)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 7) (e := (3, 0, 3)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 7) (e := (3, 0, 0)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 7) (e := (3, 1, 3)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 7) (e := (3, 0, 1)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 7) (e := (3, 1, 3)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 7) (e := (3, 0, 2)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega

theorem m2b_fixed : ∀ p ∈ m2bL hk, ¬ SD7 p := by
  intro p hp
  simp only [m2bL, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 1) (e := (0, 1, 0)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 0) (e := (0, 0, 0)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 1) (e := (0, 1, 0)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 1) (e := (0, 0, 0)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 1) (e := (0, 1, 0)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 1) (e := (0, 1, 0)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega
  · refine mk7_fixed _ _ _ rfl rfl (by norm_num) ?_ (M := 0) (e := (0, 0, 0)) ?_ ?_ (by decide) ?_
    · intro i hi; unfold InBlock; interval_cases i <;> simp [fl] <;> omega
    · intro _; unfold gMs pq; simp [sz, fl] <;> omega
    · intro _; unfold gE0 pq; simp [sz, fl] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, fl] <;> omega

theorem m2a_notTop : ∀ p ∈ m2aL hk, p ∉ topCycle7 k := by
  intro p hp
  have hkey : shapeKey p ∈ (m2aL hk).map shapeKey := List.mem_map_of_mem hp
  rw [m2a_keys hk] at hkey
  apply not_top7_of_key
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hkey
  unfold m2u at hkey
  rcases hkey with h | h | h | h | h | h | h <;> rw [h] <;>
    simp only [ne_eq, Prod.mk.injEq] <;> omega

theorem m2b_notTop : ∀ p ∈ m2bL hk, p ∉ topCycle7 k := by
  intro p hp
  have hkey : shapeKey p ∈ (m2bL hk).map shapeKey := List.mem_map_of_mem hp
  rw [m2b_keys hk] at hkey
  apply not_top7_of_key
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hkey
  unfold m2u at hkey
  rcases hkey with h | h | h | h | h | h | h <;> rw [h] <;>
    simp only [ne_eq, Prod.mk.injEq] <;> omega

theorem m2b_not_m2a : ∀ p ∈ m2bL hk, p ∉ m2aL hk := by
  intro p hp hp'
  have h1 : shapeKey p ∈ (m2bL hk).map shapeKey := List.mem_map_of_mem hp
  have h2 : shapeKey p ∈ (m2aL hk).map shapeKey := List.mem_map_of_mem hp'
  rw [m2b_keys hk] at h1
  rw [m2a_keys hk] at h2
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with h | h | h | h | h | h | h <;> rw [h] at h2 <;>
    simp only [Prod.mk.injEq] at h2 <;> omega

theorem m2a_disj : ∀ p ∈ (m2aC hk).L, ¬ (base7 k).dom p := by
  intro p hp h
  rcases h with h | h
  · exact m2a_fixed hk p hp h
  · exact m2a_notTop hk p hp h

theorem m2b_disj : ∀ p ∈ (m2bC hk).L, ¬ ((base7 k).addCycle (m2aC hk) (m2a_disj hk)).dom p := by
  intro p hp h
  rcases h with (h | h) | h
  · exact m2b_fixed hk p hp h
  · exact m2b_notTop hk p hp h
  · exact m2b_not_m2a hk p hp h

end M2

/-! ### All together -/

/-- **`starPerm7`, the top cycle and the `m = 7` carry cycles**, on the partitions of `7k + 5`. -/
def full7M (k : ℕ) : RankPermM 7 (7 * k + 5) :=
  if h1 : k % 2 = 1 then (base7 k).addCycle (m1C h1) (m1_disj h1)
  else if h2 : k % 2 = 0 ∧ 4 ≤ k then
    ((base7 k).addCycle (m2aC h2) (m2a_disj h2)).addCycle (m2bC h2) (m2b_disj h2)
  else base7 k

/-- **For every `n = 7k + 5`:** the combined rule is a permutation of order 7 that raises the
rank by 1 modulo 7 on what it moves; those partitions are equidistributed. -/
theorem full7M_equidistributed (k : ℕ) (x y : ZMod 7) :
    (Finset.univ.filter fun p : {p : Nat.Partition (7 * k + 5) // (full7M k).dom p} =>
        ((rank p.1 : ℤ) : ZMod 7) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition (7 * k + 5) // (full7M k).dom p} =>
        ((rank p.1 : ℤ) : ZMod 7) = y).card :=
  (full7M k).equidistributed x y

theorem full7M_pow (k : ℕ) : (full7M k).perm ^ 7 = 1 := (full7M k).pow

end OPAC001
