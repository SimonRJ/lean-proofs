/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Carry cycles between Durfee sizes 3 and 4 or 5, for `m = 5`

For `n = 5k + 4` and every `B ≥ 1`, `A ≥ 0` with `2A + 3B = k − 1`:

* the **source** is the partition with Durfee size 3, arm data `(0, 5A, 5B)` and no legs
  (rank `5A + 5B ≡ 0`);
* when `A = 2h`, the **destination** is a string of four partitions with Durfee size 4, arm data
  `(0, a₁, 5(B − 1), a₃)` and leg data `(0, b₁, 0, b₃)`, where
  `(a₁, b₁, a₃, b₃) = (1, 1, 1 + 5h, 0), (0, 2, 5h, 1), (2, 0, 1 + 5h, 0), (0, 2, 1 + 5h, 0)`
  (ranks `1, 2, 3, 4` modulo 5);
* when `A = 2h + 1`, it is a string of four partitions with Durfee size 5, arm data
  `(a₀, a₁, 5(B − 1), 1 + 5h, 0)` and leg data `(b₀, b₁, 0, 0, 0)`, where
  `(a₀, b₀, a₁, b₁) = (2, 1, 0, 1), (0, 3, 0, 1), (2, 1, 1, 0), (1, 2, 0, 1)`.

None of these is moved by `starPerm` or lies in the top cycle, and the cycles for different `B`
are disjoint. The product of the cycles, `carryPerm k`, is a permutation of order 5 that raises the
rank by 1 modulo 5 on what it moves; combined with `starPerm` and the top cycle it gives
`fullPermC k`. (The construction was proposed in an outside write-up; it is reconstructed and
proved here.)
-/
import OPAC001.TopCycleSeven

namespace OPAC001

open Finset

/-- A finitely supported sequence from a list. -/
def fl (l : List ℕ) : ℕ → ℕ := fun i => l.getD i 0

theorem supp_fl (l : List ℕ) : Supp l.length (fl l) := fun _ hi => List.getD_eq_default _ _ hi

/-! ### Parameters -/

/-- `A = (k − 1 − 3B)/2`. -/
def cA (k B : ℕ) : ℕ := (k - 1 - 3 * B) / 2
/-- `h = A / 2`. -/
def cH (k B : ℕ) : ℕ := cA k B / 2
/-- `B ≥ 1`, `3B + 1 ≤ k` and `k − 1 − 3B` even. -/
def CValid (k B : ℕ) : Prop := 1 ≤ B ∧ 3 * B + 1 ≤ k ∧ (k - 1 - 3 * B) % 2 = 0

instance (k B : ℕ) : Decidable (CValid k B) := by unfold CValid; infer_instance

/-! ### Data and sizes -/

def srcA (k B : ℕ) : ℕ → ℕ := fl [0, 5 * cA k B, 5 * B]
def d4A (B a1 a3 : ℕ) : ℕ → ℕ := fl [0, a1, 5 * (B - 1), a3]
def d4B (b1 b3 : ℕ) : ℕ → ℕ := fl [0, b1, 0, b3]
def d5A (k B a0 a1 : ℕ) : ℕ → ℕ := fl [a0, a1, 5 * (B - 1), 1 + 5 * cH k B, 0]
def d5B (b0 b1 : ℕ) : ℕ → ℕ := fl [b0, b1, 0, 0, 0]

theorem sum_src {k B : ℕ} (h : CValid k B) : (dlist 3 (srcA k B) zeroF).sum = 5 * k + 4 := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [dlist_sum]; simp [Finset.sum_range_succ, srcA, fl, zeroF]; unfold cA; omega

theorem sum_d4 {k B a1 b1 a3 b3 : ℕ} (h : CValid k B) (he : cA k B % 2 = 0) (h1 : a1 + b1 = 2)
    (h3 : a3 + b3 = 1 + 5 * cH k B) : (dlist 4 (d4A B a1 a3) (d4B b1 b3)).sum = 5 * k + 4 := by
  obtain ⟨hB1, hB2, hB3⟩ := h
  rw [dlist_sum]; simp [Finset.sum_range_succ, d4A, d4B, fl]; unfold cH cA at *; omega

theorem sum_d5 {k B a0 b0 a1 b1 : ℕ} (h : CValid k B) (he : cA k B % 2 = 1) (h0 : a0 + b0 = 3)
    (h1 : a1 + b1 = 1) : (dlist 5 (d5A k B a0 a1) (d5B b0 b1)).sum = 5 * k + 4 := by
  obtain ⟨hB1, hB2, hB3⟩ := h
  rw [dlist_sum]; simp [Finset.sum_range_succ, d5A, d5B, fl]; unfold cH cA at *; omega

/-- The source partition. -/
def csrc (k B : ℕ) (h : CValid k B) : Nat.Partition (5 * k + 4) :=
  ofData (srcA k B) zeroF (sum_src h)
/-- A destination partition with Durfee size 4. -/
def c4 (k B a1 b1 a3 b3 : ℕ) (hs : (dlist 4 (d4A B a1 a3) (d4B b1 b3)).sum = 5 * k + 4) :
    Nat.Partition (5 * k + 4) := ofData _ _ hs
/-- A destination partition with Durfee size 5. -/
def c5 (k B a0 b0 a1 b1 : ℕ) (hs : (dlist 5 (d5A k B a0 a1) (d5B b0 b1)).sum = 5 * k + 4) :
    Nat.Partition (5 * k + 4) := ofData _ _ hs

theorem supp_srcA (k B : ℕ) : Supp 3 (srcA k B) := supp_fl [0, 5 * cA k B, 5 * B]
theorem supp_d4A (B a1 a3 : ℕ) : Supp 4 (d4A B a1 a3) := supp_fl [0, a1, 5 * (B - 1), a3]
theorem supp_d4B (b1 b3 : ℕ) : Supp 4 (d4B b1 b3) := supp_fl [0, b1, 0, b3]
theorem supp_d5A (k B a0 a1 : ℕ) : Supp 5 (d5A k B a0 a1) :=
  supp_fl [a0, a1, 5 * (B - 1), 1 + 5 * cH k B, 0]
theorem supp_d5B (b0 b1 : ℕ) : Supp 5 (d5B b0 b1) := supp_fl [b0, b1, 0, 0, 0]

/-! ### A fixedness criterion for `m = 5` -/

theorem not_sd5_of {n d : ℕ} {a b : ℕ → ℕ} (p : Nat.Partition n) (hp : sortedParts p = dlist d a b)
    (ha : Supp d a) (hb : Supp d b)
    (hnb : ∀ i < d, ¬ InBlock 5 (a i + b i) (a i))
    (h2 : ∀ q, cand2 d q → ¬ sTable52.CM (gMs 5 2 (sz a b) q) (gE0 5 2 a b q))
    (h3 : ∀ q, cand3 d q → ¬ sTable53.CM (gMs 5 3 (sz a b) q) (gE0 5 3 a b q))
    (hc : ¬ CrystalAtO starOrder 5 d a b) : ¬ SD5 p := by
  unfold SD5 StarDomain BlockDomain GDomainS CrystalDomainO
  rw [hp, durf_dlist, armOf_dlist _ ha, legOf_dlist _ hb]
  refine not_or.2 ⟨fun ⟨i, hi, hb'⟩ => hnb i hi hb', not_or.2 ⟨?_, not_or.2 ⟨?_, ?_⟩⟩⟩
  · rintro ⟨-, -, q, hq, hQ⟩; exact h2 q hq hQ
  · rintro ⟨-, -, q, hq, hQ⟩; exact h3 q hq hQ
  · rintro ⟨hc', -⟩; exact hc hc'

theorem not_crystal_small5 {d : ℕ} {a b : ℕ → ℕ} (hnb : ∀ i < d, ¬ InBlock 5 (a i + b i) (a i))
    (hs : ∑ j ∈ range d, rr 5 a b j + 1 < 5) : ¬ CrystalAtO starOrder 5 d a b :=
  not_crystalAtO_of_small starOrder hnb (by rw [sum_rrO]; exact hs)

theorem not_crystal_of_sig {O : DOrder} {m d : ℕ} {a b : ℕ → ℕ}
    (h : (sigO O m d a b).1 + (sigO O m d a b).2 + 1 < m) : ¬ CrystalAtO O m d a b := by
  rintro ⟨-, hin⟩
  unfold InBlock at hin
  rw [Nat.div_eq_of_lt h] at hin; omega

theorem starOrd_five : starOrd 5 = [4, 1, 3, 0, 2] := by decide

theorem starOrder_σ5 (j : ℕ) : starOrder.σ 5 j = [4, 1, 3, 0, 2].getD j 0 := by
  show (starOrd 5).getD j 0 = _
  rw [starOrd_five]

/-! ### None of them is moved by `starPerm` -/

theorem csrc_fixed {k B : ℕ} (h : CValid k B) : ¬ SD5 (csrc k B h) := by
  have hB := h.1
  refine not_sd5_of _ (sortedParts_ofData _) (supp_srcA _ _) (supp_zeroF _) ?_ ?_ ?_ ?_
  · intro i hi; unfold InBlock
    interval_cases i <;> simp [srcA, fl, zeroF] <;> omega
  · intro q hq
    have : q = 0 := by unfold cand2 at hq; omega
    subst this
    have hM : gMs 5 2 (sz (srcA k B) zeroF) 0 = 0 := by
      unfold gMs pq; simp [sz, srcA, fl, zeroF]
    have hE : gE0 5 2 (srcA k B) zeroF 0 = (0, 0, 0) := by
      unfold gE0 pq; simp [sz, srcA, fl, zeroF]
    rw [hM, hE]; decide
  · intro q hq; unfold cand3 at hq; omega
  · refine not_crystal_small5 ?_ ?_
    · intro i hi; unfold InBlock
      interval_cases i <;> simp [srcA, fl, zeroF] <;> omega
    · simp [Finset.sum_range_succ, rr_apply, base, srcA, fl, zeroF]; omega

theorem c4_fixed {k B a1 b1 a3 b3 : ℕ} (hs : (dlist 4 (d4A B a1 a3) (d4B b1 b3)).sum = 5 * k + 4)
    (hB : 1 ≤ B) (h1 : a1 + b1 = 2) (h3 : a3 + b3 = 1 + 5 * cH k B) (hb3 : b3 ≤ 1)
    (hCM : ¬ sTable52.CM 4 (1, a1, a3 - 5 * cH k B)) : ¬ SD5 (c4 k B a1 b1 a3 b3 hs) := by
  have hnb : ∀ i < 4, ¬ InBlock 5 (d4A B a1 a3 i + d4B b1 b3 i) (d4A B a1 a3 i) := by
    intro i hi; unfold InBlock
    interval_cases i <;> simp [d4A, d4B, fl] <;> omega
  refine not_sd5_of _ (sortedParts_ofData _) (supp_d4A _ _ _) (supp_d4B _ _) hnb ?_ ?_ ?_
  · intro q hq
    have : q = 1 := by unfold cand2 at hq; omega
    subst this
    have hM : gMs 5 2 (sz (d4A B a1 a3) (d4B b1 b3)) 1 = 4 := by
      unfold gMs pq; simp [sz, d4A, d4B, fl] <;> omega
    have hE : gE0 5 2 (d4A B a1 a3) (d4B b1 b3) 1 = (1, a1, a3 - 5 * cH k B) := by
      unfold gE0 pq; simp [sz, d4A, d4B, fl]
      all_goals first | omega | exact triple_eq (by omega) (by omega) (by omega)
    rw [hM, hE]; exact hCM
  · intro q hq
    have : q = 0 := by unfold cand3 at hq; omega
    subst this
    have hM : gMs 5 3 (sz (d4A B a1 a3) (d4B b1 b3)) 0 = 0 := by
      unfold gMs pq; simp [sz, d4A, d4B, fl] <;> omega
    have hE : gE0 5 3 (d4A B a1 a3) (d4B b1 b3) 0 = (0, 0, 0) := by
      unfold gE0 pq; simp [sz, d4A, d4B, fl]
      all_goals first | omega | exact triple_eq (by omega) (by omega) (by omega)
    rw [hM, hE]; decide
  · refine not_crystal_small5 hnb ?_
    simp [Finset.sum_range_succ, rr_apply, base, d4A, d4B, fl]; omega

theorem c5_fixed {k B a0 b0 a1 b1 : ℕ} (hs : (dlist 5 (d5A k B a0 a1) (d5B b0 b1)).sum = 5 * k + 4)
    (hB : 1 ≤ B) (h0 : a0 + b0 = 3) (h1 : a1 + b1 = 1) (hb0 : 1 ≤ b0) :
    ¬ SD5 (c5 k B a0 b0 a1 b1 hs) := by
  have ha0 : a0 ≤ 2 := by omega
  have ha1 : a1 ≤ 1 := by omega
  have hnb : ∀ i < 5, ¬ InBlock 5 (d5A k B a0 a1 i + d5B b0 b1 i) (d5A k B a0 a1 i) := by
    intro i hi; unfold InBlock
    interval_cases i <;> simp [d5A, d5B, fl] <;> omega
  refine not_sd5_of _ (sortedParts_ofData _) (supp_d5A _ _ _ _) (supp_d5B _ _) hnb ?_ ?_ ?_
  · intro q hq
    have : q = 1 := by unfold cand2 at hq; omega
    subst this
    have hM : gMs 5 2 (sz (d5A k B a0 a1) (d5B b0 b1)) 1 = 3 := by
      unfold gMs pq; simp [sz, d5A, d5B, fl] <;> omega
    have hE : gE0 5 2 (d5A k B a0 a1) (d5B b0 b1) 1 = (1, a1, 1) := by
      unfold gE0 pq; simp [sz, d5A, d5B, fl]
      all_goals first | omega | exact triple_eq (by omega) (by omega) (by omega)
    rw [hM, hE]; interval_cases a1 <;> decide
  · intro q hq
    have : q = 0 := by unfold cand3 at hq; omega
    subst this
    have hM : gMs 5 3 (sz (d5A k B a0 a1) (d5B b0 b1)) 0 = 3 := by
      unfold gMs pq; simp [sz, d5A, d5B, fl] <;> omega
    have hE : gE0 5 3 (d5A k B a0 a1) (d5B b0 b1) 0 = (0, a0, 0) := by
      unfold gE0 pq; simp [sz, d5A, d5B, fl]
      all_goals first | omega | exact triple_eq (by omega) (by omega) (by omega)
    rw [hM, hE]; interval_cases a0 <;> decide
  · apply not_crystal_of_sig
    have hr : ∀ j < 5, rrO starOrder 5 5 (d5A k B a0 a1) (d5B b0 b1) j = fl [0, 1, 1, 3, 0] j := by
      intro j hj
      unfold rrO; rw [starOrder_σ5, rr_apply]; unfold base
      interval_cases j <;> simp [d5A, d5B, fl] <;> omega
    have hc : ∀ j < 5, ccO starOrder 5 5 (d5A k B a0 a1) (d5B b0 b1) j = fl [0, a1, 1, a0, 0] j := by
      intro j hj
      rw [ccO_apply, starOrder_σ5, cc_apply]; unfold base
      interval_cases j <;> simp [d5A, d5B, fl] <;> omega
    unfold sigO
    rw [scan_congr₂ hr hc]
    interval_cases a0 <;> interval_cases a1 <;> decide

/-! ### The cycles -/

theorem he1 {k B : ℕ} (he : ¬ cA k B % 2 = 0) : cA k B % 2 = 1 := by omega

/-- The carry cycle for `A` even, in rank order `0, 1, 2, 3, 4`. -/
def cyc4 (k B : ℕ) (h : CValid k B) (he : cA k B % 2 = 0) : List (Nat.Partition (5 * k + 4)) :=
  [csrc k B h,
    c4 k B 1 1 (1 + 5 * cH k B) 0 (sum_d4 h he rfl (by omega)),
    c4 k B 0 2 (5 * cH k B) 1 (sum_d4 h he rfl (by omega)),
    c4 k B 2 0 (1 + 5 * cH k B) 0 (sum_d4 h he rfl (by omega)),
    c4 k B 0 2 (1 + 5 * cH k B) 0 (sum_d4 h he rfl (by omega))]

/-- The carry cycle for `A` odd, in rank order `0, 1, 2, 3, 4`. -/
def cyc5 (k B : ℕ) (h : CValid k B) (he : cA k B % 2 = 1) : List (Nat.Partition (5 * k + 4)) :=
  [csrc k B h,
    c5 k B 2 1 0 1 (sum_d5 h he rfl rfl),
    c5 k B 0 3 0 1 (sum_d5 h he rfl rfl),
    c5 k B 2 1 1 0 (sum_d5 h he rfl rfl),
    c5 k B 1 2 0 1 (sum_d5 h he rfl rfl)]

/-- **The carry cycle for `B`** (empty when `B` is not admissible). -/
def cycL (k B : ℕ) : List (Nat.Partition (5 * k + 4)) :=
  if h : CValid k B then (if he : cA k B % 2 = 0 then cyc4 k B h he else cyc5 k B h (he1 he))
  else []

/-! ### Ranks -/

theorem zmod5_eq {x : ℤ} {r : ℕ} (h : (x - r) % 5 = 0) : (x : ZMod 5) = (r : ZMod 5) := by
  have h0 : ((x - r : ℤ) : ZMod 5) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_of_emod_eq_zero h)
  push_cast at h0
  exact sub_eq_zero.1 h0

theorem rank_csrc {k B : ℕ} (h : CValid k B) : ((rank (csrc k B h) : ℤ) : ZMod 5) = ((0 : ℕ) : ZMod 5) := by
  unfold csrc; rw [rank_ofData]; apply zmod5_eq
  simp [Finset.sum_range_succ, srcA, fl, zeroF] <;> omega

theorem rank_c4 {k B a1 b1 a3 b3 : ℕ} (hs : (dlist 4 (d4A B a1 a3) (d4B b1 b3)).sum = 5 * k + 4) :
    rank (c4 k B a1 b1 a3 b3 hs) = ((a1 + 5 * (B - 1) + a3 : ℕ) : ℤ) - ((b1 + b3 : ℕ) : ℤ) := by
  unfold c4; rw [rank_ofData]; simp [Finset.sum_range_succ, d4A, d4B, fl]

theorem rank_c5 {k B a0 b0 a1 b1 : ℕ} (hs : (dlist 5 (d5A k B a0 a1) (d5B b0 b1)).sum = 5 * k + 4) :
    rank (c5 k B a0 b0 a1 b1 hs) =
      ((a0 + a1 + 5 * (B - 1) + (1 + 5 * cH k B) : ℕ) : ℤ) - ((b0 + b1 : ℕ) : ℤ) := by
  unfold c5; rw [rank_ofData]; simp [Finset.sum_range_succ, d5A, d5B, fl] <;> ring

theorem cyc4_res {k B : ℕ} (h : CValid k B) (he : cA k B % 2 = 0) (i : ℕ)
    (hi : i < (cyc4 k B h he).length) :
    ((rank (cyc4 k B h he)[i] : ℤ) : ZMod 5) = (i : ZMod 5) := by
  have hB := h.1
  simp only [cyc4, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact rank_csrc h
  all_goals
    simp only [cyc4, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [rank_c4]; apply zmod5_eq; omega

theorem cyc5_res {k B : ℕ} (h : CValid k B) (he : cA k B % 2 = 1) (i : ℕ)
    (hi : i < (cyc5 k B h he).length) :
    ((rank (cyc5 k B h he)[i] : ℤ) : ZMod 5) = (i : ZMod 5) := by
  have hB := h.1
  simp only [cyc5, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact rank_csrc h
  all_goals
    simp only [cyc5, List.getElem_cons_succ, List.getElem_cons_zero]
    rw [rank_c5]; apply zmod5_eq; omega

/-! ### Distinctness -/

def plen {n : ℕ} (p : Nat.Partition n) : ℕ := (sortedParts p).length

theorem plen_csrc {k B : ℕ} (h : CValid k B) : plen (csrc k B h) = 3 := by
  unfold plen csrc; rw [sortedParts_ofData, dlist_length]; simp [Finset.sum_range_succ, zeroF]
theorem plen_c4 {k B a1 b1 a3 b3 : ℕ} (hs : (dlist 4 (d4A B a1 a3) (d4B b1 b3)).sum = 5 * k + 4) :
    plen (c4 k B a1 b1 a3 b3 hs) = 4 + (b1 + b3) := by
  unfold plen c4; rw [sortedParts_ofData, dlist_length]; simp [Finset.sum_range_succ, d4B, fl]
theorem plen_c5 {k B a0 b0 a1 b1 : ℕ} (hs : (dlist 5 (d5A k B a0 a1) (d5B b0 b1)).sum = 5 * k + 4) :
    plen (c5 k B a0 b0 a1 b1 hs) = 5 + (b0 + b1) := by
  unfold plen c5; rw [sortedParts_ofData, dlist_length]; simp [Finset.sum_range_succ, d5B, fl]

theorem cyc4_nodup {k B : ℕ} (h : CValid k B) (he : cA k B % 2 = 0) : (cyc4 k B h he).Nodup := by
  apply List.Nodup.of_map plen
  simp only [cyc4, List.map_cons, List.map_nil, plen_csrc, plen_c4]
  decide

theorem cyc5_nodup {k B : ℕ} (h : CValid k B) (he : cA k B % 2 = 1) : (cyc5 k B h he).Nodup := by
  apply List.Nodup.of_map plen
  simp only [cyc5, List.map_cons, List.map_nil, plen_csrc, plen_c5]
  decide

/-! ### Shape facts: fixed by `starPerm`, outside the top cycle, and `B` recovered -/

/-- Recovers `B` from any member of the cycle for `B`. -/
def ckey {n : ℕ} (p : Nat.Partition n) : ℕ :=
  (armOf (sortedParts p) 2 + legOf (sortedParts p) 2) / 5 +
    (if durf (sortedParts p) = 3 then 0 else 1)

/-- Everything in the top cycle has Durfee size at most 3 and no column of height 3. -/
def TopShape {n : ℕ} (p : Nat.Partition n) : Prop :=
  durf (sortedParts p) ≤ 3 ∧ armOf (sortedParts p) 2 = 0

theorem topShape_of_top {k : ℕ} {p : Nat.Partition (5 * k + 4)} (hp : p ∈ topCycle k) :
    TopShape p := by
  simp only [topCycle, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  have hhook : ∀ j (hj : j ≤ 3), TopShape (hookP k j hj) := fun j hj => by
    unfold TopShape hookP
    rw [sortedParts_ofData, durf_dlist, armOf_dlist _ (supp_hookA _ _)]
    exact ⟨by norm_num, by simp [hookA]⟩
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · unfold TopShape partP
    rw [sortedParts_ofData, durf_dlist, armOf_dlist _ (supp_partA _)]
    exact ⟨by unfold partD; split_ifs <;> norm_num, by simp [partA, twoA]⟩
  all_goals exact hhook _ _

/-- What every member of a carry cycle satisfies. -/
structure CMem {k : ℕ} (B : ℕ) (p : Nat.Partition (5 * k + 4)) : Prop where
  fixed : ¬ SD5 p
  notTop : ¬ TopShape p
  key : ckey p = B

theorem cmem_csrc {k B : ℕ} (h : CValid k B) : CMem B (csrc k B h) := by
  have hB := h.1
  refine ⟨csrc_fixed h, ?_, ?_⟩
  · unfold TopShape csrc
    rw [sortedParts_ofData, durf_dlist, armOf_dlist _ (supp_srcA _ _)]
    simp [srcA, fl]; omega
  · unfold ckey csrc
    rw [sortedParts_ofData, durf_dlist, armOf_dlist _ (supp_srcA _ _), legOf_dlist _ (supp_zeroF _)]
    simp [srcA, fl, zeroF]

theorem cmem_c4 {k B a1 b1 a3 b3 : ℕ} (hs : (dlist 4 (d4A B a1 a3) (d4B b1 b3)).sum = 5 * k + 4)
    (hB : 1 ≤ B) (h1 : a1 + b1 = 2) (h3 : a3 + b3 = 1 + 5 * cH k B) (hb3 : b3 ≤ 1)
    (hCM : ¬ sTable52.CM 4 (1, a1, a3 - 5 * cH k B)) : CMem B (c4 k B a1 b1 a3 b3 hs) := by
  refine ⟨c4_fixed hs hB h1 h3 hb3 hCM, ?_, ?_⟩
  · unfold TopShape c4; rw [sortedParts_ofData, durf_dlist]; omega
  · unfold ckey c4
    rw [sortedParts_ofData, durf_dlist, armOf_dlist _ (supp_d4A _ _ _), legOf_dlist _ (supp_d4B _ _)]
    simp [d4A, d4B, fl]; omega

theorem cmem_c5 {k B a0 b0 a1 b1 : ℕ} (hs : (dlist 5 (d5A k B a0 a1) (d5B b0 b1)).sum = 5 * k + 4)
    (hB : 1 ≤ B) (h0 : a0 + b0 = 3) (h1 : a1 + b1 = 1) (hb0 : 1 ≤ b0) :
    CMem B (c5 k B a0 b0 a1 b1 hs) := by
  refine ⟨c5_fixed hs hB h0 h1 hb0, ?_, ?_⟩
  · unfold TopShape c5; rw [sortedParts_ofData, durf_dlist]; omega
  · unfold ckey c5
    rw [sortedParts_ofData, durf_dlist, armOf_dlist _ (supp_d5A _ _ _ _), legOf_dlist _ (supp_d5B _ _)]
    simp [d5A, d5B, fl]; omega

theorem cmem_of_mem {k B : ℕ} {p : Nat.Partition (5 * k + 4)} (hp : p ∈ cycL k B) : CMem B p := by
  unfold cycL at hp
  split_ifs at hp with h he
  · have hB := h.1
    simp only [cyc4, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact cmem_csrc h
    · exact cmem_c4 _ hB rfl (by omega) (by omega) (by rw [show 1 + 5 * cH k B - 5 * cH k B = 1 by omega]; decide)
    · exact cmem_c4 _ hB rfl (by omega) (by omega) (by rw [show 5 * cH k B - 5 * cH k B = 0 by omega]; decide)
    · exact cmem_c4 _ hB rfl (by omega) (by omega) (by rw [show 1 + 5 * cH k B - 5 * cH k B = 1 by omega]; decide)
    · exact cmem_c4 _ hB rfl (by omega) (by omega) (by rw [show 1 + 5 * cH k B - 5 * cH k B = 1 by omega]; decide)
  · have hB := h.1
    simp only [cyc5, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact cmem_csrc h
    all_goals exact cmem_c5 _ hB rfl rfl (by norm_num)
  · simp at hp

theorem valid_of_mem {k B : ℕ} {p : Nat.Partition (5 * k + 4)} (hp : p ∈ cycL k B) : CValid k B := by
  unfold cycL at hp; split_ifs at hp with h <;> first | exact h | cases hp

theorem cycL_nodup (k B : ℕ) : (cycL k B).Nodup := by
  unfold cycL; split_ifs with h he
  · exact cyc4_nodup h he
  · exact cyc5_nodup h _
  · exact List.nodup_nil

theorem cycL_length {k B : ℕ} (h : CValid k B) : (cycL k B).length = 5 := by
  unfold cycL; rw [dif_pos h]; split_ifs <;> rfl

theorem cycL_res {k B : ℕ} (i : ℕ) (hi : i < (cycL k B).length) :
    ((rank (cycL k B)[i] : ℤ) : ZMod 5) = (i : ZMod 5) := by
  unfold cycL at hi ⊢
  split_ifs with h he
  · exact cyc4_res h he i (by simpa [h, he] using hi)
  · exact cyc5_res h _ i (by simpa [h, he] using hi)
  · simp [h] at hi

theorem rank_formPerm_cycL {k B : ℕ} {p : Nat.Partition (5 * k + 4)} (hp : p ∈ cycL k B) :
    ((rank ((cycL k B).formPerm p) : ℤ) : ZMod 5) = ((rank p : ℤ) : ZMod 5) + 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  rw [List.formPerm_apply_getElem _ (cycL_nodup k B), cycL_res, cycL_res]
  have h5 := cycL_length (valid_of_mem hp)
  rw [h5] at hi ⊢
  interval_cases i <;> decide

/-! ### Products of disjoint permutations -/

section prod

variable {α : Type*} (f : ℕ → Equiv.Perm α) (C : ℕ → α → Prop)

theorem prod_apply_of_none (hfix : ∀ B x, ¬ C B x → f B x = x) :
    ∀ (Bs : List ℕ) (x : α), (∀ B ∈ Bs, ¬ C B x) → (Bs.map f).prod x = x
  | [], _, _ => rfl
  | B0 :: rest, x, h => by
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      prod_apply_of_none hfix rest x (fun B hB => h B (List.mem_cons.2 (Or.inr hB))),
      hfix B0 x (h B0 (List.mem_cons.2 (Or.inl rfl)))]

theorem prod_apply_of_mem (hfix : ∀ B x, ¬ C B x → f B x = x) (hmem : ∀ B x, C B x → C B (f B x))
    (hdisj : ∀ B B' x, C B x → C B' x → B = B') :
    ∀ (Bs : List ℕ), Bs.Nodup → ∀ {B : ℕ} {x : α}, B ∈ Bs → C B x → (Bs.map f).prod x = f B x
  | [], _, _, _, hB, _ => by cases hB
  | B0 :: rest, hnd, B, x, hB, hx => by
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    have hB0 : B0 ∉ rest := (List.nodup_cons.1 hnd).1
    rcases List.mem_cons.1 hB with rfl | hB'
    · rw [prod_apply_of_none f C hfix rest x (fun B' hB' hc => hB0 (by
        rw [hdisj _ _ _ hx hc]; exact hB'))]
    · rw [prod_apply_of_mem hfix hmem hdisj rest (List.nodup_cons.1 hnd).2 hB' hx]
      refine hfix B0 _ fun hc => hB0 ?_
      rw [hdisj _ _ _ hc (hmem B x hx)]; exact hB'

end prod

/-! ### The carry permutation -/

/-- **The carry permutation** on the partitions of `5k + 4`: the product of the carry cycles. -/
def carryPerm (k : ℕ) : Equiv.Perm (Nat.Partition (5 * k + 4)) :=
  ((List.range (k + 1)).map fun B => (cycL k B).formPerm).prod

/-- Where the carry permutation acts. -/
def CD {k : ℕ} (p : Nat.Partition (5 * k + 4)) : Prop := ∃ B, p ∈ cycL k B

theorem cd_iff {k : ℕ} (p : Nat.Partition (5 * k + 4)) :
    CD p ↔ ∃ B ∈ Finset.range (k + 1), p ∈ cycL k B := by
  constructor
  · rintro ⟨B, hB⟩
    have := (valid_of_mem hB).2.1
    exact ⟨B, Finset.mem_range.2 (by omega), hB⟩
  · rintro ⟨B, -, hB⟩; exact ⟨B, hB⟩

instance {k : ℕ} : DecidablePred (CD (k := k)) := fun p => decidable_of_iff _ (cd_iff p).symm

theorem cyc_disj {k : ℕ} (B B' : ℕ) (x : Nat.Partition (5 * k + 4)) (h : x ∈ cycL k B)
    (h' : x ∈ cycL k B') : B = B' := by
  rw [← (cmem_of_mem h).key, (cmem_of_mem h').key]

theorem carry_of_mem {k B : ℕ} {p : Nat.Partition (5 * k + 4)} (hp : p ∈ cycL k B) :
    carryPerm k p = (cycL k B).formPerm p := by
  have := (valid_of_mem hp).2.1
  exact prod_apply_of_mem (fun B => (cycL k B).formPerm) (fun B x => x ∈ cycL k B)
    (fun _ _ hx => List.formPerm_apply_of_not_mem hx) (fun _ _ hx => List.formPerm_apply_mem_of_mem hx)
    cyc_disj _ List.nodup_range (List.mem_range.2 (by omega)) hp

theorem carry_of_not {k : ℕ} {p : Nat.Partition (5 * k + 4)} (h : ¬ CD p) : carryPerm k p = p :=
  prod_apply_of_none (fun B => (cycL k B).formPerm) (fun B x => x ∈ cycL k B)
    (fun _ _ hx => List.formPerm_apply_of_not_mem hx) _ _ (fun B _ hB => h ⟨B, hB⟩)

theorem carry_mem {k B : ℕ} {p : Nat.Partition (5 * k + 4)} (hp : p ∈ cycL k B) :
    carryPerm k p ∈ cycL k B := by
  rw [carry_of_mem hp]; exact List.formPerm_apply_mem_of_mem hp

theorem rank_carryPerm {k : ℕ} {p : Nat.Partition (5 * k + 4)} (h : CD p) :
    ((rank (carryPerm k p) : ℤ) : ZMod 5) = ((rank p : ℤ) : ZMod 5) + 1 := by
  obtain ⟨B, hB⟩ := h
  rw [carry_of_mem hB]; exact rank_formPerm_cycL hB

theorem cycL_pow {k B : ℕ} (h : CValid k B) : (cycL k B).formPerm ^ 5 = 1 := by
  have := List.formPerm_pow_length_eq_one_of_nodup (l := cycL k B) (cycL_nodup k B)
  rwa [cycL_length h] at this

theorem not_full5_of_cd {k : ℕ} {p : Nat.Partition (5 * k + 4)} (h : CD p) : ¬ FullDomain5 p := by
  obtain ⟨B, hB⟩ := h
  have hc := cmem_of_mem hB
  rintro (hs | ht)
  · exact hc.fixed hs
  · exact hc.notTop (topShape_of_top ht)

/-! ### All together: `starPerm`, the top cycle and the carry cycles -/

/-- **`starPerm`, then the top cycle, then the carry cycles**, on the partitions of `5k + 4`. -/
def fullPermC (k : ℕ) : Equiv.Perm (Nat.Partition (5 * k + 4)) := (fullPerm5 k).trans (carryPerm k)

theorem fullPermC_apply (k : ℕ) (p : Nat.Partition (5 * k + 4)) :
    fullPermC k p = carryPerm k (fullPerm5 k p) := by
  unfold fullPermC; exact Equiv.trans_apply _ _ _

def FullDomainC {k : ℕ} (p : Nat.Partition (5 * k + 4)) : Prop := FullDomain5 p ∨ CD p

instance {k : ℕ} : DecidablePred (FullDomainC (k := k)) := fun p =>
  inferInstanceAs (Decidable (FullDomain5 p ∨ CD p))

theorem fullC_of_full5 (k : ℕ) {p : Nat.Partition (5 * k + 4)} (h : FullDomain5 p) :
    fullPermC k p = fullPerm5 k p := by
  rw [fullPermC_apply]
  exact carry_of_not fun hc => not_full5_of_cd hc ((fullDomain5_iff k p).1 h)

theorem fullC_of_cd (k : ℕ) {p : Nat.Partition (5 * k + 4)} (h : CD p) :
    fullPermC k p = carryPerm k p := by
  rw [fullPermC_apply, full5_of_not k (not_full5_of_cd h)]

theorem fullC_of_not (k : ℕ) {p : Nat.Partition (5 * k + 4)} (h : ¬ FullDomainC p) :
    fullPermC k p = p := by
  have h1 : ¬ FullDomain5 p := fun hh => h (Or.inl hh)
  have h2 : ¬ CD p := fun hh => h (Or.inr hh)
  rw [fullPermC_apply, full5_of_not k h1, carry_of_not h2]

theorem fullDomainC_iff (k : ℕ) (p : Nat.Partition (5 * k + 4)) :
    FullDomainC p ↔ FullDomainC (fullPermC k p) := by
  constructor
  · rintro (h | h)
    · rw [fullC_of_full5 k h]; exact Or.inl ((fullDomain5_iff k p).1 h)
    · rw [fullC_of_cd k h]
      obtain ⟨B, hB⟩ := h
      exact Or.inr ⟨B, carry_mem hB⟩
  · intro h; by_contra hp; rw [fullC_of_not k hp] at h; exact hp h

theorem rank_fullPermC (k : ℕ) {p : Nat.Partition (5 * k + 4)} (h : FullDomainC p) :
    ((rank (fullPermC k p) : ℤ) : ZMod 5) = ((rank p : ℤ) : ZMod 5) + 1 := by
  rcases h with h | h
  · rw [fullC_of_full5 k h]; exact rank_fullPerm5 k h
  · rw [fullC_of_cd k h]; exact rank_carryPerm h

theorem fullPermC_pow (k : ℕ) : fullPermC k ^ 5 = 1 := by
  refine Equiv.ext fun p => ?_
  rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
  by_cases hf : FullDomain5 p
  · rw [iterate_agree (f := fullPerm5 k) (g := fullPermC k) (P := FullDomain5)
      (fun x hx => fullC_of_full5 k hx) (fun x hx => (fullDomain5_iff k x).1 hx) hf 5,
      Equiv.Perm.iterate_eq_pow, fullPerm5_pow, Equiv.Perm.one_apply]
  by_cases hc : CD p
  · obtain ⟨B, hB⟩ := hc
    rw [iterate_agree (f := (cycL k B).formPerm) (g := fullPermC k) (P := fun x => x ∈ cycL k B)
      (fun x hx => by rw [fullC_of_cd k ⟨B, hx⟩, carry_of_mem hx])
      (fun x hx => List.formPerm_apply_mem_of_mem hx) hB 5,
      Equiv.Perm.iterate_eq_pow, cycL_pow (valid_of_mem hB), Equiv.Perm.one_apply]
  · have hn : ¬ FullDomainC p := by rintro (h | h) <;> contradiction
    have key : ∀ j, (fullPermC k)^[j] p = p := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, fullC_of_not k hn]
    exact key 5

/-- **For every `n = 5k + 4`:** `starPerm`, the top cycle and the carry cycles together form an
explicit permutation of order 5 that raises Dyson's rank by 1 modulo 5 on the partitions they
move; those partitions are equidistributed. -/
theorem fullC_five_equidistributed (k : ℕ) (x y : ZMod 5) :
    (Finset.univ.filter fun p : {p : Nat.Partition (5 * k + 4) // FullDomainC p} =>
        ((rank p.1 : ℤ) : ZMod 5) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition (5 * k + 4) // FullDomainC p} =>
        ((rank p.1 : ℤ) : ZMod 5) = y).card := by
  let σ : Equiv.Perm {p : Nat.Partition (5 * k + 4) // FullDomainC p} :=
    (fullPermC k).subtypePerm (fullDomainC_iff k)
  have hσ : ∀ q, ((rank (σ q).1 : ℤ) : ZMod 5) = ((rank q.1 : ℤ) : ZMod 5) + 1 := fun q => by
    simp only [σ, Equiv.Perm.subtypePerm_apply]
    exact rank_fullPermC k q.2
  have := card_fiber_eq_of_perm
    (fun p : {p : Nat.Partition (5 * k + 4) // FullDomainC p} => ((rank p.1 : ℤ) : ZMod 5)) σ hσ x y
  exact this

end OPAC001
