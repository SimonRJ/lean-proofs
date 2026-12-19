/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# The first cross-size cycle families for `m = 7`, and the combined rule

After `starPerm7`, the top cycle and the same-size cycles (Durfee size ≤ 5), the leftovers form
a boundary-splitting cascade. `G` is the Durfee-3 defect with remainders `(1, 0, 3)` and ranks
`2, 3, 4, 5`; `T₃` and `T₄` are the trios with ranks `0, 1, 6` at Durfee sizes 3 and 4.

* `famM1`: `T₃(u, 0)` with the Durfee-2 piece (family M1, now as a `Fam`);
* `famF1`: `G(t₁ + 1, t₂)` with `T₃(t₁, t₂ + 1)`;
* `famF2`: `G(0, t₂)` with `T₄(t₂)`;
* `famF3`, `famF4a`, `famF4b`: the Durfee-4 and Durfee-5 defects of corner sizes 26 and 33, the
  Durfee-5 points taken with no blocks of part size 5.

`casc7 k` joins all of these with `starPerm7`, the top cycle and the same-size cycles. It matches
every partition of `7k + 5` for `n ≤ 33` (checked by computer; Lean proves it is a permutation of
order 7 with rank +1 on its domain, for every `k`).
-/
import OPAC001.CrossFamSeven

namespace OPAC001
namespace InertSeven

/-! ### The top cycle's region codes -/

def topCodes : List ℕ := [1401, 1301, 1201, 1101, 1001, 202, 90302, 102, 80302]

set_option maxRecDepth 10000 in
theorem top7_code {k : ℕ} {p : Nat.Partition (7 * k + 5)} (hp : p ∈ topCycle7 k) :
    codeOf (durf (sortedParts p)) (armOf (sortedParts p)) (legOf (sortedParts p)) ∈ topCodes := by
  simp only [topCycle7, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  have hhook : ∀ j (hj : j ≤ 4), codeOf (durf (sortedParts (hook7 k j hj)))
      (armOf (sortedParts (hook7 k j hj))) (legOf (sortedParts (hook7 k j hj))) ∈ topCodes := by
    intro j hj
    unfold hook7
    rw [sortedParts_ofData, durf_dlist, armOf_dlist _ (supp_hookA _ _), legOf_dlist _ (supp_hookB _)]
    rw [codeOf_congr (a' := fl [4 - j]) (b' := fl [j]) (fun i hi => by
      obtain rfl : i = 0 := by omega
      simp only [hookA_zero, hookB_zero, fl, List.getD_cons_zero]; omega)]
    interval_cases j <;> decide
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hhook _ _
  · unfold part1
    rw [sortedParts_ofData, durf_dlist, armOf_dlist _ (show Supp 2 (p1A k) from supp_f2 _ _),
      legOf_dlist _ (show Supp 2 (p1B k) from supp_f2 _ _)]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [codeOf_congr (a' := fl [1, 0]) (b' := fl [0, 0]) (fun i hi => by
        interval_cases i <;> simp [p1A, p1B, fl, h] <;> omega)]
      decide
    · rw [codeOf_congr (a' := fl [0, 3]) (b' := fl [2, 0]) (fun i hi => by
        interval_cases i <;> simp [p1A, p1B, fl, h] <;> omega)]
      decide
  · exact hhook _ _
  · exact hhook _ _
  · exact hhook _ _
  · exact hhook _ _
  · unfold part6
    rw [sortedParts_ofData, durf_dlist, armOf_dlist _ (show Supp 2 (p6A k) from supp_f2 _ _),
      legOf_dlist _ (show Supp 2 (p6B k) from supp_f2 _ _)]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [codeOf_congr (a' := fl [0, 0]) (b' := fl [1, 0]) (fun i hi => by
        interval_cases i <;> simp [p6A, p6B, fl, h] <;> omega)]
      decide
    · rw [codeOf_congr (a' := fl [0, 2]) (b' := fl [2, 1]) (fun i hi => by
        interval_cases i <;> simp [p6A, p6B, fl, h] <;> omega)]
      decide

theorem not_top_of_famDom {F : Fam} (hk : ∀ i < 7, F.key i ∉ topCodes) {k : ℕ}
    {p : Nat.Partition (7 * k + 5)} (h : FamDom F p) : p ∉ topCycle7 k := fun ht => by
  obtain ⟨i, hi, hpc⟩ := h
  exact hk i hi (hpc.2.2.1 ▸ top7_code ht)

/-- Family M1 as a `Fam`: the Durfee-3 trio `T₃(u, 0)` with the Durfee-2 piece. -/
def famM1 : Fam where
  key := fun i => [10203, 2000003, 60302, 90402, 70302, 90502, 1000003].getD i 0
  np := 1
  phi := fun i p => if i = 0 ∨ i = 1 ∨ i = 6 then fl [0, p 0, 0] else fl [0, p 0]
  psi := fun i t => if i = 0 ∨ i = 1 ∨ i = 6 then fl [t 1] else fl [t 1]

set_option maxRecDepth 10000 in
theorem famM1_good : famM1.Good where
  key := by decide +kernel
  dist := by decide
  rank := by decide +kernel
  psi_phi := by
    intro i hi p hp
    interval_cases i
    all_goals
      refine fl_ext hp rfl ?_
      intro j hj
      simp only [famM1] at hj
      interval_cases j <;> simp [famM1, fl] <;> omega
  supp_psi := by
    intro i hi t
    simp only [famM1]; split_ifs <;> exact supp_fl' _ _ rfl
  supp_phi := by
    intro i hi p
    interval_cases i <;> exact supp_fl' _ _ (by simp [famM1, Fam.dd, dig])
  low_phi := by
    intro i hi p j hl
    rcases Nat.lt_or_ge j 7 with hj | hj
    · interval_cases i <;> interval_cases j <;>
        simp_all (config := {decide := true}) [famM1, InertFive.Low, cand2, cand3, Fam.dd, dig, fl]
    · interval_cases i <;> exact List.getD_eq_default _ _ (by simp; omega)
  size := by
    intro i hi p hp
    interval_cases i <;> simp [Fam.size, Fam.dd, famM1, dig, CS, rOf, Finset.sum_range_succ, fl,
      List.range_succ] <;> omega

set_option maxRecDepth 100000 in
theorem famM1_notSame : ∀ i < 7, famM1.key i ∉ keys := by
  intro i hi
  interval_cases i <;> exact not_key_of_look (by decide +kernel)

theorem famM1_notTop : ∀ i < 7, famM1.key i ∉ topCodes := by decide

/-- `G(t₁ + 1, t₂)` with `T₃(t₁, t₂ + 1)` (one block of 2s traded for one block of 3s). -/
def famF1 : Fam where
  key := fun i => [10203, 2000003, 9000103, 6000103, 9000203, 7000103, 1000003].getD i 0
  np := 2
  phi := fun i p => if i = 0 ∨ i = 1 ∨ i = 6 then fl [0, p 0, p 1 + 1] else fl [0, p 0 + 1, p 1]
  psi := fun i t => if i = 0 ∨ i = 1 ∨ i = 6 then fl [t 1, t 2 - 1] else fl [t 1 - 1, t 2]

set_option maxRecDepth 10000 in
theorem famF1_good : famF1.Good where
  key := by decide +kernel
  dist := by decide
  rank := by decide +kernel
  psi_phi := by
    intro i hi p hp
    interval_cases i
    all_goals
      refine fl_ext hp rfl ?_
      intro j hj
      simp only [famF1] at hj
      interval_cases j <;> simp [famF1, fl] <;> omega
  supp_psi := by
    intro i hi t
    simp only [famF1]; split_ifs <;> exact supp_fl' _ _ rfl
  supp_phi := by
    intro i hi p
    interval_cases i <;> exact supp_fl' _ _ (by simp [famF1, Fam.dd, dig])
  low_phi := by
    intro i hi p j hl
    rcases Nat.lt_or_ge j 7 with hj | hj
    · interval_cases i <;> interval_cases j <;>
        simp_all (config := {decide := true}) [famF1, InertFive.Low, cand2, cand3, Fam.dd, dig, fl]
    · interval_cases i <;> exact List.getD_eq_default _ _ (by simp; omega)
  size := by
    intro i hi p hp
    interval_cases i <;> simp [Fam.size, Fam.dd, famF1, dig, CS, rOf, Finset.sum_range_succ, fl,
      List.range_succ] <;> omega

set_option maxRecDepth 100000 in
theorem famF1_notSame : ∀ i < 7, famF1.key i ∉ keys := by
  intro i hi
  interval_cases i <;> exact not_key_of_look (by decide +kernel)

theorem famF1_notTop : ∀ i < 7, famF1.key i ∉ topCodes := by decide

/-- `G(0, t₂)` with the Durfee-4 trio `T₄(t₂)`. -/
def famF2 : Fam where
  key := fun i => [20104, 2000004, 9000103, 6000103, 9000203, 7000103, 1000004].getD i 0
  np := 1
  phi := fun i p => if i = 0 ∨ i = 1 ∨ i = 6 then fl [0, 0, p 0, 0] else fl [0, 0, p 0]
  psi := fun i t => if i = 0 ∨ i = 1 ∨ i = 6 then fl [t 2] else fl [t 2]

set_option maxRecDepth 10000 in
theorem famF2_good : famF2.Good where
  key := by decide +kernel
  dist := by decide
  rank := by decide +kernel
  psi_phi := by
    intro i hi p hp
    interval_cases i
    all_goals
      refine fl_ext hp rfl ?_
      intro j hj
      simp only [famF2] at hj
      interval_cases j <;> simp [famF2, fl] <;> omega
  supp_psi := by
    intro i hi t
    simp only [famF2]; split_ifs <;> exact supp_fl' _ _ rfl
  supp_phi := by
    intro i hi p
    interval_cases i <;> exact supp_fl' _ _ (by simp [famF2, Fam.dd, dig])
  low_phi := by
    intro i hi p j hl
    rcases Nat.lt_or_ge j 7 with hj | hj
    · interval_cases i <;> interval_cases j <;>
        simp_all (config := {decide := true}) [famF2, InertFive.Low, cand2, cand3, Fam.dd, dig, fl]
    · interval_cases i <;> exact List.getD_eq_default _ _ (by simp; omega)
  size := by
    intro i hi p hp
    interval_cases i <;> simp [Fam.size, Fam.dd, famF2, dig, CS, rOf, Finset.sum_range_succ, fl,
      List.range_succ] <;> omega

set_option maxRecDepth 100000 in
theorem famF2_notSame : ∀ i < 7, famF2.key i ∉ keys := by
  intro i hi
  interval_cases i <;> exact not_key_of_look (by decide +kernel)

theorem famF2_notTop : ∀ i < 7, famF2.key i ∉ topCodes := by decide

/-- Corner size 26: the Durfee-4 defect with the Durfee-5 defect at `t₄ = 0`. -/
def famF3 : Fam where
  key := fun i => [102020104, 205, 102020204, 205000004, 201000604, 202000904, 105].getD i 0
  np := 2
  phi := fun i p => if i = 1 ∨ i = 6 then fl [0, 0, p 0, p 1, 0] else fl [0, 0, p 0, p 1]
  psi := fun i t => if i = 1 ∨ i = 6 then fl [t 2, t 3] else fl [t 2, t 3]

set_option maxRecDepth 10000 in
theorem famF3_good : famF3.Good where
  key := by decide +kernel
  dist := by decide
  rank := by decide +kernel
  psi_phi := by
    intro i hi p hp
    interval_cases i
    all_goals
      refine fl_ext hp rfl ?_
      intro j hj
      simp only [famF3] at hj
      interval_cases j <;> simp [famF3, fl] <;> omega
  supp_psi := by
    intro i hi t
    simp only [famF3]; split_ifs <;> exact supp_fl' _ _ rfl
  supp_phi := by
    intro i hi p
    interval_cases i <;> exact supp_fl' _ _ (by simp [famF3, Fam.dd, dig])
  low_phi := by
    intro i hi p j hl
    rcases Nat.lt_or_ge j 7 with hj | hj
    · interval_cases i <;> interval_cases j <;>
        simp_all (config := {decide := true}) [famF3, InertFive.Low, cand2, cand3, Fam.dd, dig, fl]
    · interval_cases i <;> exact List.getD_eq_default _ _ (by simp; omega)
  size := by
    intro i hi p hp
    interval_cases i <;> simp [Fam.size, Fam.dd, famF3, dig, CS, rOf, Finset.sum_range_succ, fl,
      List.range_succ] <;> omega

set_option maxRecDepth 100000 in
theorem famF3_notSame : ∀ i < 7, famF3.key i ∉ keys := by
  intro i hi
  interval_cases i <;> exact not_key_of_look (by decide +kernel)

theorem famF3_notTop : ∀ i < 7, famF3.key i ∉ topCodes := by decide

/-- Corner size 33, first cycle. -/
def famF4a : Fam where
  key := fun i => [20000000705, 20000010205, 902000304, 901020004, 901000504, 902020004, 10000020105].getD i 0
  np := 2
  phi := fun i p => if i = 0 ∨ i = 1 ∨ i = 6 then fl [0, 0, p 0, p 1, 0] else fl [0, 0, p 0, p 1]
  psi := fun i t => if i = 0 ∨ i = 1 ∨ i = 6 then fl [t 2, t 3] else fl [t 2, t 3]

set_option maxRecDepth 10000 in
theorem famF4a_good : famF4a.Good where
  key := by decide +kernel
  dist := by decide
  rank := by decide +kernel
  psi_phi := by
    intro i hi p hp
    interval_cases i
    all_goals
      refine fl_ext hp rfl ?_
      intro j hj
      simp only [famF4a] at hj
      interval_cases j <;> simp [famF4a, fl] <;> omega
  supp_psi := by
    intro i hi t
    simp only [famF4a]; split_ifs <;> exact supp_fl' _ _ rfl
  supp_phi := by
    intro i hi p
    interval_cases i <;> exact supp_fl' _ _ (by simp [famF4a, Fam.dd, dig])
  low_phi := by
    intro i hi p j hl
    rcases Nat.lt_or_ge j 7 with hj | hj
    · interval_cases i <;> interval_cases j <;>
        simp_all (config := {decide := true}) [famF4a, InertFive.Low, cand2, cand3, Fam.dd, dig, fl]
    · interval_cases i <;> exact List.getD_eq_default _ _ (by simp; omega)
  size := by
    intro i hi p hp
    interval_cases i <;> simp [Fam.size, Fam.dd, famF4a, dig, CS, rOf, Finset.sum_range_succ, fl,
      List.range_succ] <;> omega

set_option maxRecDepth 100000 in
theorem famF4a_notSame : ∀ i < 7, famF4a.key i ∉ keys := by
  intro i hi
  interval_cases i <;> exact not_key_of_look (by decide +kernel)

theorem famF4a_notTop : ∀ i < 7, famF4a.key i ∉ topCodes := by decide

/-- Corner size 33, second cycle. -/
def famF4b : Fam where
  key := fun i => [20001000005, 20000020105, 20002000005, 902010004, 902000404, 20000000605, 20000010105].getD i 0
  np := 2
  phi := fun i p => if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6 then fl [0, 0, p 0, p 1, 0] else fl [0, 0, p 0, p 1]
  psi := fun i t => if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6 then fl [t 2, t 3] else fl [t 2, t 3]

set_option maxRecDepth 10000 in
theorem famF4b_good : famF4b.Good where
  key := by decide +kernel
  dist := by decide
  rank := by decide +kernel
  psi_phi := by
    intro i hi p hp
    interval_cases i
    all_goals
      refine fl_ext hp rfl ?_
      intro j hj
      simp only [famF4b] at hj
      interval_cases j <;> simp [famF4b, fl] <;> omega
  supp_psi := by
    intro i hi t
    simp only [famF4b]; split_ifs <;> exact supp_fl' _ _ rfl
  supp_phi := by
    intro i hi p
    interval_cases i <;> exact supp_fl' _ _ (by simp [famF4b, Fam.dd, dig])
  low_phi := by
    intro i hi p j hl
    rcases Nat.lt_or_ge j 7 with hj | hj
    · interval_cases i <;> interval_cases j <;>
        simp_all (config := {decide := true}) [famF4b, InertFive.Low, cand2, cand3, Fam.dd, dig, fl]
    · interval_cases i <;> exact List.getD_eq_default _ _ (by simp; omega)
  size := by
    intro i hi p hp
    interval_cases i <;> simp [Fam.size, Fam.dd, famF4b, dig, CS, rOf, Finset.sum_range_succ, fl,
      List.range_succ] <;> omega

set_option maxRecDepth 100000 in
theorem famF4b_notSame : ∀ i < 7, famF4b.key i ∉ keys := by
  intro i hi
  interval_cases i <;> exact not_key_of_look (by decide +kernel)

theorem famF4b_notTop : ∀ i < 7, famF4b.key i ∉ topCodes := by decide

/-! ### The combined rule -/

/-- `starPerm7`, the top cycle and the same-size cycles. -/
def casc0 (k : ℕ) : RankPermM 7 (7 * k + 5) :=
  (base7 k).union (sameRP _) fun p hs hb => by
    rcases hb with h | h
    · exact not_sd7_of_sameDom hs h
    · exact top7_not_same h hs

/-- The rule up to `famM1`. -/
def casc1 (k : ℕ) : RankPermM 7 (7 * k + 5) :=
  (casc0 k).union (famRP famM1_good _) fun p h hr => by
      have hs := not_sd7_of_famDom h
      have ht := not_top_of_famDom famM1_notTop h
      have hm := not_sameDom_of_famDom famM1_notSame h
      change ((SD7 p ∨ p ∈ topCycle7 k) ∨ SameDom p) at hr
      tauto

/-- The rule up to `famF1`. -/
def casc2 (k : ℕ) : RankPermM 7 (7 * k + 5) :=
  (casc1 k).union (famRP famF1_good _) fun p h hr => by
      have hs := not_sd7_of_famDom h
      have ht := not_top_of_famDom famF1_notTop h
      have hm := not_sameDom_of_famDom famF1_notSame h
      have h0 : ¬ FamDom famM1 p := famDom_disj famF1_good famM1_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e1 := congrFun heq 1; have e2 := congrFun heq 2
             simp [famF1, famM1, fl] at e1 e2 <;> omega)) h
      change (((SD7 p ∨ p ∈ topCycle7 k) ∨ SameDom p) ∨ FamDom famM1 p) at hr
      tauto

/-- The rule up to `famF2`. -/
def casc3 (k : ℕ) : RankPermM 7 (7 * k + 5) :=
  (casc2 k).union (famRP famF2_good _) fun p h hr => by
      have hs := not_sd7_of_famDom h
      have ht := not_top_of_famDom famF2_notTop h
      have hm := not_sameDom_of_famDom famF2_notSame h
      have h0 : ¬ FamDom famM1 p := famDom_disj famF2_good famM1_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e1 := congrFun heq 1; have e2 := congrFun heq 2
             simp [famF2, famM1, fl] at e1 e2 <;> omega)) h
      have h1 : ¬ FamDom famF1 p := famDom_disj famF2_good famF1_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e1 := congrFun heq 1; have e2 := congrFun heq 2
             simp [famF2, famF1, fl] at e1 e2 <;> omega)) h
      change ((((SD7 p ∨ p ∈ topCycle7 k) ∨ SameDom p) ∨ FamDom famM1 p) ∨ FamDom famF1 p) at hr
      tauto

/-- The rule up to `famF3`. -/
def casc4 (k : ℕ) : RankPermM 7 (7 * k + 5) :=
  (casc3 k).union (famRP famF3_good _) fun p h hr => by
      have hs := not_sd7_of_famDom h
      have ht := not_top_of_famDom famF3_notTop h
      have hm := not_sameDom_of_famDom famF3_notSame h
      have h0 : ¬ FamDom famM1 p := famDom_disj famF3_good famM1_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e1 := congrFun heq 1; have e2 := congrFun heq 2
             simp [famF3, famM1, fl] at e1 e2 <;> omega)) h
      have h1 : ¬ FamDom famF1 p := famDom_disj famF3_good famF1_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e1 := congrFun heq 1; have e2 := congrFun heq 2
             simp [famF3, famF1, fl] at e1 e2 <;> omega)) h
      have h2 : ¬ FamDom famF2 p := famDom_disj famF3_good famF2_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e1 := congrFun heq 1; have e2 := congrFun heq 2
             simp [famF3, famF2, fl] at e1 e2 <;> omega)) h
      change (((((SD7 p ∨ p ∈ topCycle7 k) ∨ SameDom p) ∨ FamDom famM1 p) ∨ FamDom famF1 p) ∨ FamDom famF2 p) at hr
      tauto

/-- The rule up to `famF4a`. -/
def casc5 (k : ℕ) : RankPermM 7 (7 * k + 5) :=
  (casc4 k).union (famRP famF4a_good _) fun p h hr => by
      have hs := not_sd7_of_famDom h
      have ht := not_top_of_famDom famF4a_notTop h
      have hm := not_sameDom_of_famDom famF4a_notSame h
      have h0 : ¬ FamDom famM1 p := famDom_disj famF4a_good famM1_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e1 := congrFun heq 1; have e2 := congrFun heq 2
             simp [famF4a, famM1, fl] at e1 e2 <;> omega)) h
      have h1 : ¬ FamDom famF1 p := famDom_disj famF4a_good famF1_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e1 := congrFun heq 1; have e2 := congrFun heq 2
             simp [famF4a, famF1, fl] at e1 e2 <;> omega)) h
      have h2 : ¬ FamDom famF2 p := famDom_disj famF4a_good famF2_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e1 := congrFun heq 1; have e2 := congrFun heq 2
             simp [famF4a, famF2, fl] at e1 e2 <;> omega)) h
      have h3 : ¬ FamDom famF3 p := famDom_disj famF4a_good famF3_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e1 := congrFun heq 1; have e2 := congrFun heq 2
             simp [famF4a, famF3, fl] at e1 e2 <;> omega)) h
      change ((((((SD7 p ∨ p ∈ topCycle7 k) ∨ SameDom p) ∨ FamDom famM1 p) ∨ FamDom famF1 p) ∨ FamDom famF2 p) ∨ FamDom famF3 p) at hr
      tauto

/-- The rule up to `famF4b`. -/
def casc6 (k : ℕ) : RankPermM 7 (7 * k + 5) :=
  (casc5 k).union (famRP famF4b_good _) fun p h hr => by
      have hs := not_sd7_of_famDom h
      have ht := not_top_of_famDom famF4b_notTop h
      have hm := not_sameDom_of_famDom famF4b_notSame h
      have h0 : ¬ FamDom famM1 p := famDom_disj famF4b_good famM1_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e1 := congrFun heq 1; have e2 := congrFun heq 2
             simp [famF4b, famM1, fl] at e1 e2 <;> omega)) h
      have h1 : ¬ FamDom famF1 p := famDom_disj famF4b_good famF1_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e1 := congrFun heq 1; have e2 := congrFun heq 2
             simp [famF4b, famF1, fl] at e1 e2 <;> omega)) h
      have h2 : ¬ FamDom famF2 p := famDom_disj famF4b_good famF2_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e1 := congrFun heq 1; have e2 := congrFun heq 2
             simp [famF4b, famF2, fl] at e1 e2 <;> omega)) h
      have h3 : ¬ FamDom famF3 p := famDom_disj famF4b_good famF3_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e1 := congrFun heq 1; have e2 := congrFun heq 2
             simp [famF4b, famF3, fl] at e1 e2 <;> omega)) h
      have h4 : ¬ FamDom famF4a p := famDom_disj famF4b_good famF4a_good (by
        intro i hi j hj hk p q heq
        interval_cases i <;> interval_cases j <;> first
          | exact absurd hk (by decide)
          | (have e1 := congrFun heq 1; have e2 := congrFun heq 2
             simp [famF4b, famF4a, fl] at e1 e2 <;> omega)) h
      change (((((((SD7 p ∨ p ∈ topCycle7 k) ∨ SameDom p) ∨ FamDom famM1 p) ∨ FamDom famF1 p) ∨ FamDom famF2 p) ∨ FamDom famF3 p) ∨ FamDom famF4a p) at hr
      tauto

/-- **The combined `m = 7` rule** on the partitions of `7k + 5`. -/
def casc7 (k : ℕ) : RankPermM 7 (7 * k + 5) := casc6 k

/-- **For every `n = 7k + 5`:** the combined rule is a permutation of order 7 that raises the
rank by 1 modulo 7 on what it moves; those partitions are equidistributed. -/
theorem casc7_equidistributed (k : ℕ) (x y : ZMod 7) :
    (Finset.univ.filter fun p : {p : Nat.Partition (7 * k + 5) // (casc7 k).dom p} =>
        ((rank p.1 : ℤ) : ZMod 7) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition (7 * k + 5) // (casc7 k).dom p} =>
        ((rank p.1 : ℤ) : ZMod 7) = y).card :=
  (casc7 k).equidistributed x y

theorem casc7_pow (k : ℕ) : (casc7 k).perm ^ 7 = 1 := (casc7 k).pow

end InertSeven
end OPAC001
