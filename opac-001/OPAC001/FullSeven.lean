/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# The combined `m = 7` rule: `starPerm`, the top cycle, family M1 and the same-size cycles

`RankPermM.union` joins two rank-raising permutations with disjoint domains. The top cycle and
family M1 lie outside the regions of the same-size table (their region codes are not table keys),
so `starPerm7`, the top cycle, M1 (for odd `k`) and the same-size cycles of Durfee size at most 5
combine into one explicit permutation `full7S k` of order 7 that raises the rank by 1 modulo 7 on
every partition it moves. (Families M2a and M2b of `FamSeven.lean` use regions of the table, so
they are not part of this rule.)
-/
import OPAC001.SevenCycles
import OPAC001.FamSeven

namespace OPAC001

namespace RankPermM

variable {m n : ℕ}

/-- **Union of two rank-raising permutations with disjoint domains.** -/
def union (R S : RankPermM m n) (hdisj : ∀ p, S.dom p → ¬ R.dom p) : RankPermM m n where
  perm := R.perm.trans S.perm
  dom := fun p => R.dom p ∨ S.dom p
  decDom := fun p => inferInstanceAs (Decidable (R.dom p ∨ S.dom p))
  rank_up := by
    have happ : ∀ p, (R.perm.trans S.perm) p = S.perm (R.perm p) := fun p => Equiv.trans_apply _ _ _
    rintro p (h | h)
    · rw [happ, S.fix _ fun hs => hdisj _ hs ((R.dom_iff p).1 h)]; exact R.rank_up p h
    · rw [happ, R.fix p (hdisj p h)]; exact S.rank_up p h
  dom_iff := by
    have happ : ∀ p, (R.perm.trans S.perm) p = S.perm (R.perm p) := fun p => Equiv.trans_apply _ _ _
    intro p
    constructor
    · rintro (h | h)
      · rw [happ, S.fix _ fun hs => hdisj _ hs ((R.dom_iff p).1 h)]
        exact Or.inl ((R.dom_iff p).1 h)
      · rw [happ, R.fix p (hdisj p h)]; exact Or.inr ((S.dom_iff p).1 h)
    · intro h; by_contra hp
      push_neg at hp
      rw [happ, R.fix p hp.1, S.fix p hp.2] at h
      exact h.elim hp.1 hp.2
  fix := by
    intro p hp
    have h1 : ¬ R.dom p := fun hh => hp (Or.inl hh)
    have h2 : ¬ S.dom p := fun hh => hp (Or.inr hh)
    show S.perm (R.perm p) = p
    rw [R.fix p h1, S.fix p h2]
  pow := by
    have happ : ∀ p, (R.perm.trans S.perm) p = S.perm (R.perm p) := fun p => Equiv.trans_apply _ _ _
    refine Equiv.ext fun p => ?_
    rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
    by_cases hr : R.dom p
    · rw [iterate_agree (f := R.perm) (g := R.perm.trans S.perm) (P := R.dom)
        (fun x hx => by rw [happ, S.fix _ fun hs => hdisj _ hs ((R.dom_iff x).1 hx)])
        (fun x hx => (R.dom_iff x).1 hx) hr m, Equiv.Perm.iterate_eq_pow, R.pow,
        Equiv.Perm.one_apply]
    by_cases hs : S.dom p
    · rw [iterate_agree (f := S.perm) (g := R.perm.trans S.perm) (P := S.dom)
        (fun x hx => by rw [happ, R.fix x (hdisj x hx)])
        (fun x hx => (S.dom_iff x).1 hx) hs m, Equiv.Perm.iterate_eq_pow, S.pow,
        Equiv.Perm.one_apply]
    · have key : ∀ j, (R.perm.trans S.perm)^[j] p = p := by
        intro j; induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih, happ, R.fix p hr, S.fix p hs]
      exact key m

end RankPermM

namespace InertSeven

/-! ### The top cycle and M1 lie outside the table regions -/

/-- Every key is found in its hash bucket. -/
theorem look_of_key {x : ℕ} (hx : x ∈ keys) : look (pairs.getD (x % 97) []) x = some (nxt x) := by
  obtain ⟨c, hc, h⟩ := pair_zip hx
  exact ((cycFact c hc).2.2 _ h).2

/-- So a code missing from its bucket is not a key (a check of one bucket only). -/
theorem not_key_of_look {x : ℕ} (h : look (pairs.getD (x % 97) []) x = none) : x ∉ keys :=
  fun hx => by rw [look_of_key hx] at h; cases h

theorem not_sameDom_of {n d : ℕ} {a b : ℕ → ℕ} (p : Nat.Partition n)
    (hp : sortedParts p = dlist d a b) (ha : Supp d a) (hb : Supp d b)
    (hc : codeOf d a b ∉ keys) : ¬ SameDom p := by
  intro h
  have h3 := h.2.2
  rw [hp, durf_dlist, armOf_dlist _ ha, legOf_dlist _ hb] at h3
  exact hc h3

set_option maxRecDepth 100000 in
theorem hook7_not_same (k j : ℕ) (hj : j ≤ 4) : ¬ SameDom (hook7 k j hj) := by
  refine not_sameDom_of _ (sortedParts_ofData _) (supp_hookA _ _) (supp_hookB _) ?_
  rw [codeOf_congr (a' := fl [4 - j]) (b' := fl [j]) (fun i hi => by
    obtain rfl : i = 0 := by omega
    simp only [hookA_zero, hookB_zero, fl, List.getD_cons_zero]; omega)]
  interval_cases j <;> exact not_key_of_look (by decide +kernel)

set_option maxRecDepth 100000 in
theorem part1_not_same (k : ℕ) : ¬ SameDom (part1 k) := by
  refine not_sameDom_of _ (sortedParts_ofData _) (supp_f2 _ _) (supp_f2 _ _) ?_
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [codeOf_congr (a' := fl [1, 0]) (b' := fl [0, 0]) (fun i hi => by
      interval_cases i <;> simp [p1A, p1B, fl, h] <;> omega)]
    exact not_key_of_look (by decide +kernel)
  · rw [codeOf_congr (a' := fl [0, 3]) (b' := fl [2, 0]) (fun i hi => by
      interval_cases i <;> simp [p1A, p1B, fl, h] <;> omega)]
    exact not_key_of_look (by decide +kernel)

set_option maxRecDepth 100000 in
theorem part6_not_same (k : ℕ) : ¬ SameDom (part6 k) := by
  refine not_sameDom_of _ (sortedParts_ofData _) (supp_f2 _ _) (supp_f2 _ _) ?_
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [codeOf_congr (a' := fl [0, 0]) (b' := fl [1, 0]) (fun i hi => by
      interval_cases i <;> simp [p6A, p6B, fl, h] <;> omega)]
    exact not_key_of_look (by decide +kernel)
  · rw [codeOf_congr (a' := fl [0, 2]) (b' := fl [2, 1]) (fun i hi => by
      interval_cases i <;> simp [p6A, p6B, fl, h] <;> omega)]
    exact not_key_of_look (by decide +kernel)

theorem top7_not_same {k : ℕ} {p : Nat.Partition (7 * k + 5)} (hp : p ∈ topCycle7 k) :
    ¬ SameDom p := by
  simp only [topCycle7, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hook7_not_same _ _ _
  · exact part1_not_same k
  · exact hook7_not_same _ _ _
  · exact hook7_not_same _ _ _
  · exact hook7_not_same _ _ _
  · exact hook7_not_same _ _ _
  · exact part6_not_same k

theorem mk7_not_same {k d : ℕ} (al bl al' bl' : List ℕ)
    (hs : (dlist d (fl al) (fl bl)).sum = 7 * k + 5) (hla : al.length = d) (hlb : bl.length = d)
    (hcong : ∀ j < d, (fl al j + fl bl j) % 7 = (fl al' j + fl bl' j) % 7 ∧
      fl al j - 7 * ((fl al j + fl bl j) / 7) = fl al' j - 7 * ((fl al' j + fl bl' j) / 7))
    (hc : codeOf d (fl al') (fl bl') ∉ keys) : ¬ SameDom (mk7 k d al bl hs) := by
  refine not_sameDom_of _ (sortedParts_ofData _) (hla ▸ supp_fl al) (hlb ▸ supp_fl bl) ?_
  rw [codeOf_congr hcong]; exact hc

set_option maxRecDepth 100000 in
theorem m1_not_same {k : ℕ} (hk : k % 2 = 1) : ∀ p ∈ m1L hk, ¬ SameDom p := by
  intro p hp
  simp only [m1L, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mk7_not_same _ _ [1, 0, 0] [0, 1, 0] _ rfl rfl
      (fun j hj => by interval_cases j <;> simp [fl] <;> omega) (not_key_of_look (by decide +kernel))
  · exact mk7_not_same _ _ [0, 0, 1] [0, 0, 0] _ rfl rfl
      (fun j hj => by interval_cases j <;> simp [fl] <;> omega) (not_key_of_look (by decide +kernel))
  · exact mk7_not_same _ _ [0, 0] [2, 3] _ rfl rfl
      (fun j hj => by interval_cases j <;> simp [fl] <;> omega) (not_key_of_look (by decide +kernel))
  · exact mk7_not_same _ _ [1, 3] [1, 0] _ rfl rfl
      (fun j hj => by interval_cases j <;> simp [fl] <;> omega) (not_key_of_look (by decide +kernel))
  · exact mk7_not_same _ _ [0, 1] [2, 2] _ rfl rfl
      (fun j hj => by interval_cases j <;> simp [fl] <;> omega) (not_key_of_look (by decide +kernel))
  · exact mk7_not_same _ _ [2, 3] [0, 0] _ rfl rfl
      (fun j hj => by interval_cases j <;> simp [fl] <;> omega) (not_key_of_look (by decide +kernel))
  · exact mk7_not_same _ _ [0, 0, 0] [0, 0, 1] _ rfl rfl
      (fun j hj => by interval_cases j <;> simp [fl] <;> omega) (not_key_of_look (by decide +kernel))

/-! ### The combined rule -/

/-- `starPerm7` and the top cycle, with family M1 for odd `k`. -/
def low7 (k : ℕ) : RankPermM 7 (7 * k + 5) :=
  if h1 : k % 2 = 1 then (base7 k).addCycle (m1C h1) (m1_disj h1) else base7 k

theorem low7_dom {k : ℕ} {p : Nat.Partition (7 * k + 5)} (h : (low7 k).dom p) :
    SD7 p ∨ p ∈ topCycle7 k ∨ (∃ h1 : k % 2 = 1, p ∈ m1L h1) := by
  unfold low7 at h
  split_ifs at h with h1
  · rcases h with (hs | ht) | hm
    · exact Or.inl hs
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr ⟨h1, hm⟩)
  · rcases h with hs | ht
    · exact Or.inl hs
    · exact Or.inr (Or.inl ht)

theorem same_disj (k : ℕ) : ∀ p, (sameRP (7 * k + 5)).dom p → ¬ (low7 k).dom p := by
  intro p hs hl
  rcases low7_dom hl with h | h | ⟨h1, h⟩
  · exact not_sd7_of_sameDom hs h
  · exact top7_not_same h hs
  · exact m1_not_same h1 p h hs

/-- **The combined `m = 7` rule** on the partitions of `7k + 5`: `starPerm7`, the top cycle,
family M1 (odd `k`) and the same-size cycles of Durfee size at most 5. -/
def full7S (k : ℕ) : RankPermM 7 (7 * k + 5) :=
  (low7 k).union (sameRP (7 * k + 5)) (same_disj k)

/-- **For every `n = 7k + 5`:** the combined rule is a permutation of order 7 that raises the
rank by 1 modulo 7 on what it moves; those partitions are equidistributed. -/
theorem full7S_equidistributed (k : ℕ) (x y : ZMod 7) :
    (Finset.univ.filter fun p : {p : Nat.Partition (7 * k + 5) // (full7S k).dom p} =>
        ((rank p.1 : ℤ) : ZMod 7) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition (7 * k + 5) // (full7S k).dom p} =>
        ((rank p.1 : ℤ) : ZMod 7) = y).card :=
  (full7S k).equidistributed x y

theorem full7S_pow (k : ℕ) : (full7S k).perm ^ 7 = 1 := (full7S k).pow

end InertSeven
end OPAC001
