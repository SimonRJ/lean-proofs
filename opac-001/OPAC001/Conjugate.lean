/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Conjugation and the reduction to two bijections (`m = 5`)

Conjugation swaps the arm and leg data of the Durfee decomposition, so it negates Dyson's rank:
`rank λ' = − rank λ`. Hence, modulo 5, rank classes 1 and 4 are swapped, and so are 2 and 3.

**Reduction to two bijections.** From any rank-raising permutation `σ` of order 5 (a
`RankPerm5`) we build a new one, `R.viaConj`, which uses `σ` only on rank classes 0 and 1 and
conjugation for the rest:

  class 0 → σ → class 1 → σ → class 2 → conj → class 3 → conj σ⁻¹ conj → class 4 → σ⁻¹ conj → class 0.

It is again a permutation of order 5 raising the rank by 1. It moves every partition of a rank
class 0, 1 or 2 that `σ` moves, and the conjugates of those of classes 1 and 2; in particular it
moves every partition of `n` whenever `σ` does. So a complete natural rule for mod 5 needs only
two natural bijections, class 0 → class 1 and class 1 → class 2; conjugation supplies the rest.
-/
import OPAC001.Combine
import OPAC001.CombineM

namespace OPAC001

open Finset

/-! ### Conjugation on lists and partitions -/

/-- Conjugate of a list: swap arm and leg data. -/
def conjL (l : List ℕ) : List ℕ := dlist (durf l) (legOf l) (armOf l)

theorem conjL_valid (l : List ℕ) :
    (conjL l).Sorted (· ≥ ·) ∧ (∀ x ∈ conjL l, 0 < x) := ⟨dlist_sorted _ _ _, fun _ h => dlist_pos h⟩

theorem conjL_sum {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x) :
    (conjL l).sum = l.sum := by
  conv_rhs => rw [← dlist_data hs hpos]
  unfold conjL
  rw [dlist_sum, dlist_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem conjL_conjL {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x) :
    conjL (conjL l) = l := by
  unfold conjL
  rw [durf_dlist, armOf_dlist _ (legOf_supp l), legOf_dlist _ (armOf_supp l)]
  exact dlist_data hs hpos

theorem lrank_conjL {l : List ℕ} (hs : l.Sorted (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x) :
    lrank (conjL l) = - lrank l := by
  conv_rhs => rw [← dlist_data hs hpos]
  unfold conjL
  rw [lrank_dlist, lrank_dlist]
  ring

/-- **Conjugation** of a partition of `n`. -/
def conjP {n : ℕ} (p : Nat.Partition n) : Nat.Partition n :=
  toPartition (conjL (sortedParts p)) (conjL_valid _).2
    (by rw [conjL_sum (sortedParts_sorted p) (sortedParts_pos p), sortedParts_sum])

theorem sortedParts_conjP {n : ℕ} (p : Nat.Partition n) :
    sortedParts (conjP p) = conjL (sortedParts p) :=
  sortedParts_toPartition (conjL_valid _).1 _ _

theorem conjP_conjP {n : ℕ} (p : Nat.Partition n) : conjP (conjP p) = p := by
  apply Nat.Partition.ext
  rw [← coe_sortedParts, sortedParts_conjP, sortedParts_conjP,
    conjL_conjL (sortedParts_sorted p) (sortedParts_pos p), coe_sortedParts]

theorem rank_conjP {n : ℕ} (p : Nat.Partition n) : rank (conjP p) = - rank p := by
  rw [rank_eq_lrank, rank_eq_lrank, sortedParts_conjP,
    lrank_conjL (sortedParts_sorted p) (sortedParts_pos p)]

/-! ### The reduction through conjugation -/

/-- Rank class modulo 5. -/
abbrev rc {n : ℕ} (p : Nat.Partition n) : ZMod 5 := ((rank p : ℤ) : ZMod 5)

theorem rc_conjP {n : ℕ} (p : Nat.Partition n) : rc (conjP p) = - rc p := by
  unfold rc; rw [rank_conjP]; push_cast; ring

namespace RankPerm5

variable {n : ℕ} (R : RankPerm5 n)

theorem rc_perm {p : Nat.Partition n} (h : R.dom p) : rc (R.perm p) = rc p + 1 := R.rank_up p h

theorem dom_symm {p : Nat.Partition n} (h : R.dom p) : R.dom (R.perm.symm p) := by
  rw [R.dom_iff]; simpa using h

theorem rc_symm {p : Nat.Partition n} (h : R.dom p) : rc (R.perm.symm p) = rc p - 1 := by
  have := R.rc_perm (R.dom_symm h)
  rw [Equiv.apply_symm_apply] at this
  rw [this]; ring

/-- The move through conjugation. -/
def dihFun (p : Nat.Partition n) : Nat.Partition n :=
  if R.dom p ∧ (rc p = 0 ∨ rc p = 1) then R.perm p
  else if R.dom p ∧ rc p = 2 then conjP p
  else if R.dom (conjP p) ∧ rc p = 3 then conjP (R.perm.symm (conjP p))
  else if R.dom (conjP p) ∧ rc p = 4 then R.perm.symm (conjP p)
  else p

/-- Where the move through conjugation acts. -/
def DihDom (p : Nat.Partition n) : Prop :=
  (R.dom p ∧ (rc p = 0 ∨ rc p = 1 ∨ rc p = 2)) ∨ (R.dom (conjP p) ∧ (rc p = 3 ∨ rc p = 4))

instance : DecidablePred R.DihDom := fun p => by unfold DihDom; infer_instance

theorem zmod5_cases (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  fin_cases x <;> simp

/-- The orbit of a class-0 point. -/
theorem dih_orbit {p : Nat.Partition n} (hd : R.dom p) (h0 : rc p = 0) :
    R.dihFun p = R.perm p ∧ R.dihFun (R.perm p) = R.perm (R.perm p) ∧
      R.dihFun (R.perm (R.perm p)) = conjP (R.perm (R.perm p)) ∧
      R.dihFun (conjP (R.perm (R.perm p))) = conjP (R.perm p) ∧
      R.dihFun (conjP (R.perm p)) = p := by
  have d1 : R.dom (R.perm p) := (R.dom_iff p).1 hd
  have d2 : R.dom (R.perm (R.perm p)) := (R.dom_iff _).1 d1
  have r1 : rc (R.perm p) = 1 := by rw [R.rc_perm hd, h0]; ring
  have r2 : rc (R.perm (R.perm p)) = 2 := by rw [R.rc_perm d1, r1]; ring
  have r3 : rc (conjP (R.perm (R.perm p))) = 3 := by rw [rc_conjP, r2]; decide
  have r4 : rc (conjP (R.perm p)) = 4 := by rw [rc_conjP, r1]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold dihFun; rw [if_pos ⟨hd, Or.inl h0⟩]
  · unfold dihFun; rw [if_pos ⟨d1, Or.inr r1⟩]
  · unfold dihFun
    rw [if_neg (by rintro ⟨-, h | h⟩ <;> rw [r2] at h <;> exact absurd h (by decide)),
      if_pos ⟨d2, r2⟩]
  · unfold dihFun
    rw [if_neg (by rintro ⟨-, h | h⟩ <;> rw [r3] at h <;> exact absurd h (by decide)),
      if_neg (by rintro ⟨-, h⟩; rw [r3] at h; exact absurd h (by decide)),
      conjP_conjP, if_pos ⟨d2, r3⟩, Equiv.symm_apply_apply]
  · unfold dihFun
    rw [if_neg (by rintro ⟨-, h | h⟩ <;> rw [r4] at h <;> exact absurd h (by decide)),
      if_neg (by rintro ⟨-, h⟩; rw [r4] at h; exact absurd h (by decide)), conjP_conjP,
      if_neg (by rintro ⟨-, h⟩; rw [r4] at h; exact absurd h (by decide)),
      if_pos ⟨d1, r4⟩, Equiv.symm_apply_apply]

/-- Every point of the domain is a point of the orbit of a class-0 point `q`. -/
theorem dih_cover {p : Nat.Partition n} (h : R.DihDom p) :
    ∃ q, R.dom q ∧ rc q = 0 ∧ (p = q ∨ p = R.perm q ∨ p = R.perm (R.perm q) ∨
      p = conjP (R.perm (R.perm q)) ∨ p = conjP (R.perm q)) := by
  rcases h with ⟨hd, h | h | h⟩ | ⟨hd, h | h⟩
  · exact ⟨p, hd, h, Or.inl rfl⟩
  · refine ⟨R.perm.symm p, R.dom_symm hd, by rw [R.rc_symm hd, h]; ring, Or.inr (Or.inl ?_)⟩
    simp
  · have d1 := R.dom_symm hd
    refine ⟨R.perm.symm (R.perm.symm p), R.dom_symm d1,
      by rw [R.rc_symm d1, R.rc_symm hd, h]; ring, Or.inr (Or.inr (Or.inl ?_))⟩
    simp
  · -- class 3: `conjP p` is a class-2 point of the domain
    have h2 : rc (conjP p) = 2 := by rw [rc_conjP, h]; decide
    have d1 := R.dom_symm hd
    refine ⟨R.perm.symm (R.perm.symm (conjP p)), R.dom_symm d1,
      by rw [R.rc_symm d1, R.rc_symm hd, h2]; ring, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    simp [conjP_conjP]
  · have h1 : rc (conjP p) = 1 := by rw [rc_conjP, h]; decide
    refine ⟨R.perm.symm (conjP p), R.dom_symm hd,
      by rw [R.rc_symm hd, h1]; ring, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
    simp [conjP_conjP]

theorem dih_of_not {p : Nat.Partition n} (h : ¬ R.DihDom p) : R.dihFun p = p := by
  unfold DihDom at h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  unfold dihFun
  rw [if_neg (fun ⟨hd, hr⟩ => by have := h1 hd; tauto),
    if_neg (fun ⟨hd, hr⟩ => by have := h1 hd; tauto),
    if_neg (fun ⟨hd, hr⟩ => by have := h2 hd; tauto),
    if_neg (fun ⟨hd, hr⟩ => by have := h2 hd; tauto)]

theorem dih_five (p : Nat.Partition n) : R.dihFun^[5] p = p := by
  by_cases h : R.DihDom p
  · obtain ⟨q, hq, h0, e⟩ := R.dih_cover h
    obtain ⟨e1, e2, e3, e4, e5⟩ := R.dih_orbit hq h0
    rcases e with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        e1, e2, e3, e4, e5]
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      R.dih_of_not h]

theorem dih_dom_iff (p : Nat.Partition n) : R.DihDom p ↔ R.DihDom (R.dihFun p) := by
  have orbit_dom : ∀ q, R.dom q → rc q = 0 →
      R.DihDom q ∧ R.DihDom (R.perm q) ∧ R.DihDom (R.perm (R.perm q)) ∧
        R.DihDom (conjP (R.perm (R.perm q))) ∧ R.DihDom (conjP (R.perm q)) := by
    intro q hq h0
    have d1 : R.dom (R.perm q) := (R.dom_iff q).1 hq
    have d2 : R.dom (R.perm (R.perm q)) := (R.dom_iff _).1 d1
    have r1 : rc (R.perm q) = 1 := by rw [R.rc_perm hq, h0]; ring
    have r2 : rc (R.perm (R.perm q)) = 2 := by rw [R.rc_perm d1, r1]; ring
    refine ⟨Or.inl ⟨hq, Or.inl h0⟩, Or.inl ⟨d1, Or.inr (Or.inl r1)⟩,
      Or.inl ⟨d2, Or.inr (Or.inr r2)⟩, Or.inr ⟨by rw [conjP_conjP]; exact d2, ?_⟩,
      Or.inr ⟨by rw [conjP_conjP]; exact d1, ?_⟩⟩
    · left; rw [rc_conjP, r2]; decide
    · right; rw [rc_conjP, r1]; decide
  constructor
  · intro h
    obtain ⟨q, hq, h0, e⟩ := R.dih_cover h
    obtain ⟨e1, e2, e3, e4, e5⟩ := R.dih_orbit hq h0
    obtain ⟨o0, o1, o2, o3, o4⟩ := orbit_dom q hq h0
    rcases e with rfl | rfl | rfl | rfl | rfl
    · rw [e1]; exact o1
    · rw [e2]; exact o2
    · rw [e3]; exact o3
    · rw [e4]; exact o4
    · rw [e5]; exact o0
  · intro h; by_contra hp; rw [R.dih_of_not hp] at h; exact hp h

theorem rc_dih {p : Nat.Partition n} (h : R.DihDom p) : rc (R.dihFun p) = rc p + 1 := by
  obtain ⟨q, hq, h0, e⟩ := R.dih_cover h
  obtain ⟨e1, e2, e3, e4, e5⟩ := R.dih_orbit hq h0
  have d1 : R.dom (R.perm q) := (R.dom_iff q).1 hq
  have r1 : rc (R.perm q) = 1 := by rw [R.rc_perm hq, h0]; ring
  have r2 : rc (R.perm (R.perm q)) = 2 := by rw [R.rc_perm d1, r1]; ring
  rcases e with rfl | rfl | rfl | rfl | rfl
  · rw [e1, r1, h0]; ring
  · rw [e2, r2, r1]; ring
  · rw [e3, rc_conjP, r2]; decide
  · rw [e4, rc_conjP, rc_conjP, r1, r2]; decide
  · rw [e5, rc_conjP, r1, h0]; decide

/-- **The rule through conjugation**: a permutation of order 5 raising the rank by 1, built from
`σ` on classes 0 and 1 and conjugation. -/
def viaConj : RankPerm5 n where
  perm :=
    { toFun := R.dihFun
      invFun := R.dihFun^[4]
      left_inv := fun p => (Function.iterate_succ_apply R.dihFun 4 p).symm.trans (R.dih_five p)
      right_inv := fun p => (Function.iterate_succ_apply' R.dihFun 4 p).symm.trans (R.dih_five p) }
  dom := R.DihDom
  decDom := inferInstance
  rank_up := fun _ h => R.rc_dih h
  dom_iff := R.dih_dom_iff
  fix := fun _ h => R.dih_of_not h
  pow := by
    refine Equiv.ext fun p => ?_
    rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
    exact R.dih_five p

/-- **Coverage is kept.** If `σ` moves every partition of `n`, so does the rule through conjugation. -/
theorem viaConj_total (h : ∀ p, R.dom p) (p : Nat.Partition n) : R.viaConj.dom p := by
  show R.DihDom p
  rcases zmod5_cases (rc p) with h0 | h0 | h0 | h0 | h0
  · exact Or.inl ⟨h p, Or.inl h0⟩
  · exact Or.inl ⟨h p, Or.inr (Or.inl h0)⟩
  · exact Or.inl ⟨h p, Or.inr (Or.inr h0)⟩
  · exact Or.inr ⟨h _, Or.inl h0⟩
  · exact Or.inr ⟨h _, Or.inr h0⟩

end RankPerm5

/-! ### The same reduction modulo 7

Here `σ` is used on classes 0, 1 and 2, and conjugation does the rest:

  0 → σ → 1 → σ → 2 → σ → 3 → conj → 4 → conj σ⁻¹ conj → 5 → conj σ⁻¹ conj → 6 → σ⁻¹ conj → 0.

So a complete natural rule modulo 7 needs three natural bijections: class 0 → 1, 1 → 2, 2 → 3.
-/

/-- Rank class modulo 7. -/
abbrev rc7 {n : ℕ} (p : Nat.Partition n) : ZMod 7 := ((rank p : ℤ) : ZMod 7)

theorem rc7_conjP {n : ℕ} (p : Nat.Partition n) : rc7 (conjP p) = - rc7 p := by
  unfold rc7; rw [rank_conjP]; push_cast; ring

namespace RankPermM

variable {n : ℕ} (R : RankPermM 7 n)

theorem rc7_perm {p : Nat.Partition n} (h : R.dom p) : rc7 (R.perm p) = rc7 p + 1 :=
  R.rank_up p h

theorem dom_symm7 {p : Nat.Partition n} (h : R.dom p) : R.dom (R.perm.symm p) := by
  rw [R.dom_iff]; simpa using h

theorem rc7_symm {p : Nat.Partition n} (h : R.dom p) : rc7 (R.perm.symm p) = rc7 p - 1 := by
  have := R.rc7_perm (R.dom_symm7 h)
  rw [Equiv.apply_symm_apply] at this
  rw [this]; ring

/-- The move through conjugation, modulo 7. -/
def cFun (p : Nat.Partition n) : Nat.Partition n :=
  if R.dom p ∧ (rc7 p = 0 ∨ rc7 p = 1 ∨ rc7 p = 2) then R.perm p
  else if R.dom p ∧ rc7 p = 3 then conjP p
  else if R.dom (conjP p) ∧ (rc7 p = 4 ∨ rc7 p = 5) then conjP (R.perm.symm (conjP p))
  else if R.dom (conjP p) ∧ rc7 p = 6 then R.perm.symm (conjP p)
  else p

/-- Where it acts. -/
def CDom (p : Nat.Partition n) : Prop :=
  (R.dom p ∧ (rc7 p = 0 ∨ rc7 p = 1 ∨ rc7 p = 2 ∨ rc7 p = 3)) ∨
    (R.dom (conjP p) ∧ (rc7 p = 4 ∨ rc7 p = 5 ∨ rc7 p = 6))

instance : DecidablePred R.CDom := fun p => by unfold CDom; infer_instance

theorem zmod7_cases (x : ZMod 7) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
  fin_cases x <;> simp

/-- The seven points of the orbit of a class-0 point `q`. -/
def orb (q : Nat.Partition n) : Fin 7 → Nat.Partition n
  | 0 => q
  | 1 => R.perm q
  | 2 => R.perm (R.perm q)
  | 3 => R.perm (R.perm (R.perm q))
  | 4 => conjP (R.perm (R.perm (R.perm q)))
  | 5 => conjP (R.perm (R.perm q))
  | 6 => conjP (R.perm q)

theorem c_orbit {q : Nat.Partition n} (hd : R.dom q) (h0 : rc7 q = 0) (i : Fin 7) :
    R.cFun (R.orb q i) = R.orb q (i + 1) := by
  have d1 : R.dom (R.perm q) := (R.dom_iff q).1 hd
  have d2 : R.dom (R.perm (R.perm q)) := (R.dom_iff _).1 d1
  have d3 : R.dom (R.perm (R.perm (R.perm q))) := (R.dom_iff _).1 d2
  have r1 : rc7 (R.perm q) = 1 := by rw [R.rc7_perm hd, h0]; ring
  have r2 : rc7 (R.perm (R.perm q)) = 2 := by rw [R.rc7_perm d1, r1]; ring
  have r3 : rc7 (R.perm (R.perm (R.perm q))) = 3 := by rw [R.rc7_perm d2, r2]; ring
  have r4 : rc7 (conjP (R.perm (R.perm (R.perm q)))) = 4 := by rw [rc7_conjP, r3]; decide
  have r5 : rc7 (conjP (R.perm (R.perm q))) = 5 := by rw [rc7_conjP, r2]; decide
  have r6 : rc7 (conjP (R.perm q)) = 6 := by rw [rc7_conjP, r1]; decide
  fin_cases i <;> simp only [orb, cFun, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd]
  · rw [if_pos ⟨hd, Or.inl h0⟩]
  · rw [if_pos ⟨d1, Or.inr (Or.inl r1)⟩]
  · rw [if_pos ⟨d2, Or.inr (Or.inr r2)⟩]
  · rw [if_neg (by rintro ⟨-, h | h | h⟩ <;> rw [r3] at h <;> exact absurd h (by decide)),
      if_pos ⟨d3, r3⟩]
  · rw [if_neg (by rintro ⟨-, h | h | h⟩ <;> rw [r4] at h <;> exact absurd h (by decide)),
      if_neg (by rintro ⟨-, h⟩; rw [r4] at h; exact absurd h (by decide)), conjP_conjP,
      if_pos ⟨d3, Or.inl r4⟩, Equiv.symm_apply_apply]
  · rw [if_neg (by rintro ⟨-, h | h | h⟩ <;> rw [r5] at h <;> exact absurd h (by decide)),
      if_neg (by rintro ⟨-, h⟩; rw [r5] at h; exact absurd h (by decide)), conjP_conjP,
      if_pos ⟨d2, Or.inr r5⟩, Equiv.symm_apply_apply]
  · rw [if_neg (by rintro ⟨-, h | h | h⟩ <;> rw [r6] at h <;> exact absurd h (by decide)),
      if_neg (by rintro ⟨-, h⟩; rw [r6] at h; exact absurd h (by decide)), conjP_conjP,
      if_neg (by rintro ⟨-, h | h⟩ <;> rw [r6] at h <;> exact absurd h (by decide)),
      if_pos ⟨d1, r6⟩, Equiv.symm_apply_apply]

theorem orb_dom {q : Nat.Partition n} (hd : R.dom q) (h0 : rc7 q = 0) (i : Fin 7) :
    R.CDom (R.orb q i) ∧ rc7 (R.orb q i) = (i : ZMod 7) := by
  have d1 : R.dom (R.perm q) := (R.dom_iff q).1 hd
  have d2 : R.dom (R.perm (R.perm q)) := (R.dom_iff _).1 d1
  have d3 : R.dom (R.perm (R.perm (R.perm q))) := (R.dom_iff _).1 d2
  have r1 : rc7 (R.perm q) = 1 := by rw [R.rc7_perm hd, h0]; ring
  have r2 : rc7 (R.perm (R.perm q)) = 2 := by rw [R.rc7_perm d1, r1]; ring
  have r3 : rc7 (R.perm (R.perm (R.perm q))) = 3 := by rw [R.rc7_perm d2, r2]; ring
  have r4 : rc7 (conjP (R.perm (R.perm (R.perm q)))) = 4 := by rw [rc7_conjP, r3]; decide
  have r5 : rc7 (conjP (R.perm (R.perm q))) = 5 := by rw [rc7_conjP, r2]; decide
  have r6 : rc7 (conjP (R.perm q)) = 6 := by rw [rc7_conjP, r1]; decide
  fin_cases i <;> simp only [orb, CDom, conjP_conjP, Fin.reduceFinMk, Fin.isValue]
  · exact ⟨Or.inl ⟨hd, Or.inl h0⟩, by rw [h0]⟩
  · exact ⟨Or.inl ⟨d1, Or.inr (Or.inl r1)⟩, by rw [r1]⟩
  · exact ⟨Or.inl ⟨d2, Or.inr (Or.inr (Or.inl r2))⟩, by rw [r2]⟩
  · exact ⟨Or.inl ⟨d3, Or.inr (Or.inr (Or.inr r3))⟩, by rw [r3]⟩
  · exact ⟨Or.inr ⟨d3, Or.inl r4⟩, by rw [r4]⟩
  · exact ⟨Or.inr ⟨d2, Or.inr (Or.inl r5)⟩, by rw [r5]⟩
  · exact ⟨Or.inr ⟨d1, Or.inr (Or.inr r6)⟩, by rw [r6]⟩

theorem c_cover {p : Nat.Partition n} (h : R.CDom p) :
    ∃ q, R.dom q ∧ rc7 q = 0 ∧ ∃ i, p = R.orb q i := by
  rcases h with ⟨hd, h | h | h | h⟩ | ⟨hd, h | h | h⟩
  · exact ⟨p, hd, h, 0, rfl⟩
  · exact ⟨R.perm.symm p, R.dom_symm7 hd, by rw [R.rc7_symm hd, h]; ring, 1, by simp [orb]⟩
  · have d1 := R.dom_symm7 hd
    exact ⟨R.perm.symm (R.perm.symm p), R.dom_symm7 d1,
      by rw [R.rc7_symm d1, R.rc7_symm hd, h]; ring, 2, by simp [orb]⟩
  · have d1 := R.dom_symm7 hd
    have d2 := R.dom_symm7 d1
    exact ⟨R.perm.symm (R.perm.symm (R.perm.symm p)), R.dom_symm7 d2,
      by rw [R.rc7_symm d2, R.rc7_symm d1, R.rc7_symm hd, h]; ring, 3, by simp [orb]⟩
  · have h3 : rc7 (conjP p) = 3 := by rw [rc7_conjP, h]; decide
    have d1 := R.dom_symm7 hd
    have d2 := R.dom_symm7 d1
    exact ⟨R.perm.symm (R.perm.symm (R.perm.symm (conjP p))), R.dom_symm7 d2,
      by rw [R.rc7_symm d2, R.rc7_symm d1, R.rc7_symm hd, h3]; ring, 4,
      by simp [orb, conjP_conjP]⟩
  · have h2 : rc7 (conjP p) = 2 := by rw [rc7_conjP, h]; decide
    have d1 := R.dom_symm7 hd
    exact ⟨R.perm.symm (R.perm.symm (conjP p)), R.dom_symm7 d1,
      by rw [R.rc7_symm d1, R.rc7_symm hd, h2]; ring, 5, by simp [orb, conjP_conjP]⟩
  · have h1 : rc7 (conjP p) = 1 := by rw [rc7_conjP, h]; decide
    exact ⟨R.perm.symm (conjP p), R.dom_symm7 hd,
      by rw [R.rc7_symm hd, h1]; ring, 6, by simp [orb, conjP_conjP]⟩

theorem c_of_not {p : Nat.Partition n} (h : ¬ R.CDom p) : R.cFun p = p := by
  unfold CDom at h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  unfold cFun
  rw [if_neg (fun ⟨hd, hr⟩ => by have := h1 hd; tauto),
    if_neg (fun ⟨hd, hr⟩ => by have := h1 hd; tauto),
    if_neg (fun ⟨hd, hr⟩ => by have := h2 hd; tauto),
    if_neg (fun ⟨hd, hr⟩ => by have := h2 hd; tauto)]

theorem c_iter {q : Nat.Partition n} (hd : R.dom q) (h0 : rc7 q = 0) (i : Fin 7) (k : ℕ) :
    R.cFun^[k] (R.orb q i) = R.orb q (i + k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, R.c_orbit hd h0, ih]
    congr 1; push_cast; ring

theorem c_seven (p : Nat.Partition n) : R.cFun^[7] p = p := by
  by_cases h : R.CDom p
  · obtain ⟨q, hq, h0, i, rfl⟩ := R.c_cover h
    rw [R.c_iter hq h0]
    congr 1
    exact add_eq_left.2 rfl
  · exact Function.iterate_fixed (R.c_of_not h) 7

theorem c_dom_iff (p : Nat.Partition n) : R.CDom p ↔ R.CDom (R.cFun p) := by
  constructor
  · intro h
    obtain ⟨q, hq, h0, i, rfl⟩ := R.c_cover h
    rw [R.c_orbit hq h0]; exact (R.orb_dom hq h0 _).1
  · intro h; by_contra hp; rw [R.c_of_not hp] at h; exact hp h

theorem rc7_c {p : Nat.Partition n} (h : R.CDom p) : rc7 (R.cFun p) = rc7 p + 1 := by
  obtain ⟨q, hq, h0, i, rfl⟩ := R.c_cover h
  rw [R.c_orbit hq h0, (R.orb_dom hq h0 _).2, (R.orb_dom hq h0 _).2]

/-- **The rule through conjugation, modulo 7.** -/
def viaConj : RankPermM 7 n where
  perm :=
    { toFun := R.cFun
      invFun := R.cFun^[6]
      left_inv := fun p => (Function.iterate_succ_apply R.cFun 6 p).symm.trans (R.c_seven p)
      right_inv := fun p => (Function.iterate_succ_apply' R.cFun 6 p).symm.trans (R.c_seven p) }
  dom := R.CDom
  decDom := inferInstance
  rank_up := fun _ h => R.rc7_c h
  dom_iff := R.c_dom_iff
  fix := fun _ h => R.c_of_not h
  pow := by
    refine Equiv.ext fun p => ?_
    rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
    exact R.c_seven p

/-- **Coverage is kept**, modulo 7. -/
theorem viaConj_total (h : ∀ p, R.dom p) (p : Nat.Partition n) : R.viaConj.dom p := by
  show R.CDom p
  rcases zmod7_cases (rc7 p) with h0 | h0 | h0 | h0 | h0 | h0 | h0
  · exact Or.inl ⟨h p, Or.inl h0⟩
  · exact Or.inl ⟨h p, Or.inr (Or.inl h0)⟩
  · exact Or.inl ⟨h p, Or.inr (Or.inr (Or.inl h0))⟩
  · exact Or.inl ⟨h p, Or.inr (Or.inr (Or.inr h0))⟩
  · exact Or.inr ⟨h _, Or.inl h0⟩
  · exact Or.inr ⟨h _, Or.inr (Or.inl h0)⟩
  · exact Or.inr ⟨h _, Or.inr (Or.inr h0)⟩

/-- Only the values of `σ` on rank classes 0, 1 and 2 enter the new rule. -/
theorem viaConj_uses (p : Nat.Partition n) :
    R.viaConj.perm p = R.cFun p := rfl

end RankPermM

end OPAC001
