/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Adding disjoint rank cycles to a rank-raising permutation (`m = 5`)

`RankPerm5 n` packages a permutation of the partitions of `n` of order 5 that raises the rank by
1 modulo 5 on its domain and fixes everything else. `RankPerm5.addCycle` adds one more explicit
5-cycle, disjoint from the domain, whose members have ranks `0, 1, 2, 3, 4` in order. Every
`RankPerm5` gives equidistribution on its domain.
-/
import OPAC001.TopCycleFive

namespace OPAC001

/-- A permutation of order 5 that raises the rank by 1 modulo 5 on its domain. -/
structure RankPerm5 (n : ℕ) where
  perm : Equiv.Perm (Nat.Partition n)
  dom : Nat.Partition n → Prop
  decDom : DecidablePred dom
  rank_up : ∀ p, dom p → ((rank (perm p) : ℤ) : ZMod 5) = ((rank p : ℤ) : ZMod 5) + 1
  dom_iff : ∀ p, dom p ↔ dom (perm p)
  fix : ∀ p, ¬ dom p → perm p = p
  pow : perm ^ 5 = 1

attribute [instance] RankPerm5.decDom

namespace RankPerm5

variable {n : ℕ}

/-- Equidistribution on the domain. -/
theorem equidistributed (R : RankPerm5 n) (x y : ZMod 5) :
    (Finset.univ.filter fun p : {p : Nat.Partition n // R.dom p} =>
        ((rank p.1 : ℤ) : ZMod 5) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition n // R.dom p} =>
        ((rank p.1 : ℤ) : ZMod 5) = y).card := by
  let σ : Equiv.Perm {p : Nat.Partition n // R.dom p} := R.perm.subtypePerm R.dom_iff
  have hσ : ∀ q, ((rank (σ q).1 : ℤ) : ZMod 5) = ((rank q.1 : ℤ) : ZMod 5) + 1 := fun q => by
    simp only [σ, Equiv.Perm.subtypePerm_apply]
    exact R.rank_up _ q.2
  have := card_fiber_eq_of_perm
    (fun p : {p : Nat.Partition n // R.dom p} => ((rank p.1 : ℤ) : ZMod 5)) σ hσ x y
  exact this

/-- A 5-cycle whose members have ranks `0, 1, 2, 3, 4` in order. -/
structure Cyc5 (n : ℕ) where
  L : List (Nat.Partition n)
  nodup : L.Nodup
  len : L.length = 5
  res : ∀ i (hi : i < L.length), ((rank L[i] : ℤ) : ZMod 5) = (i : ZMod 5)

theorem Cyc5.rank_up (C : Cyc5 n) {p : Nat.Partition n} (hp : p ∈ C.L) :
    ((rank (C.L.formPerm p) : ℤ) : ZMod 5) = ((rank p : ℤ) : ZMod 5) + 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  rw [List.formPerm_apply_getElem _ C.nodup, C.res, C.res]
  have h5 := C.len
  rw [h5] at hi ⊢
  interval_cases i <;> decide

theorem Cyc5.pow (C : Cyc5 n) : C.L.formPerm ^ 5 = 1 := by
  have := List.formPerm_pow_length_eq_one_of_nodup (l := C.L) C.nodup
  rwa [C.len] at this

/-- **Add a disjoint 5-cycle.** -/
def addCycle (R : RankPerm5 n) (C : Cyc5 n) (hdisj : ∀ p ∈ C.L, ¬ R.dom p) : RankPerm5 n where
  perm := R.perm.trans C.L.formPerm
  dom := fun p => R.dom p ∨ p ∈ C.L
  decDom := fun p => inferInstanceAs (Decidable (R.dom p ∨ p ∈ C.L))
  rank_up := by
    have happ : ∀ p, (R.perm.trans C.L.formPerm) p = C.L.formPerm (R.perm p) :=
      fun p => Equiv.trans_apply _ _ _
    rintro p (h | h)
    · rw [happ, List.formPerm_apply_of_not_mem fun hm => hdisj _ hm ((R.dom_iff p).1 h)]
      exact R.rank_up p h
    · rw [happ, R.fix p (hdisj p h)]; exact C.rank_up h
  dom_iff := by
    have happ : ∀ p, (R.perm.trans C.L.formPerm) p = C.L.formPerm (R.perm p) :=
      fun p => Equiv.trans_apply _ _ _
    intro p
    constructor
    · rintro (h | h)
      · rw [happ, List.formPerm_apply_of_not_mem fun hm => hdisj _ hm ((R.dom_iff p).1 h)]
        exact Or.inl ((R.dom_iff p).1 h)
      · rw [happ, R.fix p (hdisj p h)]; exact Or.inr (List.formPerm_apply_mem_of_mem h)
    · intro h; by_contra hp
      push_neg at hp
      rw [happ, R.fix p (fun hh => hp.1 hh), List.formPerm_apply_of_not_mem hp.2] at h
      exact h.elim hp.1 hp.2
  fix := by
    intro p hp
    have h1 : ¬ R.dom p := fun hh => hp (Or.inl hh)
    have h2 : p ∉ C.L := fun hh => hp (Or.inr hh)
    show C.L.formPerm (R.perm p) = p
    rw [R.fix p h1, List.formPerm_apply_of_not_mem h2]
  pow := by
    have happ : ∀ p, (R.perm.trans C.L.formPerm) p = C.L.formPerm (R.perm p) :=
      fun p => Equiv.trans_apply _ _ _
    refine Equiv.ext fun p => ?_
    rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
    by_cases hr : R.dom p
    · rw [iterate_agree (f := R.perm) (g := R.perm.trans C.L.formPerm) (P := R.dom)
        (fun x hx => by
          rw [happ, List.formPerm_apply_of_not_mem fun hm => hdisj _ hm ((R.dom_iff x).1 hx)])
        (fun x hx => (R.dom_iff x).1 hx) hr 5, Equiv.Perm.iterate_eq_pow, R.pow,
        Equiv.Perm.one_apply]
    by_cases hc : p ∈ C.L
    · rw [iterate_agree (f := C.L.formPerm) (g := R.perm.trans C.L.formPerm)
        (P := fun x => x ∈ C.L) (fun x hx => by rw [happ, R.fix x (hdisj x hx)])
        (fun x hx => List.formPerm_apply_mem_of_mem hx) hc 5,
        Equiv.Perm.iterate_eq_pow, C.pow, Equiv.Perm.one_apply]
    · have key : ∀ j, (R.perm.trans C.L.formPerm)^[j] p = p := by
        intro j; induction j with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply', ih, happ, R.fix p hr, List.formPerm_apply_of_not_mem hc]
      exact key 5

/-- `addCycle` keeps the old rule on the old domain. -/
theorem addCycle_of_dom (R : RankPerm5 n) (C : Cyc5 n) (hdisj : ∀ p ∈ C.L, ¬ R.dom p)
    {p : Nat.Partition n} (h : R.dom p) : (R.addCycle C hdisj).perm p = R.perm p := by
  show C.L.formPerm (R.perm p) = R.perm p
  exact List.formPerm_apply_of_not_mem fun hm => hdisj _ hm ((R.dom_iff p).1 h)

end RankPerm5

end OPAC001
