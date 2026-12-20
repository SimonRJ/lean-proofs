/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Adding disjoint rank cycles, for any modulus `m`

`RankPermM m n` packages a permutation of the partitions of `n` of order `m` that raises the
rank by 1 modulo `m` on its domain and fixes everything else. `addCycle` adds one more explicit
`m`-cycle, disjoint from the domain, whose members have ranks `0, 1, …, m − 1` in order.
This is the `m`-general form of `Combine.lean` (which is written for `m = 5`).
-/
import OPAC001.TopCycleFive

namespace OPAC001

/-- A permutation of order `m` that raises the rank by 1 modulo `m` on its domain. -/
structure RankPermM (m n : ℕ) where
  perm : Equiv.Perm (Nat.Partition n)
  dom : Nat.Partition n → Prop
  decDom : DecidablePred dom
  rank_up : ∀ p, dom p → ((rank (perm p) : ℤ) : ZMod m) = ((rank p : ℤ) : ZMod m) + 1
  dom_iff : ∀ p, dom p ↔ dom (perm p)
  fix : ∀ p, ¬ dom p → perm p = p
  pow : perm ^ m = 1

attribute [instance] RankPermM.decDom

namespace RankPermM

variable {m n : ℕ}

/-- Equidistribution on the domain. -/
theorem equidistributed [NeZero m] (R : RankPermM m n) (x y : ZMod m) :
    (Finset.univ.filter fun p : {p : Nat.Partition n // R.dom p} =>
        ((rank p.1 : ℤ) : ZMod m) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition n // R.dom p} =>
        ((rank p.1 : ℤ) : ZMod m) = y).card := by
  let σ : Equiv.Perm {p : Nat.Partition n // R.dom p} := R.perm.subtypePerm R.dom_iff
  have hσ : ∀ q, ((rank (σ q).1 : ℤ) : ZMod m) = ((rank q.1 : ℤ) : ZMod m) + 1 := fun q => by
    simp only [σ, Equiv.Perm.subtypePerm_apply]
    exact R.rank_up _ q.2
  have := card_fiber_eq_of_perm
    (fun p : {p : Nat.Partition n // R.dom p} => ((rank p.1 : ℤ) : ZMod m)) σ hσ x y
  exact this

/-- An `m`-cycle whose members have ranks `0, 1, …, m − 1` in order. -/
structure Cyc (m n : ℕ) where
  L : List (Nat.Partition n)
  nodup : L.Nodup
  len : L.length = m
  res : ∀ i (hi : i < L.length), ((rank L[i] : ℤ) : ZMod m) = (i : ZMod m)

theorem Cyc.rank_up (C : Cyc m n) {p : Nat.Partition n} (hp : p ∈ C.L) :
    ((rank (C.L.formPerm p) : ℤ) : ZMod m) = ((rank p : ℤ) : ZMod m) + 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  rw [List.formPerm_apply_getElem _ C.nodup, C.res, C.res, C.len, ZMod.natCast_mod]
  push_cast; ring

theorem Cyc.pow (C : Cyc m n) : C.L.formPerm ^ m = 1 := by
  have := List.formPerm_pow_length_eq_one_of_nodup (l := C.L) C.nodup
  rwa [C.len] at this

/-- **Add a disjoint `m`-cycle.** -/
def addCycle (R : RankPermM m n) (C : Cyc m n) (hdisj : ∀ p ∈ C.L, ¬ R.dom p) :
    RankPermM m n where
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
        (fun x hx => (R.dom_iff x).1 hx) hr m, Equiv.Perm.iterate_eq_pow, R.pow,
        Equiv.Perm.one_apply]
    by_cases hc : p ∈ C.L
    · rw [iterate_agree (f := C.L.formPerm) (g := R.perm.trans C.L.formPerm)
        (P := fun x => x ∈ C.L) (fun x hx => by rw [happ, R.fix x (hdisj x hx)])
        (fun x hx => List.formPerm_apply_mem_of_mem hx) hc m,
        Equiv.Perm.iterate_eq_pow, C.pow, Equiv.Perm.one_apply]
    · have key : ∀ j, (R.perm.trans C.L.formPerm)^[j] p = p := by
        intro j; induction j with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply', ih, happ, R.fix p hr, List.formPerm_apply_of_not_mem hc]
      exact key m

/-- The domain of `addCycle`. -/
theorem addCycle_dom (R : RankPermM m n) (C : Cyc m n) (hdisj : ∀ p ∈ C.L, ¬ R.dom p)
    (p : Nat.Partition n) : (R.addCycle C hdisj).dom p ↔ R.dom p ∨ p ∈ C.L := Iff.rfl

end RankPermM

end OPAC001
