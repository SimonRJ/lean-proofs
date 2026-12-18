/-
`starPerm` together with the same-size cycles, for `n = 5k + 4` (draft, local only).
-/
import OPAC001.SameCycles

namespace OPAC001

namespace RankPerm5

variable {n : ℕ}

/-- **Union of two rank-raising permutations with disjoint domains.** -/
def union (R S : RankPerm5 n) (hdisj : ∀ p, S.dom p → ¬ R.dom p) : RankPerm5 n where
  perm := R.perm.trans S.perm
  dom := fun p => R.dom p ∨ S.dom p
  decDom := fun p => inferInstanceAs (Decidable (R.dom p ∨ S.dom p))
  rank_up := by
    have happ : ∀ p, (R.perm.trans S.perm) p = S.perm (R.perm p) := fun p => Equiv.trans_apply _ _ _
    rintro p (h | h)
    · rw [happ, S.fix _ fun hs => hdisj _ hs ((R.dom_iff p).1 h)]
      exact R.rank_up p h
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
    show S.perm (R.perm p) = p
    rw [R.fix p (fun hh => hp (Or.inl hh)), S.fix p (fun hh => hp (Or.inr hh))]
  pow := by
    have happ : ∀ p, (R.perm.trans S.perm) p = S.perm (R.perm p) := fun p => Equiv.trans_apply _ _ _
    refine Equiv.ext fun p => ?_
    rw [← Equiv.Perm.iterate_eq_pow, Equiv.Perm.one_apply]
    by_cases hr : R.dom p
    · rw [iterate_agree (f := R.perm) (g := R.perm.trans S.perm) (P := R.dom)
        (fun x hx => by rw [happ, S.fix _ fun hs => hdisj _ hs ((R.dom_iff x).1 hx)])
        (fun x hx => (R.dom_iff x).1 hx) hr 5, Equiv.Perm.iterate_eq_pow, R.pow,
        Equiv.Perm.one_apply]
    by_cases hs : S.dom p
    · rw [iterate_agree (f := S.perm) (g := R.perm.trans S.perm) (P := S.dom)
        (fun x hx => by rw [happ, R.fix x (hdisj x hx)])
        (fun x hx => (S.dom_iff x).1 hx) hs 5, Equiv.Perm.iterate_eq_pow, S.pow,
        Equiv.Perm.one_apply]
    · have key : ∀ j, (R.perm.trans S.perm)^[j] p = p := by
        intro j; induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih, happ, R.fix p hr, S.fix p hs]
      exact key 5

end RankPerm5

open InertFive

/-- `starPerm` alone, for `m = 5`, as a `RankPerm5`. -/
def starRP (k : ℕ) : RankPerm5 (5 * k + 4) where
  perm := starPerm5 k
  dom := SD5
  decDom := inferInstance
  rank_up := fun _ h => rank_starPerm5 k h
  dom_iff := sd5_iff k
  fix := fun _ h => starPerm5_of_not k h
  pow := starPerm5_pow k

/-- **`starPerm` and the same-size cycles together.** -/
def starSameRP (k : ℕ) : RankPerm5 (5 * k + 4) :=
  (starRP k).union (sameRP _) fun _ h => not_sd5_of_sameDom h

/-- **For every `n = 5k + 4`:** `starPerm` together with the 259 same-size region cycles is an
explicit permutation of order 5 that raises Dyson's rank by 1 modulo 5 on every partition it
moves, and fixes all others. So the partitions it moves are equidistributed among the five rank
classes. -/
theorem starSame_equidistributed (k : ℕ) (x y : ZMod 5) :
    (Finset.univ.filter fun p : {p : Nat.Partition (5 * k + 4) // SD5 p ∨ SameDom p} =>
        ((rank p.1 : ℤ) : ZMod 5) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition (5 * k + 4) // SD5 p ∨ SameDom p} =>
        ((rank p.1 : ℤ) : ZMod 5) = y).card :=
  (starSameRP k).equidistributed x y

theorem starSame_pow (k : ℕ) : (starSameRP k).perm ^ 5 = 1 := (starSameRP k).pow

end OPAC001
