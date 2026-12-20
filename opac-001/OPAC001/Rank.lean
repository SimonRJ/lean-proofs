/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# OPAC-001: Dyson's rank, rank classes and rank-cycling bijections

This file sets up the objects in OPAC-001 ("The rank and cranks", Dennis Stanton,
Open Problems in Algebraic Combinatorics, 2 September 2019).

* `OPAC001.rank` is Dyson's rank: the largest part minus the number of parts.
* `OPAC001.rankClass m n a` is the set of partitions of `n` whose rank is `a` modulo `m`.
* `OPAC001.RankCycle m n` is a permutation `σ` of the partitions of `n` that raises the
  rank by one modulo `m` and satisfies `σ ^ m = 1`. OPAC-001 asks for an *explicit,
  natural* rank cycle for `m = 5, n = 5k + 4` and for `m = 7, n = 7k + 5`.

The main result, `OPAC001.nonempty_rankCycle_iff`, shows that a rank cycle exists exactly
when all `m` rank classes have the same size. So the existence of *some* rank cycle carries
no more information than Dyson's equidistribution statement (the theorem of Atkin and
Swinnerton-Dyer, 1954). The open content of OPAC-001 is the word "natural". That word
cannot be written as a Lean proposition, so this project does not claim to settle it.
-/
import Mathlib.Combinatorics.Enumerative.Partition
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace OPAC001

open Finset

set_option linter.unusedSectionVars false

/-- Dyson's rank of a partition: its largest part minus its number of parts.
For the empty partition of `0` this is `0`. -/
def rank {n : ℕ} (p : Nat.Partition n) : ℤ :=
  (p.parts.sup : ℤ) - (Multiset.card p.parts : ℤ)

/-- The partitions of `n` whose rank is congruent to `a` modulo `m`. -/
def rankClass (m n : ℕ) (a : ZMod m) : Finset (Nat.Partition n) :=
  univ.filter fun p => ((rank p : ℤ) : ZMod m) = a

/-- A *rank cycle* of order `m` on the partitions of `n`: a permutation that raises the rank
by one modulo `m` and whose `m`-th power is the identity. Each orbit therefore visits the
`m` rank classes in cyclic order. -/
structure RankCycle (m n : ℕ) where
  /-- the permutation of the partitions of `n` -/
  σ : Equiv.Perm (Nat.Partition n)
  /-- the rank goes up by one modulo `m` -/
  rank_succ : ∀ p, ((rank (σ p) : ℤ) : ZMod m) = ((rank p : ℤ) : ZMod m) + 1
  /-- applying the permutation `m` times gives the identity -/
  pow_eq_one : σ ^ m = 1

/-! ### A general lemma about functions to `ZMod m` -/

section General

variable {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}

/-- If a permutation raises `f` by one, then consecutive fibres of `f` have equal size. -/
theorem card_fiber_succ (f : α → ZMod m) (σ : Equiv.Perm α)
    (hσ : ∀ x, f (σ x) = f x + 1) (a : ZMod m) :
    (univ.filter fun x => f x = a).card = (univ.filter fun x => f x = a + 1).card := by
  refine Finset.card_bij (fun x _ => σ x) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [hσ, hx]
  · intro x _ y _ h
    exact σ.injective h
  · intro y hy
    refine ⟨σ.symm y, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    have h := hσ (σ.symm y)
    rw [Equiv.apply_symm_apply, hy] at h
    exact (add_right_cancel h).symm

/-- If a permutation raises `f` by one, then all fibres of `f` have equal size. -/
theorem card_fiber_eq_of_perm [NeZero m] (f : α → ZMod m) (σ : Equiv.Perm α)
    (hσ : ∀ x, f (σ x) = f x + 1) (a b : ZMod m) :
    (univ.filter fun x => f x = a).card = (univ.filter fun x => f x = b).card := by
  have key : ∀ k : ℕ,
      (univ.filter fun x => f x = a).card = (univ.filter fun x => f x = a + k).card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, card_fiber_succ f σ hσ (a + k)]
      push_cast
      rw [add_assoc]
  have hb : b = a + ((b - a).val : ZMod m) := by
    rw [ZMod.natCast_zmod_val]
    ring
  rw [hb]
  exact key _

/-- If all fibres of `f : α → ZMod m` have the same size, then `α` splits as
`ZMod m × Fin k` with `f` as the first coordinate. -/
noncomputable def fiberProdEquiv [NeZero m] (f : α → ZMod m)
    (h : ∀ a b : ZMod m,
      (univ.filter fun x => f x = a).card = (univ.filter fun x => f x = b).card) :
    α ≃ ZMod m × Fin (univ.filter fun x => f x = 0).card :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun a =>
        Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, h a 0])).trans
      (Equiv.sigmaEquivProd _ _))

theorem fiberProdEquiv_fst [NeZero m] (f : α → ZMod m)
    (h : ∀ a b : ZMod m,
      (univ.filter fun x => f x = a).card = (univ.filter fun x => f x = b).card) (x : α) :
    (fiberProdEquiv f h x).1 = f x := rfl

/-- The shift `(a, i) ↦ (a + 1, i)` on `ZMod m × β`. -/
def shift (m : ℕ) (β : Type*) : Equiv.Perm (ZMod m × β) :=
  Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl β)

theorem shift_pow_apply (β : Type*) (j : ℕ) (a : ZMod m) (i : β) :
    (shift m β ^ j) (a, i) = (a + j, i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [shift, add_assoc]

theorem shift_pow_self (β : Type*) : shift m β ^ m = 1 := by
  ext ⟨a, i⟩ <;> simp [shift_pow_apply]

/-- Equal fibres give a permutation that raises `f` by one and has order dividing `m`. -/
theorem exists_perm_of_card_fiber_eq [NeZero m] (f : α → ZMod m)
    (h : ∀ a b : ZMod m,
      (univ.filter fun x => f x = a).card = (univ.filter fun x => f x = b).card) :
    ∃ σ : Equiv.Perm α, (∀ x, f (σ x) = f x + 1) ∧ σ ^ m = 1 := by
  set E := fiberProdEquiv f h
  set S := shift m (Fin (univ.filter fun x => f x = 0).card)
  have hpow : ∀ j : ℕ, ∀ x, ((E.trans (S.trans E.symm)) ^ j) x = E.symm ((S ^ j) (E x)) := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      simp [Equiv.trans_apply]
  refine ⟨E.trans (S.trans E.symm), ?_, ?_⟩
  · intro x
    have h1 : f (E.symm (S (E x))) = (E (E.symm (S (E x)))).1 := (fiberProdEquiv_fst f h _).symm
    simp only [Equiv.trans_apply]
    rw [h1, Equiv.apply_symm_apply]
    show (E x).1 + 1 = f x + 1
    exact congrArg (· + 1) (fiberProdEquiv_fst f h x)
  · ext x
    rw [hpow m x, shift_pow_self]
    simp

end General

/-! ### Rank cycles exist exactly when the rank classes are equal -/

/-- **Rank cycles and equidistribution.** For `m ≥ 1`, a rank cycle of order `m` on the
partitions of `n` exists if and only if the `m` rank classes all have the same size. -/
theorem nonempty_rankCycle_iff (m n : ℕ) [NeZero m] :
    Nonempty (RankCycle m n) ↔ ∀ a b : ZMod m, (rankClass m n a).card = (rankClass m n b).card := by
  constructor
  · rintro ⟨c⟩ a b
    exact card_fiber_eq_of_perm (fun p => ((rank p : ℤ) : ZMod m)) c.σ c.rank_succ a b
  · intro h
    obtain ⟨σ, h1, h2⟩ := exists_perm_of_card_fiber_eq (fun p => ((rank p : ℤ) : ZMod m)) h
    exact ⟨⟨σ, h1, h2⟩⟩

/-- Equal rank classes have size `p(n) / m`. -/
theorem card_rankClass_mul (m n : ℕ) [NeZero m]
    (h : ∀ a b : ZMod m, (rankClass m n a).card = (rankClass m n b).card) (a : ZMod m) :
    m * (rankClass m n a).card = Fintype.card (Nat.Partition n) := by
  classical
  have hsum : ∑ b : ZMod m, (rankClass m n b).card = Fintype.card (Nat.Partition n) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun p => ((rank p : ℤ) : ZMod m)) (t := univ) (by simp)]
    rfl
  rw [← hsum, Finset.sum_congr rfl (fun b _ => h b a), Finset.sum_const, Finset.card_univ,
    ZMod.card, smul_eq_mul]

/-! ### The statements behind OPAC-001

Dyson conjectured in 1944, and Atkin and Swinnerton-Dyer proved in 1954, that the rank
classes are equal for `5k + 4` modulo `5` and for `7k + 5` modulo `7`. The mod 5 statement is
proved in this project (`OPAC001.DysonMap.dysonRank5`, via Dyson's map and Garvan's Hecke–Rogers
identities); the mod 7 statement is only recorded. Neither proof is a natural bijection. -/

/-- Dyson's rank conjecture modulo 5 (a theorem of Atkin and Swinnerton-Dyer, 1954;
proved in this project as `OPAC001.DysonMap.dysonRank5`). -/
def DysonRank5 : Prop :=
  ∀ k : ℕ, ∀ a b : ZMod 5, (rankClass 5 (5 * k + 4) a).card = (rankClass 5 (5 * k + 4) b).card

/-- Dyson's rank conjecture modulo 7 (a theorem of Atkin and Swinnerton-Dyer, 1954;
not formalised in this project). -/
def DysonRank7 : Prop :=
  ∀ k : ℕ, ∀ a b : ZMod 7, (rankClass 7 (7 * k + 5) a).card = (rankClass 7 (7 * k + 5) b).card

/-- Some rank 5-cycle exists on every `5k + 4` exactly when Dyson's mod 5 statement holds. -/
theorem dysonRank5_iff : DysonRank5 ↔ ∀ k : ℕ, Nonempty (RankCycle 5 (5 * k + 4)) := by
  simp only [DysonRank5, nonempty_rankCycle_iff]

/-- Some rank 7-cycle exists on every `7k + 5` exactly when Dyson's mod 7 statement holds. -/
theorem dysonRank7_iff : DysonRank7 ↔ ∀ k : ℕ, Nonempty (RankCycle 7 (7 * k + 5)) := by
  simp only [DysonRank7, nonempty_rankCycle_iff]

end OPAC001
