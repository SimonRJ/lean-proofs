/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Complementary reduced chains

A reduced chain with multiplicity `r` has states `c = 0, …, r`, and the state `c` contributes
`2c - r` to the rank. For odd `m` and `0 ≤ s ≤ m - 2`, the chains with multiplicities `s` and
`m - 2 - s` together have exactly `m` states, and their rank contributions hit every residue
modulo `m` exactly once (`complement_bijective`). This is the engine of the handover's
single-chain rule.

Encoding: a state `c` of the first chain is `u = c`; a state `c'` of the second chain is
`u = s + 1 + c'`. In both cases the contribution is `2u - s` modulo `m`
(`second_chain_contribution`), and `u ↦ 2u - s` is a bijection from `Fin m` onto `ZMod m`.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OPAC001

/-- For odd `m`, `u ↦ 2u - s` is a bijection `Fin m → ZMod m`. -/
theorem two_mul_sub_bijective {m : ℕ} (hm : Odd m) (s : ℤ) :
    Function.Bijective (fun u : Fin m => (2 * (u : ℤ) - s : ZMod m)) := by
  haveI : NeZero m := ⟨hm.pos.ne'⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro u v h
  simp only at h
  have h2 : (2 : ZMod m) * ((u : ℤ) : ZMod m) = 2 * ((v : ℤ) : ZMod m) := by
    push_cast at h ⊢; linear_combination h
  -- 2 is invertible modulo odd m
  obtain ⟨t, ht⟩ := hm
  have hunit : (2 : ZMod m) * ((t + 1 : ℕ) : ZMod m) = 1 := by
    have : ((2 * (t + 1) : ℕ) : ZMod m) = ((m + 1 : ℕ) : ZMod m) := by rw [ht]; ring_nf
    push_cast [ZMod.natCast_self] at this
    push_cast
    linear_combination this
  have huv : ((u : ℤ) : ZMod m) = ((v : ℤ) : ZMod m) := by
    have := congrArg (fun x => ((t + 1 : ℕ) : ZMod m) * x) h2
    simp only at this
    linear_combination this - (((u : ℤ) : ZMod m) - ((v : ℤ) : ZMod m)) * hunit
  have : ((u : ℕ) : ZMod m) = ((v : ℕ) : ZMod m) := by exact_mod_cast huv
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt] at this
  exact Fin.ext this

/-- A state `c'` of the complementary chain (multiplicity `m - 2 - s`), encoded as
`u = s + 1 + c'`, contributes `2u - s` modulo `m`. -/
theorem second_chain_contribution {m : ℕ} (s c' : ℤ) :
    (2 * c' - (m - 2 - s) : ZMod m) = (2 * (s + 1 + c') - s : ZMod m) := by
  have : ((m : ℤ) : ZMod m) = 0 := by exact_mod_cast ZMod.natCast_self m
  push_cast at this ⊢
  linear_combination -this

/-- **Complementary chains.** For odd `m` and `0 ≤ s ≤ m - 2`, the states of the chains with
multiplicities `s` and `m - 2 - s` (encoded by `u ∈ Fin m`) have rank contributions forming a
complete residue system modulo `m`. -/
theorem complement_bijective {m : ℕ} (hm : Odd m) (s : ℕ) :
    Function.Bijective (fun u : Fin m =>
      if (u : ℕ) ≤ s then (2 * (u : ℤ) - s : ZMod m)
      else (2 * ((u : ℤ) - s - 1) - ((m : ℤ) - 2 - s) : ZMod m)) := by
  have : (fun u : Fin m =>
      if (u : ℕ) ≤ s then (2 * (u : ℤ) - s : ZMod m)
      else (2 * ((u : ℤ) - s - 1) - ((m : ℤ) - 2 - s) : ZMod m)) =
      (fun u : Fin m => (2 * (u : ℤ) - s : ZMod m)) := by
    funext u
    split_ifs
    · rfl
    · have h := second_chain_contribution (m := m) (s : ℤ) ((u : ℤ) - s - 1)
      push_cast at h ⊢
      rw [h]; ring
  rw [this]
  simpa using two_mul_sub_bijective hm (s : ℤ)

end OPAC001
