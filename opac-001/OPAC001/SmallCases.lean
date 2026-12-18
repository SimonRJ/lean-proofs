/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Kernel-checked small cases of Dyson's rank statements

Each count below is evaluated by the Lean kernel with `decide +kernel`, through the verified
enumeration in `OPAC001.Enumerate`. No `native_decide` is used, so no compiled code is
trusted. The corollaries give the existence of rank 5-cycles for `5k + 4 ≤ 29` and rank
7-cycles for `7k + 5 ≤ 26`.

These are finite checks. Frank Garvan has checked far larger ranges by computer. They are
included so the formal statement is anchored to real data, not as progress on OPAC-001.
-/
import OPAC001.Enumerate

namespace OPAC001

set_option maxRecDepth 100000

/-! ### Partition numbers -/

theorem card_partition_4 : Fintype.card (Nat.Partition 4) = 5 := by
  rw [card_partition_eq]; decide +kernel
theorem card_partition_9 : Fintype.card (Nat.Partition 9) = 30 := by
  rw [card_partition_eq]; decide +kernel
theorem card_partition_14 : Fintype.card (Nat.Partition 14) = 135 := by
  rw [card_partition_eq]; decide +kernel
theorem card_partition_19 : Fintype.card (Nat.Partition 19) = 490 := by
  rw [card_partition_eq]; decide +kernel
theorem card_partition_24 : Fintype.card (Nat.Partition 24) = 1575 := by
  rw [card_partition_eq]; decide +kernel
theorem card_partition_29 : Fintype.card (Nat.Partition 29) = 4565 := by
  rw [card_partition_eq]; decide +kernel
theorem card_partition_5 : Fintype.card (Nat.Partition 5) = 7 := by
  rw [card_partition_eq]; decide +kernel
theorem card_partition_12 : Fintype.card (Nat.Partition 12) = 77 := by
  rw [card_partition_eq]; decide +kernel
theorem card_partition_26 : Fintype.card (Nat.Partition 26) = 2436 := by
  rw [card_partition_eq]; decide +kernel

/-! ### Rank classes modulo 5 on `5k + 4` -/

theorem rankClass5_4 : ∀ a : ZMod 5, (rankClass 5 4 a).card = 1 := by
  intro a; rw [card_rankClass_eq]; revert a; decide +kernel
theorem rankClass5_9 : ∀ a : ZMod 5, (rankClass 5 9 a).card = 6 := by
  intro a; rw [card_rankClass_eq]; revert a; decide +kernel
theorem rankClass5_14 : ∀ a : ZMod 5, (rankClass 5 14 a).card = 27 := by
  intro a; rw [card_rankClass_eq]; revert a; decide +kernel
theorem rankClass5_19 : ∀ a : ZMod 5, (rankClass 5 19 a).card = 98 := by
  intro a; rw [card_rankClass_eq]; revert a; decide +kernel
theorem rankClass5_24 : ∀ a : ZMod 5, (rankClass 5 24 a).card = 315 := by
  intro a; rw [card_rankClass_eq]; revert a; decide +kernel
theorem rankClass5_29 : ∀ a : ZMod 5, (rankClass 5 29 a).card = 913 := by
  intro a; rw [card_rankClass_eq]; revert a; decide +kernel

/-! ### Rank classes modulo 7 on `7k + 5` -/

theorem rankClass7_5 : ∀ a : ZMod 7, (rankClass 7 5 a).card = 1 := by
  intro a; rw [card_rankClass_eq]; revert a; decide +kernel
theorem rankClass7_12 : ∀ a : ZMod 7, (rankClass 7 12 a).card = 11 := by
  intro a; rw [card_rankClass_eq]; revert a; decide +kernel
theorem rankClass7_19 : ∀ a : ZMod 7, (rankClass 7 19 a).card = 70 := by
  intro a; rw [card_rankClass_eq]; revert a; decide +kernel
theorem rankClass7_26 : ∀ a : ZMod 7, (rankClass 7 26 a).card = 348 := by
  intro a; rw [card_rankClass_eq]; revert a; decide +kernel

/-! ### Consequences -/

/-- Dyson's mod 5 statement holds for `5k + 4` with `k ≤ 5`, that is, up to `29`. -/
theorem dysonRank5_upTo (k : ℕ) (hk : k ≤ 5) (a b : ZMod 5) :
    (rankClass 5 (5 * k + 4) a).card = (rankClass 5 (5 * k + 4) b).card := by
  interval_cases k
  · rw [rankClass5_4, rankClass5_4]
  · rw [rankClass5_9, rankClass5_9]
  · rw [rankClass5_14, rankClass5_14]
  · rw [rankClass5_19, rankClass5_19]
  · rw [rankClass5_24, rankClass5_24]
  · rw [rankClass5_29, rankClass5_29]

/-- Dyson's mod 7 statement holds for `7k + 5` with `k ≤ 3`, that is, up to `26`. -/
theorem dysonRank7_upTo (k : ℕ) (hk : k ≤ 3) (a b : ZMod 7) :
    (rankClass 7 (7 * k + 5) a).card = (rankClass 7 (7 * k + 5) b).card := by
  interval_cases k
  · rw [rankClass7_5, rankClass7_5]
  · rw [rankClass7_12, rankClass7_12]
  · rw [rankClass7_19, rankClass7_19]
  · rw [rankClass7_26, rankClass7_26]

/-- Rank 5-cycles exist on the partitions of `5k + 4` for `k ≤ 5`. -/
theorem rankCycle5_upTo (k : ℕ) (hk : k ≤ 5) : Nonempty (RankCycle 5 (5 * k + 4)) :=
  (nonempty_rankCycle_iff 5 _).2 (dysonRank5_upTo k hk)

/-- Rank 7-cycles exist on the partitions of `7k + 5` for `k ≤ 3`. -/
theorem rankCycle7_upTo (k : ℕ) (hk : k ≤ 3) : Nonempty (RankCycle 7 (7 * k + 5)) :=
  (nonempty_rankCycle_iff 7 _).2 (dysonRank7_upTo k hk)

end OPAC001
