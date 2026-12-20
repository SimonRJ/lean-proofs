/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# String-pairing tables for `m = 7`

The keys are checked by the kernel in `GlaisherStarSevenK00` … `GlaisherStarSevenK12`, three per
file so that each file stays within memory.
-/
import OPAC001.GlaisherStarSevenK12

namespace OPAC001

theorem stabOK7_2 : ∀ K ∈ List.range 17, STabOK 7 2 K := by
  intro K hK
  simp only [List.mem_range] at hK
  interval_cases K
  exacts [stab7_2_0, stab7_2_1, stab7_2_2, stab7_2_3, stab7_2_4, stab7_2_5, stab7_2_6, stab7_2_7, stab7_2_8, stab7_2_9, stab7_2_10, stab7_2_11, stab7_2_12, stab7_2_13, stab7_2_14, stab7_2_15, stab7_2_16]

theorem stabOK7_3 : ∀ K ∈ List.range 22, STabOK 7 3 K := by
  intro K hK
  simp only [List.mem_range] at hK
  interval_cases K
  exacts [stab7_3_0, stab7_3_1, stab7_3_2, stab7_3_3, stab7_3_4, stab7_3_5, stab7_3_6, stab7_3_7, stab7_3_8, stab7_3_9, stab7_3_10, stab7_3_11, stab7_3_12, stab7_3_13, stab7_3_14, stab7_3_15, stab7_3_16, stab7_3_17, stab7_3_18, stab7_3_19, stab7_3_20, stab7_3_21]

/-- **The doubling string table for `m = 7`.** -/
def sTable72 : STable 7 2 :=
  STable.ofKeys 7 2 (by norm_num) (fun M => if 10 ≤ M then 10 + (M - 10) % 7 else M) (List.range 17)
    (fun M => by dsimp only; split_ifs <;> simp <;> omega) stabOK7_2
    (fun M e => by
      dsimp only
      split_ifs with h
      · unfold UMem
        constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> exact ⟨h1, by omega, by omega, by omega, h5⟩
      · exact Iff.rfl)
    (fun M e he => by
      dsimp only
      split_ifs with h
      · unfold ures
        have := he.1
        rw [show (M - 2 * e.1) % 7 = (10 + (M - 10) % 7 - 2 * e.1) % 7 by omega]
      · rfl)

/-- **The tripling string table for `m = 7`.** -/
def sTable73 : STable 7 3 :=
  STable.ofKeys 7 3 (by norm_num) (fun M => if 15 ≤ M then 15 + (M - 15) % 7 else M) (List.range 22)
    (fun M => by dsimp only; split_ifs <;> simp <;> omega) stabOK7_3
    (fun M e => by
      dsimp only
      split_ifs with h
      · unfold UMem
        constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> exact ⟨h1, by omega, by omega, by omega, h5⟩
      · exact Iff.rfl)
    (fun M e he => by
      dsimp only
      split_ifs with h
      · unfold ures
        have := he.1
        rw [show (M - 3 * e.1) % 7 = (15 + (M - 15) % 7 - 3 * e.1) % 7 by omega]
      · rfl)

/-- **For `m = 7`, for every `n`:** block rule, string pairing across Glaisher groups and the
reordered crystal rule together are an explicit permutation of order 7 that raises Dyson's rank
by 1 modulo 7 on the partitions they move; so those partitions are equidistributed. -/
theorem star_seven_equidistributed (n : ℕ) (x y : ZMod 7) :
    (Finset.univ.filter fun p : {p : Nat.Partition n // StarDomain sTable72 sTable73 starOrder p} =>
        ((rank p.1 : ℤ) : ZMod 7) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition n // StarDomain sTable72 sTable73 starOrder p} =>
        ((rank p.1 : ℤ) : ZMod 7) = y).card :=
  starDomain_equidistributed sTable72 sTable73 starOrder starOrder_adj2 starOrder_adj3 (by decide)
    n x y

theorem starPerm_seven_pow (n : ℕ) :
    starPerm sTable72 sTable73 starOrder starOrder_adj2 starOrder_adj3 (by norm_num) n ^ 7 = 1 :=
  starPerm_pow sTable72 sTable73 starOrder starOrder_adj2 starOrder_adj3 (by norm_num) n

end OPAC001
