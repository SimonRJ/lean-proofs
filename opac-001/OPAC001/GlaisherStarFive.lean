/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# String-pairing tables for `m = 5`

Every `M` defines a group. `U(M)` depends only on `M mod 5` once `c r ≤ M` for every member
`r ≤ 3`, so the keys `0, …, c·3 + 4` suffice. Each key is checked by the kernel.
-/
import OPAC001.GlaisherStar

namespace OPAC001

theorem stabOK5_2 : ∀ K ∈ List.range 11, STabOK 5 2 K := by decide +kernel
theorem stabOK5_3 : ∀ K ∈ List.range 14, STabOK 5 3 K := by decide +kernel

/-- **The doubling string table for `m = 5`.** -/
def sTable52 : STable 5 2 :=
  STable.ofKeys 5 2 (by norm_num) (fun M => if 6 ≤ M then 6 + (M - 6) % 5 else M) (List.range 11)
    (fun M => by dsimp only; split_ifs <;> simp <;> omega) stabOK5_2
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
        rw [show (M - 2 * e.1) % 5 = (6 + (M - 6) % 5 - 2 * e.1) % 5 by omega]
      · rfl)

/-- **The tripling string table for `m = 5`.** -/
def sTable53 : STable 5 3 :=
  STable.ofKeys 5 3 (by norm_num) (fun M => if 9 ≤ M then 9 + (M - 9) % 5 else M) (List.range 14)
    (fun M => by dsimp only; split_ifs <;> simp <;> omega) stabOK5_3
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
        rw [show (M - 3 * e.1) % 5 = (9 + (M - 9) % 5 - 3 * e.1) % 5 by omega]
      · rfl)

/-- **For `m = 5`, for every `n`:** the block rule, string pairing across Glaisher groups
(doubling, then tripling) and the reordered crystal rule are together an explicit permutation of
order 5 that raises Dyson's rank by 1 modulo 5 on the partitions they move; so those partitions
are equidistributed. -/
theorem star_five_equidistributed (n : ℕ) (x y : ZMod 5) :
    (Finset.univ.filter fun p : {p : Nat.Partition n // StarDomain sTable52 sTable53 starOrder p} =>
        ((rank p.1 : ℤ) : ZMod 5) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition n // StarDomain sTable52 sTable53 starOrder p} =>
        ((rank p.1 : ℤ) : ZMod 5) = y).card :=
  starDomain_equidistributed sTable52 sTable53 starOrder starOrder_adj2 starOrder_adj3 (by decide)
    n x y

theorem starPerm_five_pow (n : ℕ) :
    starPerm sTable52 sTable53 starOrder starOrder_adj2 starOrder_adj3 (by norm_num) n ^ 5 = 1 :=
  starPerm_pow sTable52 sTable53 starOrder starOrder_adj2 starOrder_adj3 (by norm_num) n

end OPAC001
