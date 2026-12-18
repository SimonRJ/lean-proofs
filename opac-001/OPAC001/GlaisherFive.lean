/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Glaisher tables for `m = 5`

Doubling pairs qualify when `M = 2` or `M ≥ 5`; tripling pairs when `N ≥ 8` (these are the
`M` for which `U(M)` is equidistributed, i.e. the vanishing coefficients of
`F(y) P(y^c)`). `U(M)` depends only on `M mod 5` once `c·r ≤ M` for all `r ≤ 3`, so finitely
many keys suffice; each key is checked by the kernel.
-/
import OPAC001.Glaisher

namespace OPAC001

theorem tabOK5_2 : ∀ K ∈ [2, 5, 6, 7, 8, 9, 10], TabOK 5 2 K := by decide +kernel
theorem tabOK5_3 : ∀ K ∈ [8, 9, 10, 11, 12, 13], TabOK 5 3 K := by decide +kernel

/-- **The doubling table for `m = 5`.** -/
def gTable52 : GTable 5 2 :=
  GTable.ofKeys 5 2 (by norm_num) (fun M => M = 2 ∨ 5 ≤ M)
    (fun M => if 6 ≤ M then 6 + (M - 6) % 5 else M) [2, 5, 6, 7, 8, 9, 10]
    (fun M hM => by dsimp only at hM ⊢; split_ifs <;> simp <;> omega) tabOK5_2
    (fun M _ e => by
      dsimp only
      split_ifs with h
      · unfold UMem
        constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> exact ⟨h1, by omega, by omega, by omega, h5⟩
      · exact Iff.rfl)
    (fun M _ e he => by
      dsimp only
      split_ifs with h
      · unfold ures
        have := he.1
        rw [show (M - 2 * e.1) % 5 = (6 + (M - 6) % 5 - 2 * e.1) % 5 by omega]
      · rfl)

/-- **The tripling table for `m = 5`.** -/
def gTable53 : GTable 5 3 :=
  GTable.ofKeys 5 3 (by norm_num) (fun N => 8 ≤ N)
    (fun N => if 9 ≤ N then 9 + (N - 9) % 5 else N) [8, 9, 10, 11, 12, 13]
    (fun N hN => by dsimp only at hN ⊢; split_ifs <;> simp <;> omega) tabOK5_3
    (fun N _ e => by
      dsimp only
      split_ifs with h
      · unfold UMem
        constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> exact ⟨h1, by omega, by omega, by omega, h5⟩
      · exact Iff.rfl)
    (fun N _ e he => by
      dsimp only
      split_ifs with h
      · unfold ures
        have := he.1
        rw [show (N - 3 * e.1) % 5 = (9 + (N - 9) % 5 - 3 * e.1) % 5 by omega]
      · rfl)

/-- **For `m = 5`, for every `n`:** the block rule, the doubling and tripling Glaisher layers and
the crystal rule together are an explicit permutation of order 5 that raises Dyson's rank by 1
modulo 5 on the partitions they move; so those partitions are equidistributed. -/
theorem glaisher_five_equidistributed (n : ℕ) (x y : ZMod 5) :
    (Finset.univ.filter fun p : {p : Nat.Partition n // GlaisherDomain gTable52 gTable53 p} =>
        ((rank p.1 : ℤ) : ZMod 5) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition n // GlaisherDomain gTable52 gTable53 p} =>
        ((rank p.1 : ℤ) : ZMod 5) = y).card :=
  glaisherDomain_equidistributed gTable52 gTable53 (by decide) n x y

theorem glaisherPerm_five_pow (n : ℕ) :
    glaisherPerm gTable52 gTable53 (by norm_num) n ^ 5 = 1 :=
  glaisherPerm_pow gTable52 gTable53 (by norm_num) n

end OPAC001
