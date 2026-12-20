/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Glaisher tables for `m = 7`

Doubling pairs qualify when `M = 4` or `M ≥ 9`; tripling pairs when `N ≥ 14` (the vanishing
coefficients of `F(y) P(y^c)` for `m = 7`). The keys are checked by the kernel in
`GlaisherSevenKeys2` and `GlaisherSevenKeys3`.
-/
import OPAC001.GlaisherSevenKeys3

namespace OPAC001

theorem tabOK7_2 : ∀ K ∈ [4, 9, 10, 11, 12, 13, 14, 15, 16], TabOK 7 2 K := by
  intro K hK
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [tabOK7_2_4, tabOK7_2_9, tabOK7_2_10, tabOK7_2_11, tabOK7_2_12, tabOK7_2_13, tabOK7_2_14, tabOK7_2_15, tabOK7_2_16]

theorem tabOK7_3 : ∀ K ∈ [14, 15, 16, 17, 18, 19, 20, 21], TabOK 7 3 K := by
  intro K hK
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [tabOK7_3_14, tabOK7_3_15, tabOK7_3_16, tabOK7_3_17, tabOK7_3_18, tabOK7_3_19, tabOK7_3_20, tabOK7_3_21]

/-- **The doubling table for `m = 7`.** -/
def gTable72 : GTable 7 2 :=
  GTable.ofKeys 7 2 (by norm_num) (fun M => M = 4 ∨ 9 ≤ M)
    (fun M => if 10 ≤ M then 10 + (M - 10) % 7 else M) [4, 9, 10, 11, 12, 13, 14, 15, 16]
    (fun M hM => by dsimp only at hM ⊢; split_ifs <;> simp <;> omega) tabOK7_2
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
        rw [show (M - 2 * e.1) % 7 = (10 + (M - 10) % 7 - 2 * e.1) % 7 by omega]
      · rfl)

/-- **The tripling table for `m = 7`.** -/
def gTable73 : GTable 7 3 :=
  GTable.ofKeys 7 3 (by norm_num) (fun N => 14 ≤ N)
    (fun N => if 15 ≤ N then 15 + (N - 15) % 7 else N) [14, 15, 16, 17, 18, 19, 20, 21]
    (fun N hN => by dsimp only at hN ⊢; split_ifs <;> simp <;> omega) tabOK7_3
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
        rw [show (N - 3 * e.1) % 7 = (15 + (N - 15) % 7 - 3 * e.1) % 7 by omega]
      · rfl)

/-- **For `m = 7`, for every `n`:** the block rule, the doubling and tripling Glaisher layers and
the crystal rule together are an explicit permutation of order 7 that raises Dyson's rank by 1
modulo 7 on the partitions they move; so those partitions are equidistributed. -/
theorem glaisher_seven_equidistributed (n : ℕ) (x y : ZMod 7) :
    (Finset.univ.filter fun p : {p : Nat.Partition n // GlaisherDomain gTable72 gTable73 p} =>
        ((rank p.1 : ℤ) : ZMod 7) = x).card =
      (Finset.univ.filter fun p : {p : Nat.Partition n // GlaisherDomain gTable72 gTable73 p} =>
        ((rank p.1 : ℤ) : ZMod 7) = y).card :=
  glaisherDomain_equidistributed gTable72 gTable73 (by decide) n x y

theorem glaisherPerm_seven_pow (n : ℕ) :
    glaisherPerm gTable72 gTable73 (by norm_num) n ^ 7 = 1 :=
  glaisherPerm_pow gTable72 gTable73 (by norm_num) n

end OPAC001
