/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Enumeration helpers for the small-n coverage checks

`sortedParts_mem_gen`: every partition of `n` appears in the enumeration `gen n n n`;
`gen_split`: a check over `gen` can be split by the largest part.
-/
import OPAC001.Enumerate
import OPAC001.DurfeeBlocks

namespace OPAC001

theorem sortedParts_mem_gen {n : ℕ} (p : Nat.Partition n) : sortedParts p ∈ gen n n n := by
  refine mem_gen_of_valid n n n _ ⟨sortedParts_sorted p,
    fun x hx => ⟨sortedParts_pos p x hx, ?_⟩, sortedParts_sum p⟩ le_rfl
  rw [← sortedParts_sum p]; exact List.le_sum_of_mem hx

theorem sortedParts_injective {n : ℕ} {p q : Nat.Partition n}
    (h : sortedParts p = sortedParts q) : p = q :=
  Nat.Partition.ext (by rw [← coe_sortedParts p, h, coe_sortedParts])

/-- Splitting an enumeration by its largest part: to check `P` on `gen (f + 1) k n` it suffices
to check `P (j :: t)` for each largest part `j` and each `t ∈ gen f j (n - j)`. -/
theorem gen_split {P : List ℕ → Prop} {f k n : ℕ} (hn : n ≠ 0)
    (h : ∀ j, 1 ≤ j → j < 1 + min k n → ∀ t ∈ gen f j (n - j), P (j :: t)) :
    ∀ l ∈ gen (f + 1) k n, P l := by
  intro l hl
  simp only [gen, hn, if_false, List.mem_flatMap, List.mem_range'_1, List.mem_map] at hl
  obtain ⟨j, ⟨hj1, hj2⟩, t, ht, rfl⟩ := hl
  exact h j hj1 hj2 t ht

end OPAC001
