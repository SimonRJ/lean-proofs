/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# A locality lower bound for rank cycles

How "local" can a rank cycle be? Measure the move from a partition `λ` to `σ λ` by the
number of cells of the Young diagram that must be moved. For the all-ones partition `1ⁿ`
and any partition `μ` of `n`, that number is exactly `n - ℓ(μ)`, where `ℓ(μ)` is the
number of parts of `μ`.

`OPAC001.lower_bound_ones` shows that any permutation raising the rank by one modulo `m`
sends `1ⁿ` to a partition with `m + 1 ≤ 2 (n - ℓ)`. So at least `⌈(m + 1)/2⌉` cells
must move: **3 for the mod 5 problem and 4 for the mod 7 problem.** This holds for every `n`,
not just a finite range.

Computer experiments (see `research/RESEARCH.md`) find rank cycles in which every partition
moves at most 3 cells (mod 5) or 4 cells (mod 7), for every size tested. So this bound
appears to be sharp. That is evidence, not proof, that a natural rule using only a few
cells might exist.

The cell count itself is not defined in Lean here. The formal content is the bound on the
number of parts.
-/
import OPAC001.Rank

namespace OPAC001

/-- The all-ones partition `1ⁿ`. -/
def ones (n : ℕ) : Nat.Partition n where
  parts := Multiset.replicate n 1
  parts_pos := fun hi => by rw [Multiset.eq_of_mem_replicate hi]; exact Nat.one_pos
  parts_sum := by simp

theorem rank_ones {n : ℕ} (hn : 1 ≤ n) : rank (ones n) = 1 - n := by
  have hsup : (Multiset.replicate n 1).sup = 1 := by
    apply le_antisymm
    · exact Multiset.sup_le.2 fun b hb => (Multiset.eq_of_mem_replicate hb).le
    · exact Multiset.le_sup (Multiset.mem_replicate.2 ⟨by omega, rfl⟩)
  simp [rank, ones, hsup]

/-- The number of parts of a partition of `n` is at most `n`. -/
theorem card_parts_le {n : ℕ} (μ : Nat.Partition n) : Multiset.card μ.parts ≤ n := by
  have h := Multiset.card_nsmul_le_sum (s := μ.parts) (a := 1)
    (fun x hx => μ.parts_pos hx)
  simpa [μ.parts_sum] using h

/-- Every part is at most `1 + (n - ℓ(μ))`. -/
theorem le_of_mem_parts {n : ℕ} (μ : Nat.Partition n) {y : ℕ} (hy : y ∈ μ.parts) :
    y + Multiset.card μ.parts ≤ n + 1 := by
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hy
  have hsum : μ.parts.sum = n := μ.parts_sum
  rw [ht, Multiset.sum_cons] at hsum
  have hpos : ∀ x ∈ t, 1 ≤ x := fun x hx => μ.parts_pos (by rw [ht]; exact Multiset.mem_cons_of_mem hx)
  have h := Multiset.card_nsmul_le_sum (s := t) (a := 1) hpos
  rw [ht, Multiset.card_cons]
  simp only [smul_eq_mul, mul_one] at h
  omega

/-- If some cells were moved (fewer than `n` parts), then some part is at least `2`. -/
theorem exists_two_le {n : ℕ} (μ : Nat.Partition n) (h : Multiset.card μ.parts < n) :
    ∃ y ∈ μ.parts, 2 ≤ y := by
  by_contra hne
  push_neg at hne
  have hrep : μ.parts = Multiset.replicate (Multiset.card μ.parts) 1 :=
    Multiset.eq_replicate_card.2 fun y hy => le_antisymm (by have := hne y hy; omega) (μ.parts_pos hy)
  have hsum := μ.parts_sum
  rw [hrep] at hsum
  simp at hsum
  omega

/-- The rank of `μ` exceeds the rank of `1ⁿ` by `(μ₁ - 1) + (n - ℓ(μ))`, and when
`ℓ(μ) < n` this excess lies between `n - ℓ(μ) + 1` and `2 (n - ℓ(μ))`. -/
theorem rank_sub_rank_ones {n : ℕ} (hn : 1 ≤ n) (μ : Nat.Partition n) :
    rank μ - rank (ones n) = ((μ.parts.sup : ℕ) : ℤ) - 1 + (n - Multiset.card μ.parts) := by
  rw [rank_ones hn, rank]
  ring

/-- **Locality lower bound.** If a map `σ` on the partitions of `n` raises the rank of `1ⁿ`
by one modulo `m ≥ 2`, then `σ 1ⁿ` has at most `n - ⌈(m + 1)/2⌉` parts. Equivalently,
at least `⌈(m + 1)/2⌉` cells of `1ⁿ` must move. -/
theorem lower_bound_ones {m n : ℕ} (hm : 2 ≤ m) (σ : Nat.Partition n → Nat.Partition n)
    (hσ : ((rank (σ (ones n)) : ℤ) : ZMod m) = ((rank (ones n) : ℤ) : ZMod m) + 1) :
    m + 1 ≤ 2 * (n - Multiset.card (σ (ones n)).parts) := by
  set μ := σ (ones n)
  have hm' : ((1 : ℤ) : ZMod m) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have := Int.le_of_dvd one_pos h
    omega
  -- `n = 0`: everything is the empty partition and the hypothesis is false.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have h0 : μ = ones 0 := Subsingleton.elim _ _
    rw [h0] at hσ
    apply hm'
    have := congrArg (· - ((rank (ones 0) : ℤ) : ZMod m)) hσ
    simpa using this.symm
  have hcard := card_parts_le μ
  set e := n - Multiset.card μ.parts with he
  -- the excess `Δ = rank μ - rank 1ⁿ` is `1` modulo `m`
  have hΔ : (((rank μ - rank (ones n) : ℤ)) : ZMod m) = ((1 : ℤ) : ZMod m) := by
    push_cast
    rw [hσ]
    ring
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hΔ
  rw [rank_sub_rank_ones hn μ] at hΔ
  -- bounds on the largest part
  rcases Nat.eq_zero_or_pos e with he0 | hepos
  · -- no cells moved: `μ = 1ⁿ` in shape, excess `0`
    exfalso
    have hc : Multiset.card μ.parts = n := by omega
    have hsup : μ.parts.sup = 1 := by
      apply le_antisymm
      · exact Multiset.sup_le.2 fun y hy => by have := le_of_mem_parts μ hy; omega
      · obtain ⟨y, hy⟩ : ∃ y, y ∈ μ.parts := by
          apply Multiset.exists_mem_of_ne_zero
          intro h0; rw [h0] at hc; simp at hc; omega
        exact (μ.parts_pos hy).trans_le (Multiset.le_sup hy)
    rw [hsup, hc] at hΔ
    simp only [Nat.cast_one, sub_self, zero_add] at hΔ
    obtain ⟨c, hc'⟩ := hΔ
    have : (m : ℤ) * c = 1 := by linarith
    have h1 : (m : ℤ) ∣ 1 := ⟨c, this.symm⟩
    have := Int.le_of_dvd one_pos h1
    omega
  · obtain ⟨y, hy, hy2⟩ := exists_two_le μ (by omega)
    have hsup_lo : 2 ≤ μ.parts.sup := hy2.trans (Multiset.le_sup hy)
    have hsup_hi : μ.parts.sup ≤ 1 + e :=
      Multiset.sup_le.2 fun z hz => by have := le_of_mem_parts μ hz; omega
    -- `1 - Δ = m c` with `e + 1 ≤ Δ ≤ 2e`, so `Δ ≥ 2`, `c ≤ -1` and `m + 1 ≤ Δ ≤ 2e`.
    obtain ⟨c, hc⟩ := hΔ
    have hcast : ((n : ℤ) - (Multiset.card μ.parts : ℤ)) = (e : ℤ) := by
      rw [he]; push_cast [Nat.cast_sub hcard]; ring
    rw [hcast] at hc
    have hs1 : (2 : ℤ) ≤ (μ.parts.sup : ℤ) := by exact_mod_cast hsup_lo
    have hs2 : (μ.parts.sup : ℤ) ≤ 1 + e := by exact_mod_cast hsup_hi
    have hmpos : (0 : ℤ) < m := by exact_mod_cast (show 0 < m by omega)
    have hcneg : c ≤ -1 := by
      by_contra hc0
      push_neg at hc0
      have : 0 ≤ (m : ℤ) * c := mul_nonneg hmpos.le (by omega)
      have hepos' : (1 : ℤ) ≤ e := by exact_mod_cast hepos
      linarith
    have hmc : (m : ℤ) * c ≤ -(m : ℤ) := by nlinarith
    have : ((m : ℤ) + 1) ≤ 2 * e := by linarith
    exact_mod_cast this

/-- For the mod 5 problem: every rank 5-cycle moves `1ⁿ` by at least 3 cells. -/
theorem lower_bound_ones_five {n : ℕ} (c : RankCycle 5 n) :
    3 ≤ n - Multiset.card (c.σ (ones n)).parts := by
  have := lower_bound_ones (m := 5) (by norm_num) c.σ (c.rank_succ _)
  omega

/-- For the mod 7 problem: every rank 7-cycle moves `1ⁿ` by at least 4 cells. -/
theorem lower_bound_ones_seven {n : ℕ} (c : RankCycle 7 n) :
    4 ≤ n - Multiset.card (c.σ (ones n)).parts := by
  have := lower_bound_ones (m := 7) (by norm_num) c.σ (c.rank_succ _)
  omega

end OPAC001
