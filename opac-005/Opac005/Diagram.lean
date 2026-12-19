module

public import Opac005.Beta

@[expose] public section

/-!
# Partitions as beta sets

`betaOfDiagram μ = {rowLen i - i - 1 | i}` and its inverse for charge-zero
beta sets.  Size, BG-rank and crank are additive functionals of the beta set.
-/

namespace Opac005

open Classical

namespace YoungDiagram

theorem rowLen_eq_zero_of_colLen_le {μ : YoungDiagram} {i : ℕ}
    (h : μ.colLen 0 ≤ i) : μ.rowLen i = 0 := by
  by_contra hne
  have hpos : 0 < μ.rowLen i := Nat.pos_of_ne_zero hne
  have hmem : (i, 0) ∈ μ := _root_.YoungDiagram.mem_iff_lt_rowLen.mpr hpos
  have : i < μ.colLen 0 := _root_.YoungDiagram.mem_iff_lt_colLen.mp hmem
  omega

theorem colLen_le_of_rowLen_eq_zero {μ : YoungDiagram} {i : ℕ}
    (h : μ.rowLen i = 0) : μ.colLen 0 ≤ i := by
  by_contra hlt
  push_neg at hlt
  have hmem : (i, 0) ∈ μ := _root_.YoungDiagram.mem_iff_lt_colLen.mpr hlt
  have : 0 < μ.rowLen i := _root_.YoungDiagram.mem_iff_lt_rowLen.mp hmem
  omega

end YoungDiagram

/-- Beta set of a Young diagram. -/
def betaOfDiagram (μ : YoungDiagram) : Beta where
  carrier := {b | ∃ i : ℕ, b = (μ.rowLen i : ℤ) - i - 1}
  finite_symmDiff := by
    apply Set.Finite.subset (Finset.finite_toSet
      (Finset.Icc (-(μ.colLen 0 : ℤ) - 1) (μ.rowLen 0)))
    intro b hb
    simp only [Finset.coe_Icc, Set.mem_Icc]
    simp only [Set.mem_symmDiff, Set.mem_setOf_eq, B0] at hb
    rcases hb with ⟨⟨i, rfl⟩, hb0⟩ | ⟨hb0, hb⟩
    · constructor
      · have h1 : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i (Nat.zero_le i)
        omega
      · have h1 : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i (Nat.zero_le i)
        omega
    · constructor
      · by_contra h
        push_neg at h
        apply hb
        refine ⟨(-b - 1).toNat, ?_⟩
        have hi : μ.colLen 0 ≤ (-b - 1).toNat := by omega
        rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hi]
        simp
        omega
      · omega

@[simp]
theorem mem_betaOfDiagram {μ : YoungDiagram} {b : ℤ} :
    b ∈ betaOfDiagram μ ↔ ∃ i : ℕ, b = (μ.rowLen i : ℤ) - i - 1 := Iff.rfl

/-- Bead positions are strictly decreasing in the row index. -/
theorem bead_strictAnti (μ : YoungDiagram) :
    StrictAnti (fun i : ℕ ↦ (μ.rowLen i : ℤ) - i - 1) := by
  intro i j hij
  have h : μ.rowLen j ≤ μ.rowLen i := μ.rowLen_anti i j (le_of_lt hij)
  simp only []
  omega

theorem bead_injective (μ : YoungDiagram) :
    Function.Injective (fun i : ℕ ↦ (μ.rowLen i : ℤ) - i - 1) :=
  (bead_strictAnti μ).injective

/-- Row-sum formula for additive functionals of a diagram's beta set. -/
theorem F_betaOfDiagram (μ : YoungDiagram) (φ : ℤ → ℤ) :
    Beta.F φ (betaOfDiagram μ) =
      ∑ i ∈ Finset.range (μ.colLen 0 + μ.rowLen 0 + 1),
        (φ ((μ.rowLen i : ℤ) - i - 1) - φ (-(i : ℤ) - 1)) := by
  set N := μ.colLen 0 + μ.rowLen 0 + 1 with hNdef
  have hbound1 : ∀ z : ℤ, (N : ℤ) < z → z ∉ betaOfDiagram μ := by
    intro z hz h
    obtain ⟨i, rfl⟩ := h
    have h1 : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i (Nat.zero_le i)
    omega
  have hbound2 : ∀ z : ℤ, z < -(N : ℤ) → z ∈ betaOfDiagram μ := by
    intro z hz
    refine ⟨(-z - 1).toNat, ?_⟩
    have hi : μ.colLen 0 ≤ (-z - 1).toNat := by omega
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hi]
    simp
    omega
  have hsum1 : ∑ z ∈ Finset.Icc (-(N : ℤ)) N, φ z * Beta.ind (betaOfDiagram μ) z =
      ∑ i ∈ Finset.range N, φ ((μ.rowLen i : ℤ) - i - 1) := by
    have himage : (Finset.range N).image (fun i : ℕ ↦ (μ.rowLen i : ℤ) - i - 1) =
        (Finset.Icc (-(N : ℤ)) N).filter (fun z ↦ z ∈ betaOfDiagram μ) := by
      ext b
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc,
        mem_betaOfDiagram]
      constructor
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨?_, ?_⟩, i, rfl⟩
        · have h1 : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i (Nat.zero_le i)
          omega
        · have h1 : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i (Nat.zero_le i)
          omega
      · rintro ⟨⟨hb1, hb2⟩, i, rfl⟩
        refine ⟨i, ?_, rfl⟩
        by_contra hi
        push_neg at hi
        have hi2 : μ.colLen 0 ≤ i := by omega
        rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hi2] at hb1
        simp at hb1
        omega
    calc ∑ z ∈ Finset.Icc (-(N : ℤ)) N, φ z * Beta.ind (betaOfDiagram μ) z
        = ∑ z ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun z ↦ z ∈ betaOfDiagram μ), φ z := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro z _
          by_cases hz : z ∈ betaOfDiagram μ <;> simp [Beta.ind, hz]
      _ = ∑ z ∈ (Finset.range N).image (fun i : ℕ ↦ (μ.rowLen i : ℤ) - i - 1), φ z := by
          rw [himage]
      _ = ∑ i ∈ Finset.range N, φ ((μ.rowLen i : ℤ) - i - 1) := by
          rw [Finset.sum_image]
          intro a _ b _ h
          exact bead_injective μ h
  have hsum2 : ∑ z ∈ Finset.Icc (-(N : ℤ)) N, φ z * (if z < 0 then (1 : ℤ) else 0) =
      ∑ i ∈ Finset.range N, φ (-(i : ℤ) - 1) := by
    have himage : (Finset.range N).image (fun i : ℕ ↦ -(i : ℤ) - 1) =
        (Finset.Icc (-(N : ℤ)) N).filter (fun z ↦ z < 0) := by
      ext b
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨i, hi, rfl⟩
        constructor <;> omega
      · rintro ⟨⟨hb1, hb2⟩, hb0⟩
        refine ⟨(-b - 1).toNat, by omega, by omega⟩
    calc ∑ z ∈ Finset.Icc (-(N : ℤ)) N, φ z * (if z < 0 then (1 : ℤ) else 0)
        = ∑ z ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun z ↦ z < 0), φ z := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro z _
          by_cases hz : z < 0 <;> simp [hz]
      _ = ∑ z ∈ (Finset.range N).image (fun i : ℕ ↦ -(i : ℤ) - 1), φ z := by
          rw [himage]
      _ = ∑ i ∈ Finset.range N, φ (-(i : ℤ) - 1) := by
          rw [Finset.sum_image]
          intro a _ b _ h
          simp only [] at h
          omega
  rw [Beta.F_eq_sum_Icc hbound1 hbound2]
  have hsplit : (∑ z ∈ Finset.Icc (-(N : ℤ)) N,
        φ z * (Beta.ind (betaOfDiagram μ) z - (if z < 0 then (1 : ℤ) else 0))) =
      (∑ z ∈ Finset.Icc (-(N : ℤ)) N, φ z * Beta.ind (betaOfDiagram μ) z) -
        ∑ z ∈ Finset.Icc (-(N : ℤ)) N, φ z * (if z < 0 then (1 : ℤ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [hsplit, hsum1, hsum2, ← Finset.sum_sub_distrib]

/-- Additive functional for size. -/
def phiSize (b : ℤ) : ℤ := b + 1

/-- Additive functional for BG-rank. -/
def phiBg (b : ℤ) : ℤ := if Odd b then -1 else 0

/-- Cell weight for the crank, depending on content mod 5. -/
def crankWeight (c : ℤ) : ℤ :=
  if c % 5 = 0 then 2
  else if c % 5 = 1 then 1
  else if c % 5 = 3 then -1
  else if c % 5 = 4 then -2
  else 0

/-- Additive functional for the crank: `cc = 1 + F_phiCrank B`. -/
def phiCrank (b : ℤ) : ℤ :=
  if b % 5 = 0 then 0
  else if b % 5 = 1 then 1
  else if b % 5 = 2 then 1
  else if b % 5 = 3 then 0
  else -2

theorem phiCrank_sub_pred (b : ℤ) :
    phiCrank b - phiCrank (b - 1) = crankWeight b := by
  have h0 : 0 ≤ b % 5 := Int.emod_nonneg b (by norm_num)
  have h1 : b % 5 < 5 := Int.emod_lt_of_pos b (by norm_num)
  interval_cases h : b % 5 <;>
    simp [phiCrank, crankWeight, h, show (b - 1) % 5 = (b % 5 + 4) % 5 by omega]

theorem phiCrank_add_five (b : ℤ) : phiCrank (b + 5) = phiCrank b := by
  simp [phiCrank, Int.add_emod, show (5 : ℤ) % 5 = 0 by norm_num]

theorem phiBg_add_one (b : ℤ) : phiBg (b + 1) = -1 - phiBg b := by
  by_cases h : Odd b
  · have h' : ¬ Odd (b + 1) := by
      rintro ⟨k, hk⟩
      obtain ⟨l, hl⟩ := h
      omega
    simp [phiBg, h, h']
  · have h' : Odd (b + 1) := by
      have : Even b := Int.not_odd_iff_even.mp h
      obtain ⟨k, hk⟩ := this
      exact ⟨k, by omega⟩
    simp [phiBg, h, h']

theorem phiBg_add_two (b : ℤ) : phiBg (b + 2) = phiBg b := by
  have h := phiBg_add_one (b + 1)
  rw [show b + 2 = (b + 1) + 1 by ring, h, phiBg_add_one]
  ring

theorem crankWeight_eq_of_emod {c : ℤ} {r : ℕ} (hr : r < 5)
    (h : c % 5 = r) : crankWeight c = crankWeight r := by
  unfold crankWeight
  rw [h]
  interval_cases r <;> simp

/-- Extend a row sum vanishing beyond the last row. -/
theorem sum_range_eq_sum_range_colLen {μ : YoungDiagram} {g : ℕ → ℤ}
    (hg : ∀ i, μ.colLen 0 ≤ i → g i = 0) {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    ∑ i ∈ Finset.range N, g i = ∑ i ∈ Finset.range (μ.colLen 0), g i := by
  apply Eq.symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hN)
  intro i hi hi'
  simp only [Finset.mem_range] at hi hi'
  exact hg i (by omega)

theorem charge_betaOfDiagram (μ : YoungDiagram) :
    (betaOfDiagram μ).charge = 0 := by
  rw [← Beta.F_one, F_betaOfDiagram]
  simp

theorem sum_range_eq_list_map_sum (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append]
      simp [add_comm]

theorem sum_range_rowLen_cast (μ : YoungDiagram) :
    ∑ i ∈ Finset.range (μ.colLen 0), (μ.rowLen i : ℤ) = μ.card := by
  have h : ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i = μ.card := by
    rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens,
      sum_range_eq_list_map_sum]
  exact_mod_cast h

theorem F_phiSize_betaOfDiagram (μ : YoungDiagram) :
    Beta.F phiSize (betaOfDiagram μ) = μ.card := by
  rw [F_betaOfDiagram]
  have hterm : ∀ i : ℕ, phiSize ((μ.rowLen i : ℤ) - i - 1) - phiSize (-(i : ℤ) - 1)
      = (μ.rowLen i : ℤ) := by
    intro i
    simp [phiSize]
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i)]
  rw [sum_range_eq_sum_range_colLen (g := fun i ↦ (μ.rowLen i : ℤ))]
  · exact sum_range_rowLen_cast μ
  · intro i hi
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hi]
    simp
  · omega

/-- Sum over cells grouped by rows. -/
theorem sum_cells_eq_sum_rows (μ : YoungDiagram) (g : ℕ × ℕ → ℤ) :
    ∑ c ∈ μ.cells, g c =
      ∑ i ∈ Finset.range (μ.colLen 0), ∑ j ∈ Finset.range (μ.rowLen i), g (i, j) := by
  have hcells : μ.cells =
      (Finset.range (μ.colLen 0)).biUnion (fun i ↦ μ.row i) := by
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_range, YoungDiagram.mem_cells]
    constructor
    · intro hc
      refine ⟨c.1, ?_, ?_⟩
      · have hc' : (c.1, c.2) ∈ μ := by simpa using hc
        have hmem : (c.1, 0) ∈ μ :=
          μ.up_left_mem (le_refl c.1) (Nat.zero_le c.2) hc'
        exact _root_.YoungDiagram.mem_iff_lt_colLen.mp hmem
      · rw [YoungDiagram.row_eq_prod]
        exact Finset.mem_product.mpr
          ⟨Finset.mem_singleton_self c.1,
            Finset.mem_range.mpr (_root_.YoungDiagram.mem_iff_lt_rowLen.mp hc)⟩
    · rintro ⟨i, _, hc⟩
      rw [YoungDiagram.row_eq_prod] at hc
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at hc
      obtain ⟨rfl, hj⟩ := hc
      exact _root_.YoungDiagram.mem_iff_lt_rowLen.mpr hj
  rw [hcells, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [YoungDiagram.row_eq_prod, Finset.sum_product_right]
    simp
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc1 hc2
    rw [YoungDiagram.row_eq_prod] at hc1 hc2
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at hc1 hc2
    exact hij (hc1.1.symm.trans hc2.1)

theorem sum_range_neg_one_pow_add (i m : ℕ) :
    ∑ j ∈ Finset.range m, (-1 : ℤ) ^ (i + j) =
      if Odd m then (-1 : ℤ) ^ i else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hm : Odd m
      · have hm' : ¬ Odd (m + 1) := by
          rintro ⟨k, hk⟩
          obtain ⟨l, hl⟩ := hm
          omega
        simp [hm, hm', pow_add, hm.neg_one_pow]
      · have hmE : Even m := Nat.not_odd_iff_even.mp hm
        have hm' : Odd (m + 1) := by obtain ⟨k, hk⟩ := hmE; exact ⟨k, by omega⟩
        simp [hm, hm', pow_add, hmE.neg_one_pow]

theorem phiBg_row_term (μ : YoungDiagram) (i : ℕ) :
    phiBg ((μ.rowLen i : ℤ) - i - 1) - phiBg (-(i : ℤ) - 1) =
      ∑ j ∈ Finset.range (μ.rowLen i), (-1 : ℤ) ^ (i + j) := by
  rw [sum_range_neg_one_pow_add]
  have hbead : Odd ((μ.rowLen i : ℤ) - i - 1) ↔ ¬ Odd (μ.rowLen i + i) := by
    constructor
    · rintro ⟨k, hk⟩ ⟨l, hl⟩
      omega
    · intro h
      have : Even (μ.rowLen i + i) := Nat.not_odd_iff_even.mp h
      obtain ⟨k, hk⟩ := this
      refine ⟨(k : ℤ) - i - 1, by omega⟩
  have hneg : Odd (-(i : ℤ) - 1) ↔ Even i := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨(-k - 1).toNat, by omega⟩
    · rintro ⟨k, hk⟩
      refine ⟨-(k : ℤ) - 1, by omega⟩
  have hbead' : Odd ((μ.rowLen i : ℤ) - i - 1) ↔ (Odd (μ.rowLen i) ↔ Odd i) := by
    rw [hbead]
    constructor
    · intro h
      constructor <;> intro h' <;> by_contra h'' <;> apply h
      · obtain ⟨k, hk⟩ := h'
        have : Even i := Nat.not_odd_iff_even.mp h''
        obtain ⟨l, hl⟩ := this
        exact ⟨k + l, by omega⟩
      · obtain ⟨k, hk⟩ := h'
        have : Even (μ.rowLen i) := Nat.not_odd_iff_even.mp h''
        obtain ⟨l, hl⟩ := this
        exact ⟨l + k, by omega⟩
    · intro h hsum
      obtain ⟨k, hk⟩ := hsum
      rcases Nat.even_or_odd i with hi | hi
      · have : Odd (μ.rowLen i) := by
          obtain ⟨l, hl⟩ := hi
          exact ⟨k - l, by omega⟩
        exact Nat.not_odd_iff_even.mpr hi (h.mp this)
      · have : Even (μ.rowLen i) := by
          obtain ⟨l, hl⟩ := hi
          refine ⟨k - l, by omega⟩
        exact Nat.not_odd_iff_even.mpr this (h.mpr hi)
  rcases Nat.even_or_odd i with hi | hi <;>
    rcases Nat.even_or_odd (μ.rowLen i) with hm | hm
  · simp [phiBg, hbead', hneg, hi, hm, hi.neg_one_pow,
      Nat.not_odd_iff_even.mpr hi, Nat.not_odd_iff_even.mpr hm]
  · simp [phiBg, hbead', hneg, hi, hm, hi.neg_one_pow,
      Nat.not_odd_iff_even.mpr hi]
  · simp [phiBg, hbead', hneg, hi, hm, hi.neg_one_pow,
      Nat.not_odd_iff_even.mpr hm, Nat.not_even_iff_odd.mpr hi]
  · simp [phiBg, hbead', hneg, hi, hm, hi.neg_one_pow,
      Nat.not_even_iff_odd.mpr hi]

theorem F_phiBg_betaOfDiagram (μ : YoungDiagram) :
    Beta.F phiBg (betaOfDiagram μ) = bgRank μ := by
  rw [F_betaOfDiagram, bgRank, sum_cells_eq_sum_rows]
  rw [sum_range_eq_sum_range_colLen
    (g := fun i ↦ phiBg ((μ.rowLen i : ℤ) - i - 1) - phiBg (-(i : ℤ) - 1))]
  · apply Finset.sum_congr rfl
    intro i _
    rw [phiBg_row_term]
  · intro i hi
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hi]
    simp
  · omega

theorem phiCrank_row_term (μ : YoungDiagram) (i : ℕ) :
    phiCrank ((μ.rowLen i : ℤ) - i - 1) - phiCrank (-(i : ℤ) - 1) =
      ∑ j ∈ Finset.range (μ.rowLen i), crankWeight ((j : ℤ) - i) := by
  have key : ∀ m : ℕ, phiCrank ((m : ℤ) - i - 1) - phiCrank (-(i : ℤ) - 1) =
      ∑ j ∈ Finset.range m, crankWeight ((j : ℤ) - i) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        have h := phiCrank_sub_pred ((m : ℤ) - i)
        have heq : ((m + 1 : ℕ) : ℤ) - i - 1 = (m : ℤ) - i := by
          push_cast; ring
        rw [heq]
        linarith [h]
  exact key (μ.rowLen i)

theorem sum_cells_crankWeight (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, crankWeight ((c.2 : ℤ) - c.1) =
      2 * ((contentCount 0 μ : ℤ) - contentCount 4 μ)
        + contentCount 1 μ - contentCount 3 μ := by
  have hmaps : ∀ c ∈ μ.cells, ((c.2 : ℤ) - c.1) % 5 ∈
      (Finset.range 5).image (fun r : ℕ ↦ (r : ℤ)) := by
    intro c _
    simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨(((c.2 : ℤ) - c.1) % 5).toNat, ?_, ?_⟩
    · have h0 : 0 ≤ ((c.2 : ℤ) - c.1) % 5 := Int.emod_nonneg _ (by norm_num)
      have h1 : ((c.2 : ℤ) - c.1) % 5 < 5 := Int.emod_lt_of_pos _ (by norm_num)
      omega
    · exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  -- group by content residue, using natural residues via contentCount filters
  have hgroup : ∑ c ∈ μ.cells, crankWeight ((c.2 : ℤ) - c.1) =
      ∑ r ∈ Finset.range 5, (contentCount r μ : ℤ) * crankWeight r := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun c : ℕ × ℕ ↦ (((c.2 : ℤ) - c.1) % 5).toNat)
      (t := Finset.range 5)
      (f := fun c : ℕ × ℕ ↦ crankWeight ((c.2 : ℤ) - c.1))]
    · apply Finset.sum_congr rfl
      intro r hr
      simp only [Finset.mem_range] at hr
      have hfilter : μ.cells.filter
            (fun c ↦ (((c.2 : ℤ) - c.1) % 5).toNat = r) =
          μ.cells.filter (fun c ↦ ((c.2 : ℤ) - c.1) % 5 = (r : ℤ)) := by
        apply Finset.filter_congr
        intro c _
        constructor
        · intro h
          have h0 : 0 ≤ ((c.2 : ℤ) - c.1) % 5 := Int.emod_nonneg _ (by norm_num)
          omega
        · intro h
          omega
      rw [hfilter]
      rw [Finset.sum_eq_card_nsmul (b := crankWeight (r : ℤ))]
      · simp [contentCount, nsmul_eq_mul, mul_comm]
      · intro c hc
        simp only [Finset.mem_filter] at hc
        exact crankWeight_eq_of_emod hr hc.2
    · intro c _
      simp only [Finset.mem_range]
      have h0 : 0 ≤ ((c.2 : ℤ) - c.1) % 5 := Int.emod_nonneg _ (by norm_num)
      have h1 : ((c.2 : ℤ) - c.1) % 5 < 5 := Int.emod_lt_of_pos _ (by norm_num)
      omega
  rw [hgroup]
  simp [Finset.sum_range_succ, crankWeight]
  ring

theorem F_phiCrank_betaOfDiagram (μ : YoungDiagram) :
    Beta.F phiCrank (betaOfDiagram μ) = fiveCoreCrank μ - 1 := by
  rw [F_betaOfDiagram]
  rw [sum_range_eq_sum_range_colLen
    (g := fun i ↦ phiCrank ((μ.rowLen i : ℤ) - i - 1) - phiCrank (-(i : ℤ) - 1))]
  · rw [Finset.sum_congr rfl (fun i _ ↦ phiCrank_row_term μ i)]
    rw [← sum_cells_eq_sum_rows μ (fun c ↦ crankWeight ((c.2 : ℤ) - c.1))]
    rw [sum_cells_crankWeight]
    simp [fiveCoreCrank]
    ring
  · intro i hi
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hi]
    simp
  · omega


/-- Beads at levels `≥ t`, as a finset. -/
noncomputable def beadsAbove (B : Beta) (t : ℤ) : Finset ℤ :=
  (B.pos.filter (fun b ↦ t ≤ b)) ∪ ((Finset.Ico t 0).filter (fun b ↦ b ∈ B))

theorem mem_beadsAbove {B : Beta} {t b : ℤ} :
    b ∈ beadsAbove B t ↔ b ∈ B ∧ t ≤ b := by
  unfold beadsAbove
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Beta.mem_pos]
  constructor
  · rintro (⟨⟨hb, hb0⟩, ht⟩ | ⟨⟨ht, -⟩, hb⟩)
    · exact ⟨hb, ht⟩
    · exact ⟨hb, ht⟩
  · rintro ⟨hb, ht⟩
    by_cases hb0 : 0 ≤ b
    · exact Or.inl ⟨⟨hb, hb0⟩, ht⟩
    · exact Or.inr ⟨⟨ht, by omega⟩, hb⟩

/-- Number of beads at levels `≥ t`. -/
noncomputable def beadCount (B : Beta) (t : ℤ) : ℕ := (beadsAbove B t).card

theorem beadCount_succ (B : Beta) (t : ℤ) :
    beadCount B t = (if t ∈ B then 1 else 0) + beadCount B (t + 1) := by
  unfold beadCount
  by_cases ht : t ∈ B
  · have hset : beadsAbove B t = insert t (beadsAbove B (t + 1)) := by
      ext b
      simp only [mem_beadsAbove, Finset.mem_insert]
      constructor
      · rintro ⟨hb, htb⟩
        by_cases h : b = t
        · exact Or.inl h
        · exact Or.inr ⟨hb, by omega⟩
      · rintro (rfl | ⟨hb, htb⟩)
        · exact ⟨ht, le_refl _⟩
        · exact ⟨hb, by omega⟩
    rw [hset, Finset.card_insert_of_notMem]
    · simp [ht]
      omega
    · simp only [mem_beadsAbove]
      rintro ⟨-, h⟩
      omega
  · have hset : beadsAbove B t = beadsAbove B (t + 1) := by
      ext b
      simp only [mem_beadsAbove]
      constructor
      · rintro ⟨hb, htb⟩
        refine ⟨hb, ?_⟩
        rcases eq_or_lt_of_le htb with rfl | h
        · exact absurd hb ht
        · omega
      · rintro ⟨hb, htb⟩
        exact ⟨hb, by omega⟩
    rw [hset]
    simp [ht]

theorem beadCount_antitone {B : Beta} {s t : ℤ} (h : s ≤ t) :
    beadCount B t ≤ beadCount B s := by
  unfold beadCount
  apply Finset.card_le_card
  intro b hb
  rw [mem_beadsAbove] at hb ⊢
  exact ⟨hb.1, le_trans h hb.2⟩

theorem beadCount_le_add {B : Beta} {s t : ℤ} (h : s ≤ t) :
    beadCount B s ≤ (t - s).toNat + beadCount B t := by
  unfold beadCount
  have hsub : beadsAbove B s ⊆ Finset.Ico s t ∪ beadsAbove B t := by
    intro b hb
    rw [mem_beadsAbove] at hb
    by_cases hbt : t ≤ b
    · exact Finset.mem_union_right _ (mem_beadsAbove.mpr ⟨hb.1, hbt⟩)
    · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hb.2, by omega⟩)
  calc (beadsAbove B s).card
      ≤ (Finset.Ico s t ∪ beadsAbove B t).card := Finset.card_le_card hsub
    _ ≤ (Finset.Ico s t).card + (beadsAbove B t).card := Finset.card_union_le _ _
    _ = (t - s).toNat + (beadsAbove B t).card := by
        rw [Int.card_Ico]

theorem beadCount_pos_of_mem {B : Beta} {s b : ℤ} (hb : b ∈ B) (h : s ≤ b) :
    beadCount B (b + 1) + 1 ≤ beadCount B s := by
  unfold beadCount
  have hsub : insert b (beadsAbove B (b + 1)) ⊆ beadsAbove B s := by
    intro x hx
    simp only [Finset.mem_insert] at hx
    rw [mem_beadsAbove]
    rcases hx with rfl | hx
    · exact ⟨hb, h⟩
    · rw [mem_beadsAbove] at hx
      exact ⟨hx.1, by omega⟩
  calc (beadsAbove B (b + 1)).card + 1
      = (insert b (beadsAbove B (b + 1))).card := by
        rw [Finset.card_insert_of_notMem]
        simp only [mem_beadsAbove]
        rintro ⟨-, h⟩
        omega
    _ ≤ (beadsAbove B s).card := Finset.card_le_card hsub

/-- Exact bead count in terms of positive beads and gaps below `t`. -/
theorem beadCount_eq (B : Beta) (hcharge : B.charge = 0) (t : ℤ) :
    (beadCount B t : ℤ) = (-t).toNat
      + ((B.gap.filter (fun b ↦ b < t)).card : ℤ)
      - ((B.pos.filter (fun b ↦ b < t)).card : ℤ) := by
  have hpos : B.pos.card =
      (B.pos.filter (fun b ↦ b < t)).card + (B.pos.filter (fun b ↦ t ≤ b)).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := B.pos) (fun b ↦ b < t)]
    congr 1
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro b _
    simp [not_lt]
  have hgap : B.gap.card =
      (B.gap.filter (fun b ↦ b < t)).card + (B.gap.filter (fun b ↦ t ≤ b)).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := B.gap) (fun b ↦ b < t)]
    congr 1
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro b _
    simp [not_lt]
  have hcharge' : B.pos.card = B.gap.card := by
    unfold Beta.charge at hcharge
    omega
  by_cases ht : t < 0
  · -- negative beads above t plus gaps above t fill [t, 0)
    have hfill : ((Finset.Ico t 0).filter (fun b ↦ b ∈ B)).card
        + (B.gap.filter (fun b ↦ t ≤ b)).card = (-t).toNat := by
      have h1 : (Finset.Ico t 0).filter (fun b ↦ b ∈ B) ∪
            (B.gap.filter (fun b ↦ t ≤ b)) = Finset.Ico t 0 := by
        ext b
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Beta.mem_gap]
        constructor
        · rintro (⟨hb, -⟩ | ⟨⟨-, hb0⟩, ht'⟩)
          · exact hb
          · exact ⟨ht', hb0⟩
        · intro hb
          by_cases hbB : b ∈ B
          · exact Or.inl ⟨hb, hbB⟩
          · exact Or.inr ⟨⟨hbB, hb.2⟩, hb.1⟩
      have hdisj : Disjoint ((Finset.Ico t 0).filter (fun b ↦ b ∈ B))
          (B.gap.filter (fun b ↦ t ≤ b)) := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        simp only [Finset.mem_filter, Beta.mem_gap] at hb1 hb2
        exact hb2.1.1 hb1.2
      have hcard := congrArg Finset.card h1
      rw [Finset.card_union_of_disjoint hdisj, Int.card_Ico] at hcard
      have : (0 - t).toNat = (-t).toNat := by congr 1; ring
      omega
    have hcount : beadCount B t =
        (B.pos.filter (fun b ↦ t ≤ b)).card
          + ((Finset.Ico t 0).filter (fun b ↦ b ∈ B)).card := by
      unfold beadCount beadsAbove
      rw [Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      simp only [Finset.mem_filter, Finset.mem_Ico, Beta.mem_pos] at hb1 hb2
      omega
    omega
  · push_neg at ht
    have hgapbelow : (B.gap.filter (fun b ↦ b < t)).card = B.gap.card := by
      rw [Finset.filter_true_of_mem]
      intro b hb
      rw [Beta.mem_gap] at hb
      omega
    have hcount : beadCount B t = (B.pos.filter (fun b ↦ t ≤ b)).card := by
      unfold beadCount beadsAbove
      have hempty : (Finset.Ico t 0).filter (fun b ↦ b ∈ B) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_Ico] at hb
        omega
      rw [hempty, Finset.union_empty]
    have htoNat : (-t).toNat = 0 := by omega
    omega

/-- A crude bound for cells of the diagram of a charge-zero beta set. -/
noncomputable def betaBound (B : Beta) : ℕ :=
  B.pos.card + B.gap.card
    + (∑ b ∈ B.pos, b.toNat) + (∑ b ∈ B.gap, (-b).toNat) + 1

theorem lt_betaBound_of_lt_beadCount {B : Beta} (hcharge : B.charge = 0)
    {i j : ℕ} (h : i < beadCount B ((j : ℤ) - i)) :
    i < betaBound B ∧ j < betaBound B := by
  have hformula := beadCount_eq B hcharge ((j : ℤ) - i)
  have hgaple : (B.gap.filter (fun b ↦ b < (j : ℤ) - i)).card ≤ B.gap.card :=
    Finset.card_filter_le _ _
  have hposge : (0 : ℤ) ≤ ((B.pos.filter (fun b ↦ b < (j : ℤ) - i)).card : ℤ) := by
    positivity
  unfold betaBound
  by_cases hji : j < i
  · -- then there is a gap below j - i, bounding i
    have htoNat : ((-(j : ℤ) + i)).toNat = i - j := by omega
    have hgappos : 0 < (B.gap.filter (fun b ↦ b < (j : ℤ) - i)).card := by
      by_contra hc
      have hcard0 : (B.gap.filter (fun b ↦ b < (j : ℤ) - i)).card = 0 :=
        Nat.eq_zero_of_not_pos hc
      rw [hcard0] at hformula
      simp only [Nat.cast_zero, add_zero] at hformula
      have htoNat' : (-((j : ℤ) - i)).toNat = i - j := by omega
      omega
    obtain ⟨g, hg⟩ := Finset.card_pos.mp hgappos
    simp only [Finset.mem_filter, Beta.mem_gap] at hg
    have hg1 : (-g).toNat ≤ ∑ b ∈ B.gap, (-b).toNat := by
      apply Finset.single_le_sum (f := fun b : ℤ ↦ (-b).toNat) (fun b _ ↦ Nat.zero_le _)
      rw [Beta.mem_gap]
      exact hg.1
    constructor <;> omega
  · push_neg at hji
    have htoNat : (-((j : ℤ) - i)).toNat = 0 := by omega
    have hi : i < B.gap.card := by omega
    refine ⟨by omega, ?_⟩
    by_cases hjeq : j = i
    · omega
    · -- a bead above j - i > 0 bounds j
      have hposcount : 0 < beadCount B ((j : ℤ) - i) := by omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by
        unfold beadCount at hposcount
        exact hposcount)
      rw [mem_beadsAbove] at hb
      have hbpos : b ∈ B.pos := by
        rw [Beta.mem_pos]
        exact ⟨hb.1, by omega⟩
      have hb1 : b.toNat ≤ ∑ x ∈ B.pos, x.toNat :=
        Finset.single_le_sum (f := fun x : ℤ ↦ x.toNat) (fun x _ ↦ Nat.zero_le _) hbpos
      omega

/-- Diagram of a beta set (charge zero for the inverse correspondence). -/
noncomputable def diagramOfBeta (B : Beta) : YoungDiagram where
  cells := (Finset.range (betaBound B) ×ˢ Finset.range (betaBound B)).filter
    (fun c ↦ c.1 < beadCount B ((c.2 : ℤ) - c.1))
  isLowerSet := by
    intro c d hdc hc
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range,
      Set.mem_setOf_eq] at hc ⊢
    have hc1 : c.1 < betaBound B := hc.1.1
    have hc2 : c.2 < betaBound B := hc.1.2
    have hcount : c.1 < beadCount B ((c.2 : ℤ) - c.1) := hc.2
    have hd1 : d.1 ≤ c.1 := hdc.1
    have hd2 : d.2 ≤ c.2 := hdc.2
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_cases hthr : (c.2 : ℤ) - c.1 ≤ (d.2 : ℤ) - d.1
    · have hle := beadCount_le_add (B := B) hthr
      have htoNat : (((d.2 : ℤ) - d.1) - ((c.2 : ℤ) - c.1)).toNat ≤ c.1 - d.1 := by
        omega
      omega
    · push_neg at hthr
      have hle := beadCount_antitone (B := B) (le_of_lt hthr)
      omega

theorem mem_diagramOfBeta {B : Beta} (hcharge : B.charge = 0) {i j : ℕ} :
    (i, j) ∈ diagramOfBeta B ↔ i < beadCount B ((j : ℤ) - i) := by
  unfold diagramOfBeta
  simp only [_root_.YoungDiagram.mem_mk, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    obtain ⟨hi, hj⟩ := lt_betaBound_of_lt_beadCount hcharge h
    exact ⟨⟨hi, hj⟩, h⟩

theorem betaOfDiagram_diagramOfBeta {B : Beta} (hcharge : B.charge = 0) :
    betaOfDiagram (diagramOfBeta B) = B := by
  ext b
  simp only [mem_betaOfDiagram]
  constructor
  · rintro ⟨i, rfl⟩
    set m := (diagramOfBeta B).rowLen i with hm
    by_contra hb
    have hnoncell : ¬ (i, m) ∈ diagramOfBeta B := by
      rw [_root_.YoungDiagram.mem_iff_lt_rowLen]
      omega
    rw [mem_diagramOfBeta hcharge] at hnoncell
    push_neg at hnoncell
    have hsucc := beadCount_succ B ((m : ℤ) - i - 1)
    rw [if_neg hb] at hsucc
    have heq : (m : ℤ) - i - 1 + 1 = (m : ℤ) - i := by ring
    rw [heq] at hsucc
    by_cases hm0 : m = 0
    · -- b = -i-1 is a gap, so beadCount b ≥ i+1
      have hformula := beadCount_eq B hcharge ((m : ℤ) - i - 1)
      have hposbelow : (B.pos.filter (fun x ↦ x < (m : ℤ) - i - 1)).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        simp only [Finset.mem_filter, Beta.mem_pos] at hx
        omega
      have htoNat : (-((m : ℤ) - i - 1)).toNat = i + 1 := by omega
      omega
    · have hcell : (i, m - 1) ∈ diagramOfBeta B := by
        rw [_root_.YoungDiagram.mem_iff_lt_rowLen]
        omega
      rw [mem_diagramOfBeta hcharge] at hcell
      have heq2 : ((m - 1 : ℕ) : ℤ) - i = (m : ℤ) - i - 1 := by omega
      rw [heq2] at hcell
      omega
  · intro hb
    refine ⟨beadCount B (b + 1), ?_⟩
    -- rowLen at i = #{beads > b} equals b + i + 1
    have hrow : (diagramOfBeta B).rowLen (beadCount B (b + 1))
        = (b + beadCount B (b + 1) + 1).toNat := by
      apply le_antisymm
      · by_contra hlt
        push_neg at hlt
        have hcell : (beadCount B (b + 1),
            (b + beadCount B (b + 1) + 1).toNat) ∈ diagramOfBeta B := by
          rw [_root_.YoungDiagram.mem_iff_lt_rowLen]
          exact hlt
        rw [mem_diagramOfBeta hcharge] at hcell
        have hthr : (((b + beadCount B (b + 1) + 1).toNat : ℤ))
            - beadCount B (b + 1) ≥ b + 1 := by
          have hnonneg : 0 ≤ b + (beadCount B (b + 1) : ℤ) + 1 := by
            by_cases hb0 : 0 ≤ b
            · positivity
            · have hformula := beadCount_eq B hcharge (b + 1)
              have hposbelow : (B.pos.filter (fun x ↦ x < b + 1)).card = 0 := by
                apply Finset.card_eq_zero.mpr
                apply Finset.eq_empty_of_forall_notMem
                intro x hx
                simp only [Finset.mem_filter, Beta.mem_pos] at hx
                omega
              have htoNat : (-(b + 1)).toNat = (-b - 1).toNat := by
                congr 1; ring
              omega
          omega
        have hle := beadCount_antitone (B := B) hthr
        omega
      · by_cases hm0 : (b + beadCount B (b + 1) + 1).toNat = 0
        · omega
        · have hcell : (beadCount B (b + 1),
              (b + beadCount B (b + 1) + 1).toNat - 1) ∈ diagramOfBeta B := by
            rw [mem_diagramOfBeta hcharge]
            have hnonneg : 0 ≤ b + (beadCount B (b + 1) : ℤ) + 1 := by
              by_cases hb0 : 0 ≤ b
              · positivity
              · have hformula := beadCount_eq B hcharge (b + 1)
                have hposbelow : (B.pos.filter (fun x ↦ x < b + 1)).card = 0 := by
                  apply Finset.card_eq_zero.mpr
                  apply Finset.eq_empty_of_forall_notMem
                  intro x hx
                  simp only [Finset.mem_filter, Beta.mem_pos] at hx
                  omega
                omega
            have hthr : ((((b + beadCount B (b + 1) + 1).toNat - 1 : ℕ) : ℤ))
                - beadCount B (b + 1) ≤ b := by omega
            have hge := beadCount_pos_of_mem hb hthr
            omega
          rw [_root_.YoungDiagram.mem_iff_lt_rowLen] at hcell
          omega
    rw [hrow]
    have hnonneg : 0 ≤ b + (beadCount B (b + 1) : ℤ) + 1 := by
      by_cases hb0 : 0 ≤ b
      · positivity
      · have hformula := beadCount_eq B hcharge (b + 1)
        have hposbelow : (B.pos.filter (fun x ↦ x < b + 1)).card = 0 := by
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          simp only [Finset.mem_filter, Beta.mem_pos] at hx
          omega
        omega
    omega

theorem diagramOfBeta_betaOfDiagram (μ : YoungDiagram) :
    diagramOfBeta (betaOfDiagram μ) = μ := by
  ext ⟨i, j⟩
  rw [_root_.YoungDiagram.mem_cells, _root_.YoungDiagram.mem_cells,
    mem_diagramOfBeta (charge_betaOfDiagram μ),
    _root_.YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · intro h
    by_contra hj
    push_neg at hj
    -- beads above j-i come only from rows < i
    have hsub : beadsAbove (betaOfDiagram μ) ((j : ℤ) - i) ⊆
        (Finset.range i).image (fun k : ℕ ↦ (μ.rowLen k : ℤ) - k - 1) := by
      intro b hb
      rw [mem_beadsAbove] at hb
      obtain ⟨k, rfl⟩ := hb.1
      simp only [Finset.mem_image, Finset.mem_range]
      refine ⟨k, ?_, rfl⟩
      by_contra hk
      push_neg at hk
      have hanti : μ.rowLen k ≤ μ.rowLen i := μ.rowLen_anti i k hk
      omega
    have hcard : beadCount (betaOfDiagram μ) ((j : ℤ) - i) ≤ i := by
      unfold beadCount
      calc (beadsAbove (betaOfDiagram μ) ((j : ℤ) - i)).card
          ≤ ((Finset.range i).image
              (fun k : ℕ ↦ (μ.rowLen k : ℤ) - k - 1)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.range i).card := Finset.card_image_le
        _ = i := Finset.card_range i
    omega
  · intro hj
    -- beads from rows 0..i are all above j-i
    have hsub : (Finset.range (i + 1)).image
          (fun k : ℕ ↦ (μ.rowLen k : ℤ) - k - 1)
        ⊆ beadsAbove (betaOfDiagram μ) ((j : ℤ) - i) := by
      intro b hb
      simp only [Finset.mem_image, Finset.mem_range] at hb
      obtain ⟨k, hk, rfl⟩ := hb
      rw [mem_beadsAbove]
      refine ⟨⟨k, rfl⟩, ?_⟩
      have hanti : μ.rowLen i ≤ μ.rowLen k := μ.rowLen_anti k i (by omega)
      omega
    have hcard : i + 1 ≤ beadCount (betaOfDiagram μ) ((j : ℤ) - i) := by
      unfold beadCount
      calc i + 1 = ((Finset.range (i + 1)).image
              (fun k : ℕ ↦ (μ.rowLen k : ℤ) - k - 1)).card := by
            rw [Finset.card_image_of_injective _ (bead_injective μ),
              Finset.card_range]
        _ ≤ (beadsAbove (betaOfDiagram μ) ((j : ℤ) - i)).card :=
            Finset.card_le_card hsub
    omega

/-- Partitions are charge-zero beta sets. -/
noncomputable def diagramEquivBeta : YoungDiagram ≃ {B : Beta // B.charge = 0} where
  toFun μ := ⟨betaOfDiagram μ, charge_betaOfDiagram μ⟩
  invFun B := diagramOfBeta B.1
  left_inv μ := diagramOfBeta_betaOfDiagram μ
  right_inv B := Subtype.ext (betaOfDiagram_diagramOfBeta B.2)

theorem F_phiSize_eq_card {B : Beta} (hcharge : B.charge = 0) :
    Beta.F phiSize B = (diagramOfBeta B).card := by
  conv_lhs => rw [← betaOfDiagram_diagramOfBeta hcharge]
  exact F_phiSize_betaOfDiagram _

theorem F_phiBg_eq_bgRank {B : Beta} (hcharge : B.charge = 0) :
    Beta.F phiBg B = bgRank (diagramOfBeta B) := by
  conv_lhs => rw [← betaOfDiagram_diagramOfBeta hcharge]
  exact F_phiBg_betaOfDiagram _

theorem F_phiCrank_eq {B : Beta} (hcharge : B.charge = 0) :
    Beta.F phiCrank B = fiveCoreCrank (diagramOfBeta B) - 1 := by
  conv_lhs => rw [← betaOfDiagram_diagramOfBeta hcharge]
  exact F_phiCrank_betaOfDiagram _


end Opac005
