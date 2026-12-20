module

public import Opac005.Series

@[expose] public section

/-!
# Positive theta kernel

Coefficientwise facts about `D(q)^{-2}` (`D(q) = ∏_{d≥1}(1-q^{2d})`):
monotonicity and convexity in steps of two, and the paired theta
differences
`(Θ₊² - q^t u Θ₋²)/D²`, `(u Θ₋² - q^t Θ₊²)/D²` for odd `t > 0` and
`(1-q^t)Θ_σΘ_τ/D²` for even `t ≥ 0`, all coefficientwise nonnegative.
Here `Θ_σ(u,q) = ∑_a u^a q^{2a²-σa}`.
-/

namespace Opac005

open Classical

/-- Partition count extended by zero to negative arguments. -/
noncomputable def pext (a : ℤ) : ℤ :=
  if 0 ≤ a then partitionCount a.toNat else 0

theorem pext_nonneg (a : ℤ) : 0 ≤ pext a := by
  unfold pext
  split_ifs
  · exact partitionCount_nonneg _
  · exact le_rfl

theorem pext_ofNat (n : ℕ) : pext n = partitionCount n := by
  unfold pext
  rw [if_pos (by positivity : (0 : ℤ) ≤ n)]
  simp

theorem pext_eq_zero_of_neg {a : ℤ} (ha : a < 0) : pext a = 0 := by
  unfold pext
  rw [if_neg (by omega)]

/-- Add a cell at the end of the first row of a Young diagram. -/
def addFirstRowCell (μ : YoungDiagram) : YoungDiagram where
  cells := insert (0, μ.rowLen 0) μ.cells
  isLowerSet := by
    intro b a hab hb
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hb ⊢
    rcases hb with rfl | hb
    · by_cases ha : a = (0, μ.rowLen 0)
      · exact Or.inl ha
      · right
        have ha0 : a.1 = 0 := by
          have h1 := hab.1
          simp at h1
          omega
        have ha2 : a.2 < μ.rowLen 0 := by
          have hle : a.2 ≤ μ.rowLen 0 := hab.2
          rcases lt_or_eq_of_le hle with h | h
          · exact h
          · exfalso
            apply ha
            exact Prod.ext ha0 h
        have hmem : (a.1, a.2) ∈ μ := by
          rw [ha0]
          exact YoungDiagram.mem_iff_lt_rowLen.mpr ha2
        simpa using hmem
    · exact Or.inr (μ.isLowerSet hab hb)

theorem mem_addFirstRowCell {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ addFirstRowCell μ ↔ c = (0, μ.rowLen 0) ∨ c ∈ μ := by
  simp [addFirstRowCell]

theorem card_addFirstRowCell (μ : YoungDiagram) :
    (addFirstRowCell μ).card = μ.card + 1 := by
  have hnot : (0, μ.rowLen 0) ∉ μ.cells := by
    simp only [YoungDiagram.mem_cells]
    rw [YoungDiagram.mem_iff_lt_rowLen]
    exact lt_irrefl _
  show (insert (0, μ.rowLen 0) μ.cells).card = μ.card + 1
  rw [Finset.card_insert_of_notMem hnot]

theorem rowLen_addFirstRowCell (μ : YoungDiagram) :
    (addFirstRowCell μ).rowLen 0 = μ.rowLen 0 + 1 := by
  apply le_antisymm
  · by_contra h
    push Not at h
    have hmem : (0, μ.rowLen 0 + 1) ∈ addFirstRowCell μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr h
    rw [mem_addFirstRowCell] at hmem
    rcases hmem with h1 | h1
    · simp at h1
    · rw [YoungDiagram.mem_iff_lt_rowLen] at h1
      omega
  · have hmem : (0, μ.rowLen 0) ∈ addFirstRowCell μ :=
      mem_addFirstRowCell.mpr (Or.inl rfl)
    have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    omega

theorem addFirstRowCell_injective : Function.Injective addFirstRowCell := by
  intro μ ν h
  have hrow : μ.rowLen 0 = ν.rowLen 0 := by
    have := congrArg (fun δ : YoungDiagram ↦ δ.rowLen 0) h
    rw [rowLen_addFirstRowCell, rowLen_addFirstRowCell] at this
    omega
  apply YoungDiagram.ext
  ext c
  simp only [YoungDiagram.mem_cells]
  constructor
  · intro hc
    have hmem : c ∈ addFirstRowCell μ := mem_addFirstRowCell.mpr (Or.inr hc)
    rw [h, mem_addFirstRowCell] at hmem
    rcases hmem with rfl | hmem
    · rw [← hrow] at hc
      rw [YoungDiagram.mem_iff_lt_rowLen] at hc
      exact absurd hc (lt_irrefl _)
    · exact hmem
  · intro hc
    have hmem : c ∈ addFirstRowCell ν := mem_addFirstRowCell.mpr (Or.inr hc)
    rw [← h, mem_addFirstRowCell] at hmem
    rcases hmem with rfl | hmem
    · rw [hrow] at hc
      rw [YoungDiagram.mem_iff_lt_rowLen] at hc
      exact absurd hc (lt_irrefl _)
    · exact hmem

theorem partitionCount_succ_le (m : ℕ) :
    partitionCount m ≤ partitionCount (m + 1) := by
  unfold partitionCount
  apply Int.ofNat_le.mpr
  apply Fintype.card_le_of_injective
    (fun p : Nat.Partition m ↦
      YoungDiagram.equivPartition
        ⟨addFirstRowCell (YoungDiagram.ofPartition p), by
          rw [card_addFirstRowCell, YoungDiagram.card_ofPartition]⟩)
  intro p q h
  have h1 : addFirstRowCell (YoungDiagram.ofPartition p)
      = addFirstRowCell (YoungDiagram.ofPartition q) := by
    have h2 := YoungDiagram.equivPartition.injective h
    exact Subtype.mk.inj h2
  have h3 : YoungDiagram.ofPartition p = YoungDiagram.ofPartition q :=
    addFirstRowCell_injective h1
  apply YoungDiagram.equivPartition.symm.injective
  apply Subtype.ext
  exact h3

theorem partitionCount_mono {a b : ℕ} (h : a ≤ b) :
    partitionCount a ≤ partitionCount b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact le_trans ih (partitionCount_succ_le n)

theorem pext_mono {a b : ℤ} (h : a ≤ b) : pext a ≤ pext b := by
  by_cases hb : b < 0
  · rw [pext_eq_zero_of_neg hb, pext_eq_zero_of_neg (by omega)]
  · by_cases ha : a < 0
    · rw [pext_eq_zero_of_neg ha]
      exact pext_nonneg b
    · unfold pext
      rw [if_pos (by omega : (0 : ℤ) ≤ a), if_pos (by omega : (0 : ℤ) ≤ b)]
      apply partitionCount_mono
      exact Int.toNat_le_toNat h

theorem partCoeff_one (m : ℕ) : partCoeff 1 m = partitionCount m := by
  rw [partCoeff_succ]
  rw [Finset.sum_eq_single m]
  · simp [partCoeff_zero]
  · intro a ha_mem ha
    rw [Finset.mem_range] at ha_mem
    have : m - a ≠ 0 := by omega
    simp [partCoeff_zero, this]
  · intro h
    simp at h

/-- `partCoeff 2` extended by zero to negative arguments. -/
noncomputable def phiExt (N : ℤ) : ℤ :=
  if 0 ≤ N then partCoeff 2 N.toNat else 0

theorem phiExt_nonneg (N : ℤ) : 0 ≤ phiExt N := by
  unfold phiExt
  split_ifs
  · exact partCoeff_nonneg 2 _
  · exact le_rfl

theorem phiExt_eq_sum_range (N : ℤ) :
    phiExt N = ∑ a ∈ Finset.range (N.toNat + 1),
      pext a * pext (N - a) := by
  by_cases hN : N < 0
  · rw [show phiExt N = 0 from if_neg (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro a _
    rw [pext_eq_zero_of_neg (a := N - a) (by
      have : (0 : ℤ) ≤ a := by positivity
      omega), mul_zero]
  · have hN' : (0 : ℤ) ≤ N := by omega
    unfold phiExt
    rw [if_pos hN']
    have h := partCoeff_add 1 1 N.toNat
    rw [show (1 + 1 : ℕ) = 2 from rfl] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_range] at ha
    rw [partCoeff_one, partCoeff_one, ← pext_ofNat a,
      ← pext_ofNat (N.toNat - a)]
    congr 1
    congr 1
    omega

/-- First difference of `phiExt`. -/
theorem phiExt_sub (N : ℤ) (m : ℕ) :
    phiExt N - phiExt (N - m)
      = ∑ a ∈ Finset.range (N.toNat + 1),
          (pext a - pext (a - m)) * pext (N - a) := by
  rw [Finset.sum_congr rfl (g := fun a : ℕ ↦
    pext a * pext (N - a) - pext (a - m) * pext (N - a))
    (fun a _ ↦ by ring), Finset.sum_sub_distrib, ← phiExt_eq_sum_range]
  congr 1
  by_cases hN : N < 0
  · rw [show phiExt (N - m) = 0 from if_neg (by
      have : (0 : ℤ) ≤ m := by positivity
      omega)]
    symm
    apply Finset.sum_eq_zero
    intro a _
    rw [pext_eq_zero_of_neg (a := N - a) (by
      have h1 : (0 : ℤ) ≤ a := by positivity
      omega), mul_zero]
  · have hN' : (0 : ℤ) ≤ N := by omega
    by_cases hm : m ≤ N.toNat
    · -- reindex `a = b + m`
      have hsplit : N.toNat + 1 = m + (N.toNat - m + 1) := by omega
      conv_rhs => rw [hsplit, Finset.sum_range_add]
      have hfirst : ∑ a ∈ Finset.range m, pext (a - m) * pext (N - a) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        rw [Finset.mem_range] at ha
        rw [pext_eq_zero_of_neg (by
          have h1 : (a : ℤ) < m := by exact_mod_cast ha
          omega), zero_mul]
      rw [hfirst, zero_add]
      rw [phiExt_eq_sum_range]
      have htoNat : (N - m).toNat = N.toNat - m := by omega
      rw [htoNat]
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      · congr 1
        push_cast
        ring
      · congr 1
        push_cast
        ring
    · have hm' : N.toNat < m := by omega
      rw [show phiExt (N - m) = 0 from if_neg (by
        have h1 : (N : ℤ) < m := by
          have h2 : (N.toNat : ℤ) < m := by exact_mod_cast hm'
          rwa [Int.toNat_of_nonneg hN'] at h2
        omega)]
      symm
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finset.mem_range] at ha
      rw [pext_eq_zero_of_neg (a := (a : ℤ) - m) (by
        have h1 : (a : ℤ) < m := by
          have h2 : a < m := by omega
          exact_mod_cast h2
        omega), zero_mul]

theorem phiExt_sub_nonneg (N : ℤ) (m : ℕ) :
    0 ≤ phiExt N - phiExt (N - m) := by
  rw [phiExt_sub]
  apply Finset.sum_nonneg
  intro a _
  apply mul_nonneg _ (pext_nonneg _)
  have h := pext_mono (a := (a : ℤ) - m) (b := a) (by
    have : (0 : ℤ) ≤ m := by positivity
    omega)
  omega

/-- Extending the range in a first-difference sum by zero terms. -/
theorem sum_range_delta_extend (M : ℤ) (m : ℕ) {K : ℕ} (hK : M.toNat ≤ K) :
    ∑ a ∈ Finset.range (K + 1), (pext a - pext (a - m)) * pext (M - a)
      = ∑ a ∈ Finset.range (M.toNat + 1),
          (pext a - pext (a - m)) * pext (M - a) := by
  symm
  apply Finset.sum_subset
  · intro a ha
    rw [Finset.mem_range] at ha ⊢
    omega
  · intro a ha ha'
    rw [Finset.mem_range] at ha ha'
    have haM : M.toNat < a := by omega
    rw [pext_eq_zero_of_neg (a := M - a) (by
      by_cases hM : M < 0
      · have h1 : (0 : ℤ) ≤ a := by positivity
        omega
      · have h1 : (M.toNat : ℤ) < a := by exact_mod_cast haM
        rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ M)] at h1
        omega), mul_zero]

/-- Second difference (convexity) of `phiExt`. -/
theorem phiExt_convex (N : ℤ) (m : ℕ) :
    0 ≤ phiExt N - 2 * phiExt (N - m) + phiExt (N - 2 * m) := by
  have hId : phiExt N - 2 * phiExt (N - m) + phiExt (N - 2 * m)
      = ∑ a ∈ Finset.range (N.toNat + 1),
          (pext a - pext (a - m)) * (pext (N - a) - pext (N - m - a)) := by
    rw [Finset.sum_congr rfl (g := fun a : ℕ ↦
      (pext a - pext (a - m)) * pext (N - a)
        - (pext a - pext (a - m)) * pext (N - m - a))
      (fun a _ ↦ by ring), Finset.sum_sub_distrib, ← phiExt_sub]
    have hsecond : ∑ a ∈ Finset.range (N.toNat + 1),
          (pext a - pext (a - m)) * pext (N - m - a)
        = phiExt (N - m) - phiExt (N - m - m) := by
      rw [phiExt_sub (N - m) m]
      apply sum_range_delta_extend
      apply Int.toNat_le_toNat
      have : (0 : ℤ) ≤ m := by positivity
      omega
    rw [hsecond]
    have hcast : N - m - (m : ℤ) = N - 2 * m := by push_cast; ring
    rw [hcast]
    ring
  rw [hId]
  apply Finset.sum_nonneg
  intro a _
  apply mul_nonneg
  · have h := pext_mono (a := (a : ℤ) - m) (b := a) (by
      have : (0 : ℤ) ≤ m := by positivity
      omega)
    omega
  · have h := pext_mono (a := N - m - a) (b := N - a) (by
      have : (0 : ℤ) ≤ m := by positivity
      omega)
    omega

/-- Coefficients of `D(q)^{-r}` extended by zero to negative degrees. -/
noncomputable def fPow (r : ℕ) (e : ℤ) : ℤ :=
  if 0 ≤ e then dinvPow r e.toNat else 0

theorem fPow_nonneg (r : ℕ) (e : ℤ) : 0 ≤ fPow r e := by
  unfold fPow
  split_ifs
  · exact dinvPow_nonneg r _
  · exact le_rfl

theorem fPow_ofNat (r d : ℕ) : fPow r d = dinvPow r d := by
  unfold fPow
  rw [if_pos (by positivity : (0 : ℤ) ≤ d)]
  simp

theorem fPow_eq_zero_of_neg {r : ℕ} {e : ℤ} (he : e < 0) : fPow r e = 0 := by
  unfold fPow
  rw [if_neg (by omega)]

theorem fPow_eq_zero_of_odd {r : ℕ} {e : ℤ} (he : Odd e) : fPow r e = 0 := by
  by_cases hneg : e < 0
  · exact fPow_eq_zero_of_neg hneg
  · unfold fPow dinvPow
    rw [if_pos (by omega : (0 : ℤ) ≤ e), if_neg]
    intro hev
    obtain ⟨k, hk⟩ := he
    obtain ⟨l, hl⟩ := hev
    omega

theorem fPow_two_mul (N : ℤ) : fPow 2 (2 * N) = phiExt N := by
  by_cases hN : N < 0
  · rw [fPow_eq_zero_of_neg (by omega),
      show phiExt N = 0 from if_neg (by omega)]
  · unfold fPow phiExt dinvPow
    rw [if_pos (by omega : (0 : ℤ) ≤ 2 * N),
      if_pos (by omega : (0 : ℤ) ≤ N)]
    have hEven : Even (2 * N).toNat := by
      use N.toNat
      omega
    rw [if_pos hEven]
    congr 1
    omega

/-- Monotonicity of `D^{-2}` coefficients in steps of two. -/
theorem fPow_two_sub_nonneg (e : ℤ) (m : ℕ) :
    0 ≤ fPow 2 e - fPow 2 (e - 2 * m) := by
  rcases Int.even_or_odd e with he | he
  · obtain ⟨N, rfl⟩ := he
    have h1 : fPow 2 (N + N) = phiExt N := by
      have := fPow_two_mul N
      rwa [show (2 : ℤ) * N = N + N by ring] at this
    have h2 : fPow 2 (N + N - 2 * m) = phiExt (N - m) := by
      have := fPow_two_mul (N - m)
      convert this using 2
      push_cast
      ring
    rw [h1, h2]
    exact phiExt_sub_nonneg N m
  · have hodd : Odd (e - 2 * m) := by
      obtain ⟨k, hk⟩ := he
      exact ⟨k - m, by push_cast; omega⟩
    rw [fPow_eq_zero_of_odd he, fPow_eq_zero_of_odd hodd]
    norm_num

/-- Convexity of `D^{-2}` coefficients in steps of two. -/
theorem fPow_two_convex_nat (e : ℤ) (m : ℕ) :
    0 ≤ fPow 2 e - 2 * fPow 2 (e - 2 * m) + fPow 2 (e - 4 * m) := by
  rcases Int.even_or_odd e with he | he
  · obtain ⟨N, rfl⟩ := he
    have h1 : fPow 2 (N + N) = phiExt N := by
      have := fPow_two_mul N
      rwa [show (2 : ℤ) * N = N + N by ring] at this
    have h2 : fPow 2 (N + N - 2 * m) = phiExt (N - m) := by
      have := fPow_two_mul (N - m)
      convert this using 2
      push_cast
      ring
    have h3 : fPow 2 (N + N - 4 * m) = phiExt (N - 2 * m) := by
      have := fPow_two_mul (N - 2 * m)
      convert this using 2
      push_cast
      ring
    rw [h1, h2, h3]
    exact phiExt_convex N m
  · have hodd1 : Odd (e - 2 * m) := by
      obtain ⟨k, hk⟩ := he
      exact ⟨k - m, by push_cast; omega⟩
    have hodd2 : Odd (e - 4 * m) := by
      obtain ⟨k, hk⟩ := he
      exact ⟨k - 2 * m, by push_cast; omega⟩
    rw [fPow_eq_zero_of_odd he, fPow_eq_zero_of_odd hodd1,
      fPow_eq_zero_of_odd hodd2]
    norm_num

theorem fPow_two_convex (e m : ℤ) :
    0 ≤ fPow 2 e - 2 * fPow 2 (e - 2 * m) + fPow 2 (e - 4 * m) := by
  rcases le_total 0 m with hm | hm
  · have h := fPow_two_convex_nat e m.toNat
    rwa [Int.toNat_of_nonneg hm] at h
  · have h := fPow_two_convex_nat (e - 4 * m) (-m).toNat
    rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -m)] at h
    have e1 : e - 4 * m - 2 * (-m) = e - 2 * m := by ring
    have e2 : e - 4 * m - 4 * (-m) = e := by ring
    rw [e1, e2] at h
    linarith [h]

/-- Exponent in `Θ_σ(u,q) = ∑_a u^a q^{thetaExp σ a}`. -/
def thetaExp (σ a : ℤ) : ℤ := 2 * a ^ 2 - σ * a

theorem thetaExp_nonneg {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (a : ℤ) :
    0 ≤ thetaExp σ a := by
  unfold thetaExp
  rcases hσ with rfl | rfl <;> nlinarith [sq_nonneg (a - 1), sq_nonneg (a + 1),
    sq_nonneg a]

theorem abs_le_thetaExp {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (a : ℤ) :
    |a| ≤ thetaExp σ a := by
  unfold thetaExp
  rcases hσ with rfl | rfl <;>
    · rcases lt_or_ge a 0 with ha | ha
      · rw [abs_of_neg ha]
        nlinarith [sq_nonneg (a + 1)]
      · rw [abs_of_nonneg ha]
        nlinarith [sq_nonneg (a - 1)]

theorem thetaExp_add {σ : ℤ} (a J : ℤ) :
    thetaExp σ a + thetaExp σ (J - a)
      = (J ^ 2 - σ * J) + (2 * a - J) ^ 2 := by
  unfold thetaExp
  ring

/-- Coefficient of `u^J q^E` in `Θ_σ Θ_τ / D²`, summed over the first
theta index `a` in a box (the second index is then `J - a`).  Terms with
`|a|` larger than the degree vanish, so a large enough box gives the
true coefficient. -/
noncomputable def pairCoeff (σ τ : ℤ) (E J B : ℤ) : ℤ :=
  ∑ a ∈ Finset.Icc (-B) B,
    fPow 2 (E - thetaExp σ a - thetaExp τ (J - a))

theorem pairCoeff_term_eq_zero {σ τ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) {E J a : ℤ} (ha : E < |a|) :
    fPow 2 (E - thetaExp σ a - thetaExp τ (J - a)) = 0 := by
  apply fPow_eq_zero_of_neg
  have h1 := abs_le_thetaExp hσ a
  have h2 := thetaExp_nonneg hτ (J - a)
  omega

/-- Shifting a nonnegative sum over a symmetric box up by one does not
increase it, provided the new boundary term vanishes. -/
theorem sum_Icc_shift_one_le {u : ℤ → ℤ} (hu : ∀ a, 0 ≤ u a)
    {B : ℤ} (hB : 0 ≤ B) (hbd : u (B + 1) = 0) :
    ∑ a ∈ Finset.Icc (-B) B, u (a + 1)
      ≤ ∑ a ∈ Finset.Icc (-B) B, u a := by
  have hshift : ∑ a ∈ Finset.Icc (-B) B, u (a + 1)
      = ∑ a ∈ Finset.Icc (-B + 1) (B + 1), u a := by
    apply Finset.sum_bij (fun a _ ↦ a + 1)
    · intro a ha
      simp only [Finset.mem_Icc] at ha ⊢
      omega
    · intro a _ b _ h
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      exact ⟨b - 1, by simp only [Finset.mem_Icc]; omega, by ring⟩
    · intro a _
      rfl
  rw [hshift]
  have herase1 : ∑ a ∈ Finset.Icc (-B + 1) (B + 1), u a
      = ∑ a ∈ Finset.Icc (-B + 1) B, u a := by
    have hmem : B + 1 ∈ Finset.Icc (-B + 1) (B + 1) := by
      simp only [Finset.mem_Icc]
      omega
    have h := Finset.add_sum_erase (Finset.Icc (-B + 1) (B + 1)) u hmem
    rw [hbd, zero_add] at h
    rw [← h]
    congr 1
    ext a
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [herase1]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    simp only [Finset.mem_Icc] at ha ⊢
    omega
  · intro a _ _
    exact hu a

theorem sum_Icc_shift_neg_one_le {u : ℤ → ℤ} (hu : ∀ a, 0 ≤ u a)
    {B : ℤ} (hB : 0 ≤ B) (hbd : u (-B - 1) = 0) :
    ∑ a ∈ Finset.Icc (-B) B, u (a - 1)
      ≤ ∑ a ∈ Finset.Icc (-B) B, u a := by
  have hshift : ∑ a ∈ Finset.Icc (-B) B, u (a - 1)
      = ∑ a ∈ Finset.Icc (-B - 1) (B - 1), u a := by
    apply Finset.sum_bij (fun a _ ↦ a - 1)
    · intro a ha
      simp only [Finset.mem_Icc] at ha ⊢
      omega
    · intro a _ b _ h
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      exact ⟨b + 1, by simp only [Finset.mem_Icc]; omega, by ring⟩
    · intro a _
      rfl
  rw [hshift]
  have herase1 : ∑ a ∈ Finset.Icc (-B - 1) (B - 1), u a
      = ∑ a ∈ Finset.Icc (-B) (B - 1), u a := by
    have hmem : -B - 1 ∈ Finset.Icc (-B - 1) (B - 1) := by
      simp only [Finset.mem_Icc]
      omega
    have h := Finset.add_sum_erase (Finset.Icc (-B - 1) (B - 1)) u hmem
    rw [hbd, zero_add] at h
    rw [← h]
    congr 1
    ext a
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [herase1]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    simp only [Finset.mem_Icc] at ha ⊢
    omega
  · intro a _ _
    exact hu a

/-- Even-step kernel: `(1 - q^t) Θ_σ Θ_τ / D² ≥ 0` for even `t ≥ 0`. -/
theorem pairCoeff_sub_nonneg_even {σ τ : ℤ} {E J B t : ℤ}
    (ht : ∃ m : ℕ, t = 2 * m) :
    0 ≤ pairCoeff σ τ E J B - pairCoeff σ τ (E - t) J B := by
  obtain ⟨m, rfl⟩ := ht
  unfold pairCoeff
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro a _
  have h := fPow_two_sub_nonneg (E - thetaExp σ a - thetaExp τ (J - a)) m
  have e1 : E - 2 * (m : ℤ) - thetaExp σ a - thetaExp τ (J - a)
      = (E - thetaExp σ a - thetaExp τ (J - a)) - 2 * m := by ring
  rw [e1]
  exact h

/-- Odd kernel, first form: `(Θ₊² - q^t u Θ₋²)/D² ≥ 0` for odd `t > 0`,
coefficientwise.  The box bound `B ≥ E` ensures boundary terms vanish. -/
theorem pairCoeff_sub_nonneg_odd_pos {E J B t : ℤ}
    (hB : E ≤ B) (hB0 : 0 ≤ B) (ht : ∃ m : ℕ, t = 2 * m + 1) :
    0 ≤ pairCoeff 1 1 E J B - pairCoeff (-1) (-1) (E - t) (J - 1) B := by
  obtain ⟨m, rfl⟩ := ht
  -- Rewrite both sums in terms of `u a = fPow 2 (E' - (2a-J)^2)`.
  set E' := E - (J ^ 2 - J) with hE'
  have hfirst : pairCoeff 1 1 E J B
      = ∑ a ∈ Finset.Icc (-B) B, fPow 2 (E' - (2 * a - J) ^ 2) := by
    unfold pairCoeff
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    have h := thetaExp_add (σ := 1) a J
    omega
  have hsecond_le : pairCoeff (-1) (-1) (E - (2 * m + 1)) (J - 1) B
      ≤ ∑ a ∈ Finset.Icc (-B) B, fPow 2 (E' - 1 - (2 * a - J + 1) ^ 2) := by
    unfold pairCoeff
    apply Finset.sum_le_sum
    intro a _
    have hexp : thetaExp (-1) a + thetaExp (-1) (J - 1 - a)
        = (J ^ 2 - J) + (2 * a - J + 1) ^ 2 := by
      unfold thetaExp
      ring
    have h := fPow_two_sub_nonneg (E' - 1 - (2 * a - J + 1) ^ 2) m
    have e1 : E - (2 * (m : ℤ) + 1) - thetaExp (-1) a
          - thetaExp (-1) (J - 1 - a)
        = (E' - 1 - (2 * a - J + 1) ^ 2) - 2 * m := by
      rw [hE']
      linarith [hexp]
    rw [e1]
    omega
  rw [hfirst]
  have hconvex : ∀ a : ℤ,
      2 * fPow 2 (E' - 1 - (2 * a - J + 1) ^ 2)
        ≤ fPow 2 (E' - (2 * a - J) ^ 2)
          + fPow 2 (E' - (2 * (a + 1) - J) ^ 2) := by
    intro a
    have h := fPow_two_convex (E' - (2 * a - J) ^ 2) (2 * a - J + 1)
    have e1 : (E' - (2 * a - J) ^ 2) - 2 * (2 * a - J + 1)
        = E' - 1 - (2 * a - J + 1) ^ 2 := by ring
    have e2 : (E' - (2 * a - J) ^ 2) - 4 * (2 * a - J + 1)
        = E' - (2 * (a + 1) - J) ^ 2 := by ring
    rw [e1, e2] at h
    omega
  have hsum : 2 * ∑ a ∈ Finset.Icc (-B) B,
        fPow 2 (E' - 1 - (2 * a - J + 1) ^ 2)
      ≤ 2 * ∑ a ∈ Finset.Icc (-B) B, fPow 2 (E' - (2 * a - J) ^ 2) := by
    rw [Finset.mul_sum]
    calc ∑ a ∈ Finset.Icc (-B) B,
            2 * fPow 2 (E' - 1 - (2 * a - J + 1) ^ 2)
        ≤ ∑ a ∈ Finset.Icc (-B) B,
            (fPow 2 (E' - (2 * a - J) ^ 2)
              + fPow 2 (E' - (2 * (a + 1) - J) ^ 2)) :=
          Finset.sum_le_sum fun a _ ↦ hconvex a
      _ = (∑ a ∈ Finset.Icc (-B) B, fPow 2 (E' - (2 * a - J) ^ 2))
            + ∑ a ∈ Finset.Icc (-B) B,
                fPow 2 (E' - (2 * (a + 1) - J) ^ 2) :=
          Finset.sum_add_distrib
      _ ≤ 2 * ∑ a ∈ Finset.Icc (-B) B, fPow 2 (E' - (2 * a - J) ^ 2) := by
          have hshift := sum_Icc_shift_one_le
            (u := fun a ↦ fPow 2 (E' - (2 * a - J) ^ 2))
            (fun a ↦ fPow_nonneg 2 _) hB0 (by
              have hterm := pairCoeff_term_eq_zero (σ := 1) (τ := 1)
                (Or.inl rfl) (Or.inl rfl) (E := E) (J := J) (a := B + 1)
                (by rw [abs_of_pos (by omega : (0 : ℤ) < B + 1)]; omega)
              have hexp : thetaExp 1 (B + 1) + thetaExp 1 (J - (B + 1))
                  = (J ^ 2 - J) + (2 * (B + 1) - J) ^ 2 := by
                have h := thetaExp_add (σ := 1) (B + 1) J
                linarith [h]
              have e1 : E' - (2 * (B + 1) - J) ^ 2
                  = E - thetaExp 1 (B + 1) - thetaExp 1 (J - (B + 1)) := by
                rw [hE']
                linarith [hexp]
              rw [e1]
              exact hterm)
          have hshift' : ∑ a ∈ Finset.Icc (-B) B,
                fPow 2 (E' - (2 * (a + 1) - J) ^ 2)
              ≤ ∑ a ∈ Finset.Icc (-B) B, fPow 2 (E' - (2 * a - J) ^ 2) :=
            hshift
          omega
  omega

/-- Odd kernel, second form: `(u Θ₋² - q^t Θ₊²)/D² ≥ 0` for odd `t > 0`,
coefficientwise. -/
theorem pairCoeff_sub_nonneg_odd_neg {E J B t : ℤ}
    (hB : E ≤ B) (hB0 : 0 ≤ B) (ht : ∃ m : ℕ, t = 2 * m + 1) :
    0 ≤ pairCoeff (-1) (-1) E (J - 1) B - pairCoeff 1 1 (E - t) J B := by
  obtain ⟨m, rfl⟩ := ht
  set E' := E - (J ^ 2 - J) with hE'
  have hfirst : pairCoeff (-1) (-1) E (J - 1) B
      = ∑ a ∈ Finset.Icc (-B) B, fPow 2 (E' - (2 * a - J + 1) ^ 2) := by
    unfold pairCoeff
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    have hexp : thetaExp (-1) a + thetaExp (-1) (J - 1 - a)
        = (J ^ 2 - J) + (2 * a - J + 1) ^ 2 := by
      unfold thetaExp
      ring
    omega
  have hsecond_le : pairCoeff 1 1 (E - (2 * m + 1)) J B
      ≤ ∑ a ∈ Finset.Icc (-B) B, fPow 2 (E' - 1 - (2 * a - J) ^ 2) := by
    unfold pairCoeff
    apply Finset.sum_le_sum
    intro a _
    have hexp : thetaExp 1 a + thetaExp 1 (J - a)
        = (J ^ 2 - J) + (2 * a - J) ^ 2 := by
      have h := thetaExp_add (σ := 1) a J
      linarith [h]
    have h := fPow_two_sub_nonneg (E' - 1 - (2 * a - J) ^ 2) m
    have e1 : E - (2 * (m : ℤ) + 1) - thetaExp 1 a - thetaExp 1 (J - a)
        = (E' - 1 - (2 * a - J) ^ 2) - 2 * m := by
      rw [hE']
      linarith [hexp]
    rw [e1]
    omega
  rw [hfirst]
  have hconvex : ∀ a : ℤ,
      2 * fPow 2 (E' - 1 - (2 * a - J) ^ 2)
        ≤ fPow 2 (E' - (2 * a - J + 1) ^ 2)
          + fPow 2 (E' - (2 * (a - 1) - J + 1) ^ 2) := by
    intro a
    have h := fPow_two_convex (E' - (2 * a - J + 1) ^ 2) (-(2 * a - J))
    have e1 : (E' - (2 * a - J + 1) ^ 2) - 2 * (-(2 * a - J))
        = E' - 1 - (2 * a - J) ^ 2 := by ring
    have e2 : (E' - (2 * a - J + 1) ^ 2) - 4 * (-(2 * a - J))
        = E' - (2 * (a - 1) - J + 1) ^ 2 := by ring
    rw [e1, e2] at h
    omega
  have hsum : 2 * ∑ a ∈ Finset.Icc (-B) B,
        fPow 2 (E' - 1 - (2 * a - J) ^ 2)
      ≤ 2 * ∑ a ∈ Finset.Icc (-B) B, fPow 2 (E' - (2 * a - J + 1) ^ 2) := by
    rw [Finset.mul_sum]
    calc ∑ a ∈ Finset.Icc (-B) B,
            2 * fPow 2 (E' - 1 - (2 * a - J) ^ 2)
        ≤ ∑ a ∈ Finset.Icc (-B) B,
            (fPow 2 (E' - (2 * a - J + 1) ^ 2)
              + fPow 2 (E' - (2 * (a - 1) - J + 1) ^ 2)) :=
          Finset.sum_le_sum fun a _ ↦ hconvex a
      _ = (∑ a ∈ Finset.Icc (-B) B, fPow 2 (E' - (2 * a - J + 1) ^ 2))
            + ∑ a ∈ Finset.Icc (-B) B,
                fPow 2 (E' - (2 * (a - 1) - J + 1) ^ 2) :=
          Finset.sum_add_distrib
      _ ≤ 2 * ∑ a ∈ Finset.Icc (-B) B,
            fPow 2 (E' - (2 * a - J + 1) ^ 2) := by
          have hshift := sum_Icc_shift_neg_one_le
            (u := fun a ↦ fPow 2 (E' - (2 * a - J + 1) ^ 2))
            (fun a ↦ fPow_nonneg 2 _) hB0 (by
              have hterm := pairCoeff_term_eq_zero (σ := -1) (τ := -1)
                (Or.inr rfl) (Or.inr rfl) (E := E) (J := J - 1)
                (a := -B - 1)
                (by
                  rw [abs_of_neg (by omega : -B - 1 < 0)]
                  omega)
              have hexp : thetaExp (-1) (-B - 1)
                    + thetaExp (-1) (J - 1 - (-B - 1))
                  = (J ^ 2 - J) + (2 * (-B - 1) - J + 1) ^ 2 := by
                unfold thetaExp
                ring
              have e1 : E' - (2 * (-B - 1) - J + 1) ^ 2
                  = E - thetaExp (-1) (-B - 1)
                    - thetaExp (-1) (J - 1 - (-B - 1)) := by
                rw [hE']
                linarith [hexp]
              rw [e1]
              exact hterm)
          omega
  omega

end Opac005
