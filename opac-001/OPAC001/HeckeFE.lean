/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Garvan's identities (2.18) and (2.20) from a functional equation: the lattice part

`research/RESEARCH.md` §35 proves Garvan's Hecke–Rogers identities

* (2.18) `F₁ := (zq)∞ (z⁻¹q)∞ (q)∞ R(z; q) = H₁₈`,
* (2.20) `F₂ := (1 + z)(z²q)∞ (z⁻²q)∞ (q)∞ R(z; q) = H₂₀`

from the functional equations (z ↦ zq) that `F₁`, `F₂` satisfy (a consequence of the Lambert form
of `R` and the triple product, not formalised here):

* (FE₁) `F₁(zq) = q z² F₁(z) − z⁻¹ (1 − q z²) j(z; q)`,
* (FE₂) `F₂(zq) = −z⁻¹ F₂(z) + z⁻⁴ q⁻¹ (1 − q z²) j(z²; q)`,

with `j(x; q) = Σ_m (−1)^m x^m q^{m(m−1)/2}`. A family `F i e` (coefficient of `z^i q^e`) satisfies
(FE₁) iff `F i (E − i) = F (i − 2) (E − 1) − inh1 i E` for all `i, E`, and (FE₂) iff
`F i (E − i) = −F (i + 1) E + inh2 i E`.

This file proves, for Garvan's double sums written exactly as in his paper:

* `fe1_K`: the coefficients `K` of `2H₁₈` satisfy (FE₁) (doubled);
* `fe2_L`: the coefficients `L` of `H₂₀` satisfy (FE₂), and `alt_L`: `H₂₀(−1) = 0`;
* `eq_H18_of_fe1`: any family of power series in `q` satisfying (FE₁) is `H₁₈` (uniqueness);
* `eq_H20_of_fe2`: any family of power series satisfying (FE₂), with bounded `z`-degree in each
  `q`-degree and vanishing at `z = −1`, is `H₂₀`.

So (2.18) and (2.20) reduce to (FE₁), (FE₂) and `F₂(−1) = 0` (clear from the factor `1 + z`).
The proofs are lattice translations `(n, j) ↦ (n ± 1, j ± 1)` (resp. `(n ± 1, j)`) and explicit
boundary points.
-/
import Mathlib

namespace OPAC001.HeckeFE

open Finset

/-! ### Signs, regions -/

/-- `(−1)^k`. -/
def sgn (k : ℤ) : ℤ := if k % 2 = 0 then 1 else -1

theorem sgn_eq {a b : ℤ} (h : (a - b) % 2 = 0) : sgn a = sgn b := by
  unfold sgn; split_ifs <;> omega

theorem sgn_eq_neg {a b : ℤ} (h : (a - b) % 2 = 1) : sgn a = -sgn b := by
  unfold sgn; split_ifs <;> omega

/-- `2 E_A`. -/
def eA (n j : ℤ) : ℤ := n ^ 2 - 3 * j ^ 2 + n - j

/-- `2 E_B`. -/
def eB (n j : ℤ) : ℤ := n ^ 2 - 3 * j ^ 2 + n + j

/-- A box containing all relevant lattice points of exponent `e`. -/
def box (e : ℤ) : Finset (ℤ × ℤ) :=
  Icc (-(8 * |e| + 8)) (8 * |e| + 8) ×ˢ Icc (-(8 * |e| + 8)) (8 * |e| + 8)

/-- `0 ≤ j ≤ n/2`, `E_A = e`. -/
def regA (e : ℤ) : Finset (ℤ × ℤ) :=
  (box e).filter fun p => 0 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ eA p.1 p.2 = 2 * e

/-- `1 ≤ j ≤ n/2`, `E_B = e`. -/
def regB (e : ℤ) : Finset (ℤ × ℤ) :=
  (box e).filter fun p => 1 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ eB p.1 p.2 = 2 * e

/-- `|j| ≤ n/2`, `E_A = e` (the range of `H₂₀`). -/
def reg20 (e : ℤ) : Finset (ℤ × ℤ) :=
  (box e).filter fun p => 2 * p.2 ≤ p.1 ∧ -(2 * p.2) ≤ p.1 ∧ eA p.1 p.2 = 2 * e

theorem bound20 {n j e : ℤ} (h1 : 2 * |j| ≤ n) (he : eA n j = 2 * e) :
    0 ≤ e ∧ n ≤ 8 * e + 8 := by
  simp only [eA] at he
  have hj := abs_le.1 (show |j| ≤ |j| from le_rfl)
  have h0 : 0 ≤ |j| := abs_nonneg j
  have hsq : j ^ 2 = |j| ^ 2 := (sq_abs j).symm
  have h4 : 4 * j ^ 2 ≤ n ^ 2 := by rw [hsq]; nlinarith
  have hjn : -j ≤ |j| := neg_le_abs j
  constructor <;> nlinarith

theorem mem_reg20 {e : ℤ} {p : ℤ × ℤ} :
    p ∈ reg20 e ↔ 2 * p.2 ≤ p.1 ∧ -(2 * p.2) ≤ p.1 ∧ eA p.1 p.2 = 2 * e := by
  constructor
  · intro h; exact (mem_filter.1 h).2
  · intro h
    have h1 : 2 * |p.2| ≤ p.1 := by
      rcases abs_cases p.2 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> omega
    obtain ⟨he, hn⟩ := bound20 h1 h.2.2
    refine mem_filter.2 ⟨?_, h⟩
    simp only [box, mem_product, mem_Icc, abs_of_nonneg he]
    omega

theorem mem_regA {e : ℤ} {p : ℤ × ℤ} :
    p ∈ regA e ↔ 0 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ eA p.1 p.2 = 2 * e := by
  constructor
  · intro h; exact (mem_filter.1 h).2
  · intro h
    have h1 : 2 * |p.2| ≤ p.1 := by rw [abs_of_nonneg h.1]; exact h.2.1
    obtain ⟨he, hn⟩ := bound20 h1 h.2.2
    refine mem_filter.2 ⟨?_, h⟩
    simp only [box, mem_product, mem_Icc, abs_of_nonneg he]
    omega

theorem mem_regB {e : ℤ} {p : ℤ × ℤ} :
    p ∈ regB e ↔ 1 ≤ p.2 ∧ 2 * p.2 ≤ p.1 ∧ eB p.1 p.2 = 2 * e := by
  constructor
  · intro h; exact (mem_filter.1 h).2
  · intro h
    have hB : eA p.1 (-p.2) = 2 * e := by simp only [eA, eB] at h ⊢; linarith [h.2.2]
    have h1 : 2 * |(-p.2)| ≤ p.1 := by rw [abs_neg, abs_of_nonneg (by omega)]; exact h.2.1
    obtain ⟨he, hn⟩ := bound20 h1 hB
    refine mem_filter.2 ⟨?_, h⟩
    simp only [box, mem_product, mem_Icc, abs_of_nonneg he]
    omega

/-- A sum over a set with at most one element. -/
theorem sum_of_forall_eq {S : Finset (ℤ × ℤ)} {x0 : ℤ × ℤ} (h : ∀ x ∈ S, x = x0)
    (f : ℤ × ℤ → ℤ) : ∑ x ∈ S, f x = if x0 ∈ S then f x0 else 0 := by
  by_cases hx : x0 ∈ S
  · rw [if_pos hx]
    exact sum_eq_single_of_mem x0 hx fun b hb hne => absurd (h b hb) hne
  · rw [if_neg hx]
    exact sum_eq_zero fun x hxS => absurd (h x hxS ▸ hxS) hx

/-! ### The coefficients of `2H₁₈` -/

/-- Monomials `z^{n−3j} q^{E_A}` at A-points. -/
def sA1 (i e : ℤ) : ℤ := ∑ p ∈ (regA e).filter (fun p => p.1 - 3 * p.2 = i), sgn (p.1 + p.2)
/-- Monomials `z^{3j−n} q^{E_A}` at A-points. -/
def sA2 (i e : ℤ) : ℤ := ∑ p ∈ (regA e).filter (fun p => 3 * p.2 - p.1 = i), sgn (p.1 + p.2)
/-- Monomials `z^{n−3j+1} q^{E_B}` at B-points. -/
def sB1 (i e : ℤ) : ℤ := ∑ p ∈ (regB e).filter (fun p => p.1 - 3 * p.2 + 1 = i), sgn (p.1 + p.2)
/-- Monomials `z^{3j−n−1} q^{E_B}` at B-points. -/
def sB2 (i e : ℤ) : ℤ := ∑ p ∈ (regB e).filter (fun p => 3 * p.2 - p.1 - 1 = i), sgn (p.1 + p.2)

/-- `[z^i q^e] 2H₁₈`. -/
def K (i e : ℤ) : ℤ := sA1 i e + sA2 i e + sB1 i e + sB2 i e

/-- Boundary terms. -/
def tA (i E : ℤ) : ℤ := if i ≤ 0 ∧ 2 * E = i ^ 2 + i then sgn i else 0
def bA (i E : ℤ) : ℤ := if 2 ≤ i ∧ 2 * E = i ^ 2 - 3 * i + 4 then sgn i else 0
def tB (i E : ℤ) : ℤ := if i ≤ 0 ∧ 2 * E = i ^ 2 - 3 * i + 4 then -sgn i else 0
def bB (i E : ℤ) : ℤ := if 2 ≤ i ∧ 2 * E = i ^ 2 + i then -sgn i else 0

theorem fe_A1 (i E : ℤ) : sA1 i (E - i) + bA i E = sA1 (i - 2) (E - 1) + tA i E := by
  unfold sA1
  rw [← sum_filter_add_sum_filter_not ((regA (E - i)).filter _) (fun p => 2 * p.2 < p.1),
    ← sum_filter_add_sum_filter_not ((regA (E - 1)).filter _) (fun p => 1 ≤ p.2)]
  have hint : ∑ p ∈ ((regA (E - i)).filter (fun p => p.1 - 3 * p.2 = i)).filter
      (fun p => 2 * p.2 < p.1), sgn (p.1 + p.2) =
      ∑ p ∈ ((regA (E - 1)).filter (fun p => p.1 - 3 * p.2 = i - 2)).filter
      (fun p => 1 ≤ p.2), sgn (p.1 + p.2) := by
    refine sum_nbij' (fun p => (p.1 + 1, p.2 + 1)) (fun p => (p.1 - 1, p.2 - 1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_regA] at hp ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := hp
      refine ⟨⟨⟨by omega, by omega, ?_⟩, by omega⟩, by omega⟩
      simp only [eA] at h3 ⊢; linear_combination h3 + 2 * h4
    · intro p hp
      simp only [mem_filter, mem_regA] at hp ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := hp
      refine ⟨⟨⟨by omega, by omega, ?_⟩, by omega⟩, by omega⟩
      simp only [eA] at h3 ⊢; linear_combination h3 - 2 * h4
    · intro p _; simp
    · intro p _; simp
    · intro p _; dsimp only; exact sgn_eq (by omega)
  have htop : ∑ p ∈ ((regA (E - i)).filter (fun p => p.1 - 3 * p.2 = i)).filter
      (fun p => ¬ 2 * p.2 < p.1), sgn (p.1 + p.2) = tA i E := by
    rw [sum_of_forall_eq (x0 := (-2 * i, -i))]
    · unfold tA
      simp only [mem_filter, mem_regA, eA]
      congr 1
      · apply propext; constructor
        · rintro ⟨⟨⟨h1, _, h3⟩, _⟩, _⟩; exact ⟨by omega, by linear_combination -h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨⟨by omega, by omega, by linear_combination -h2⟩, by ring⟩, by omega⟩
      · exact sgn_eq (by omega)
    · intro p hp
      simp only [mem_filter, mem_regA] at hp
      obtain ⟨⟨⟨_, h2, _⟩, h4⟩, h5⟩ := hp
      ext <;> simp <;> omega
  have hbot : ∑ p ∈ ((regA (E - 1)).filter (fun p => p.1 - 3 * p.2 = i - 2)).filter
      (fun p => ¬ 1 ≤ p.2), sgn (p.1 + p.2) = bA i E := by
    rw [sum_of_forall_eq (x0 := (i - 2, 0))]
    · unfold bA
      simp only [mem_filter, mem_regA, eA]
      congr 1
      · apply propext; constructor
        · rintro ⟨⟨⟨_, h2, h3⟩, _⟩, _⟩; exact ⟨by omega, by linear_combination -h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨⟨le_rfl, by omega, by linear_combination -h2⟩, by ring⟩, by omega⟩
      · exact sgn_eq (by omega)
    · intro p hp
      simp only [mem_filter, mem_regA] at hp
      obtain ⟨⟨⟨h1, _, _⟩, h4⟩, h5⟩ := hp
      ext <;> simp <;> omega
  rw [hint, htop, hbot]; ring

theorem fe_A2 (i E : ℤ) : sA2 i (E - i) + bA i E = sA2 (i - 2) (E - 1) + tA i E := by
  unfold sA2
  rw [← sum_filter_add_sum_filter_not ((regA (E - i)).filter _) (fun p => 1 ≤ p.2),
    ← sum_filter_add_sum_filter_not ((regA (E - 1)).filter _) (fun p => 2 * p.2 < p.1)]
  have hint : ∑ p ∈ ((regA (E - i)).filter (fun p => 3 * p.2 - p.1 = i)).filter
      (fun p => 1 ≤ p.2), sgn (p.1 + p.2) =
      ∑ p ∈ ((regA (E - 1)).filter (fun p => 3 * p.2 - p.1 = i - 2)).filter
      (fun p => 2 * p.2 < p.1), sgn (p.1 + p.2) := by
    refine sum_nbij' (fun p => (p.1 - 1, p.2 - 1)) (fun p => (p.1 + 1, p.2 + 1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_regA] at hp ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := hp
      refine ⟨⟨⟨by omega, by omega, ?_⟩, by omega⟩, by omega⟩
      simp only [eA] at h3 ⊢; linear_combination h3 + 2 * h4
    · intro p hp
      simp only [mem_filter, mem_regA] at hp ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := hp
      refine ⟨⟨⟨by omega, by omega, ?_⟩, by omega⟩, by omega⟩
      simp only [eA] at h3 ⊢; linear_combination h3 - 2 * h4
    · intro p _; simp
    · intro p _; simp
    · intro p _; dsimp only; exact sgn_eq (by omega)
  have htop : ∑ p ∈ ((regA (E - i)).filter (fun p => 3 * p.2 - p.1 = i)).filter
      (fun p => ¬ 1 ≤ p.2), sgn (p.1 + p.2) = tA i E := by
    rw [sum_of_forall_eq (x0 := (-i, 0))]
    · unfold tA
      simp only [mem_filter, mem_regA, eA]
      congr 1
      · apply propext; constructor
        · rintro ⟨⟨⟨_, h2, h3⟩, _⟩, _⟩; exact ⟨by omega, by linear_combination -h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨⟨le_rfl, by omega, by linear_combination -h2⟩, by ring⟩, by omega⟩
      · exact sgn_eq (by omega)
    · intro p hp
      simp only [mem_filter, mem_regA] at hp
      obtain ⟨⟨⟨h1, _, _⟩, h4⟩, h5⟩ := hp
      ext <;> simp <;> omega
  have hbot : ∑ p ∈ ((regA (E - 1)).filter (fun p => 3 * p.2 - p.1 = i - 2)).filter
      (fun p => ¬ 2 * p.2 < p.1), sgn (p.1 + p.2) = bA i E := by
    rw [sum_of_forall_eq (x0 := (2 * (i - 2), i - 2))]
    · unfold bA
      simp only [mem_filter, mem_regA, eA]
      congr 1
      · apply propext; constructor
        · rintro ⟨⟨⟨h1, _, h3⟩, _⟩, _⟩; exact ⟨by omega, by linear_combination -h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨⟨by omega, by omega, by linear_combination -h2⟩, by ring⟩, by omega⟩
      · exact sgn_eq (by omega)
    · intro p hp
      simp only [mem_filter, mem_regA] at hp
      obtain ⟨⟨⟨_, h2, _⟩, h4⟩, h5⟩ := hp
      ext <;> simp <;> omega
  rw [hint, htop, hbot]; ring

theorem fe_B1 (i E : ℤ) : sB1 i (E - i) + bB i E = sB1 (i - 2) (E - 1) + tB i E := by
  unfold sB1
  rw [← sum_filter_add_sum_filter_not ((regB (E - i)).filter _) (fun p => 2 * p.2 < p.1),
    ← sum_filter_add_sum_filter_not ((regB (E - 1)).filter _) (fun p => 2 ≤ p.2)]
  have hint : ∑ p ∈ ((regB (E - i)).filter (fun p => p.1 - 3 * p.2 + 1 = i)).filter
      (fun p => 2 * p.2 < p.1), sgn (p.1 + p.2) =
      ∑ p ∈ ((regB (E - 1)).filter (fun p => p.1 - 3 * p.2 + 1 = i - 2)).filter
      (fun p => 2 ≤ p.2), sgn (p.1 + p.2) := by
    refine sum_nbij' (fun p => (p.1 + 1, p.2 + 1)) (fun p => (p.1 - 1, p.2 - 1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_regB] at hp ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := hp
      refine ⟨⟨⟨by omega, by omega, ?_⟩, by omega⟩, by omega⟩
      simp only [eB] at h3 ⊢; linear_combination h3 + 2 * h4
    · intro p hp
      simp only [mem_filter, mem_regB] at hp ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := hp
      refine ⟨⟨⟨by omega, by omega, ?_⟩, by omega⟩, by omega⟩
      simp only [eB] at h3 ⊢; linear_combination h3 - 2 * h4
    · intro p _; simp
    · intro p _; simp
    · intro p _; dsimp only; exact sgn_eq (by omega)
  have htop : ∑ p ∈ ((regB (E - i)).filter (fun p => p.1 - 3 * p.2 + 1 = i)).filter
      (fun p => ¬ 2 * p.2 < p.1), sgn (p.1 + p.2) = tB i E := by
    rw [sum_of_forall_eq (x0 := (2 * (1 - i), 1 - i))]
    · unfold tB
      simp only [mem_filter, mem_regB, eB]
      congr 1
      · apply propext; constructor
        · rintro ⟨⟨⟨h1, _, h3⟩, _⟩, _⟩; exact ⟨by omega, by linear_combination -h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨⟨by omega, by omega, by linear_combination -h2⟩, by ring⟩, by omega⟩
      · exact sgn_eq_neg (by omega)
    · intro p hp
      simp only [mem_filter, mem_regB] at hp
      obtain ⟨⟨⟨_, h2, _⟩, h4⟩, h5⟩ := hp
      ext <;> simp <;> omega
  have hbot : ∑ p ∈ ((regB (E - 1)).filter (fun p => p.1 - 3 * p.2 + 1 = i - 2)).filter
      (fun p => ¬ 2 ≤ p.2), sgn (p.1 + p.2) = bB i E := by
    rw [sum_of_forall_eq (x0 := (i, 1))]
    · unfold bB
      simp only [mem_filter, mem_regB, eB]
      congr 1
      · apply propext; constructor
        · rintro ⟨⟨⟨_, h2, h3⟩, _⟩, _⟩; exact ⟨by omega, by linear_combination -h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨⟨le_rfl, by omega, by linear_combination -h2⟩, by ring⟩, by omega⟩
      · exact sgn_eq_neg (by omega)
    · intro p hp
      simp only [mem_filter, mem_regB] at hp
      obtain ⟨⟨⟨h1, _, _⟩, h4⟩, h5⟩ := hp
      ext <;> simp <;> omega
  rw [hint, htop, hbot]; ring

theorem fe_B2 (i E : ℤ) : sB2 i (E - i) + bB i E = sB2 (i - 2) (E - 1) + tB i E := by
  unfold sB2
  rw [← sum_filter_add_sum_filter_not ((regB (E - i)).filter _) (fun p => 2 ≤ p.2),
    ← sum_filter_add_sum_filter_not ((regB (E - 1)).filter _) (fun p => 2 * p.2 < p.1)]
  have hint : ∑ p ∈ ((regB (E - i)).filter (fun p => 3 * p.2 - p.1 - 1 = i)).filter
      (fun p => 2 ≤ p.2), sgn (p.1 + p.2) =
      ∑ p ∈ ((regB (E - 1)).filter (fun p => 3 * p.2 - p.1 - 1 = i - 2)).filter
      (fun p => 2 * p.2 < p.1), sgn (p.1 + p.2) := by
    refine sum_nbij' (fun p => (p.1 - 1, p.2 - 1)) (fun p => (p.1 + 1, p.2 + 1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_regB] at hp ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := hp
      refine ⟨⟨⟨by omega, by omega, ?_⟩, by omega⟩, by omega⟩
      simp only [eB] at h3 ⊢; linear_combination h3 + 2 * h4
    · intro p hp
      simp only [mem_filter, mem_regB] at hp ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := hp
      refine ⟨⟨⟨by omega, by omega, ?_⟩, by omega⟩, by omega⟩
      simp only [eB] at h3 ⊢; linear_combination h3 - 2 * h4
    · intro p _; simp
    · intro p _; simp
    · intro p _; dsimp only; exact sgn_eq (by omega)
  have htop : ∑ p ∈ ((regB (E - i)).filter (fun p => 3 * p.2 - p.1 - 1 = i)).filter
      (fun p => ¬ 2 ≤ p.2), sgn (p.1 + p.2) = tB i E := by
    rw [sum_of_forall_eq (x0 := (2 - i, 1))]
    · unfold tB
      simp only [mem_filter, mem_regB, eB]
      congr 1
      · apply propext; constructor
        · rintro ⟨⟨⟨_, h2, h3⟩, _⟩, _⟩; exact ⟨by omega, by linear_combination -h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨⟨le_rfl, by omega, by linear_combination -h2⟩, by ring⟩, by omega⟩
      · exact sgn_eq_neg (by omega)
    · intro p hp
      simp only [mem_filter, mem_regB] at hp
      obtain ⟨⟨⟨h1, _, _⟩, h4⟩, h5⟩ := hp
      ext <;> simp <;> omega
  have hbot : ∑ p ∈ ((regB (E - 1)).filter (fun p => 3 * p.2 - p.1 - 1 = i - 2)).filter
      (fun p => ¬ 2 * p.2 < p.1), sgn (p.1 + p.2) = bB i E := by
    rw [sum_of_forall_eq (x0 := (2 * (i - 1), i - 1))]
    · unfold bB
      simp only [mem_filter, mem_regB, eB]
      congr 1
      · apply propext; constructor
        · rintro ⟨⟨⟨h1, _, h3⟩, _⟩, _⟩; exact ⟨by omega, by linear_combination -h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨⟨by omega, by omega, by linear_combination -h2⟩, by ring⟩, by omega⟩
      · exact sgn_eq_neg (by omega)
    · intro p hp
      simp only [mem_filter, mem_regB] at hp
      obtain ⟨⟨⟨_, h2, _⟩, h4⟩, h5⟩ := hp
      ext <;> simp <;> omega
  rw [hint, htop, hbot]; ring

/-- `[z^i q^E] z⁻¹ (1 − q z²) j(z; q)`. -/
def inh1 (i E : ℤ) : ℤ :=
  -sgn i * ((if 2 * E = i ^ 2 + i then 1 else 0) - (if 2 * E = i ^ 2 - 3 * i + 4 then 1 else 0))

/-- **`2H₁₈` satisfies (FE₁)** (doubled): `K i (E − i) = K (i − 2) (E − 1) − 2 inh1 i E`. -/
theorem fe1_K (i E : ℤ) : K i (E - i) = K (i - 2) (E - 1) - 2 * inh1 i E := by
  have h1 := fe_A1 i E
  have h2 := fe_A2 i E
  have h3 := fe_B1 i E
  have h4 := fe_B2 i E
  have key : tA i E - bA i E + tB i E - bB i E = -inh1 i E := by
    unfold tA bA tB bB inh1
    generalize sgn i = g
    generalize i ^ 2 = s
    split_ifs <;> omega
  unfold K
  linear_combination h1 + h2 + h3 + h4 + 2 * key

/-! ### The coefficients of `H₂₀` -/

/-- Monomials `z^{n+1} q^{E_A}`. -/
def sP (i e : ℤ) : ℤ := ∑ p ∈ (reg20 e).filter (fun p => p.1 + 1 = i), sgn (p.1 + p.2)
/-- Monomials `z^{−n} q^{E_A}`. -/
def sM (i e : ℤ) : ℤ := ∑ p ∈ (reg20 e).filter (fun p => -p.1 = i), sgn (p.1 + p.2)

/-- `[z^i q^e] H₂₀`. -/
def L (i e : ℤ) : ℤ := sP i e + sM i e

def uP (i E : ℤ) : ℤ :=
  (if 0 ≤ i ∧ i % 2 = 0 ∧ (i / 2) ^ 2 + i / 2 = 2 * E then sgn (i / 2) else 0) +
  (if 2 ≤ i ∧ i % 2 = 0 ∧ (i / 2) ^ 2 + 3 * (i / 2) = 2 * E then sgn (i / 2) else 0)

def uM (i E : ℤ) : ℤ :=
  (if i ≤ 0 ∧ i % 2 = 0 ∧ (i / 2) ^ 2 + 3 * (i / 2) = 2 * E then sgn (i / 2) else 0) +
  (if i ≤ -2 ∧ i % 2 = 0 ∧ (i / 2) ^ 2 + i / 2 = 2 * E then sgn (i / 2) else 0)

theorem fe_P (i E : ℤ) : sP i (E - i) = -sP (i + 1) E + uP i E := by
  unfold sP
  rw [← sum_filter_add_sum_filter_not ((reg20 E).filter _)
    (fun p => 2 * p.2 < p.1 ∧ -(2 * p.2) < p.1)]
  have hint : ∑ p ∈ (reg20 (E - i)).filter (fun p => p.1 + 1 = i), sgn (p.1 + p.2) =
      ∑ p ∈ ((reg20 E).filter (fun p => p.1 + 1 = i + 1)).filter
        (fun p => 2 * p.2 < p.1 ∧ -(2 * p.2) < p.1), -sgn (p.1 + p.2) := by
    refine sum_nbij' (fun p => (p.1 + 1, p.2)) (fun p => (p.1 - 1, p.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_reg20] at hp ⊢
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
      refine ⟨⟨⟨by omega, by omega, ?_⟩, by omega⟩, by omega, by omega⟩
      simp only [eA] at h3 ⊢; linear_combination h3 + 2 * h4
    · intro p hp
      simp only [mem_filter, mem_reg20] at hp ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5, h6⟩ := hp
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      simp only [eA] at h3 ⊢; linear_combination h3 - 2 * h4
    · intro p _; simp
    · intro p _; simp
    · intro p _; dsimp only; rw [sgn_eq_neg (a := p.1 + p.2) (b := p.1 + 1 + p.2) (by omega)]
  have hbd : ∑ p ∈ ((reg20 E).filter (fun p => p.1 + 1 = i + 1)).filter
      (fun p => ¬ (2 * p.2 < p.1 ∧ -(2 * p.2) < p.1)), sgn (p.1 + p.2) = uP i E := by
    rw [← sum_filter_add_sum_filter_not _ (fun p => 0 ≤ p.2),
      sum_of_forall_eq (x0 := (i, i / 2)), sum_of_forall_eq (x0 := (i, -(i / 2)))]
    · unfold uP
      simp only [mem_filter, mem_reg20, eA]
      generalize hu : i / 2 = u
      congr 1
      · by_cases hc : 0 ≤ i ∧ i % 2 = 0 ∧ u ^ 2 + u = 2 * E
        · rw [if_pos hc, if_pos]
          · exact sgn_eq (by omega)
          · have hi : i = 2 * u := by omega
            subst hi
            exact ⟨⟨⟨⟨by omega, by omega, by linear_combination hc.2.2⟩, by simp⟩, by omega⟩, by omega⟩
        · rw [if_neg hc, if_neg]
          rintro ⟨⟨⟨⟨h1, h2, h3⟩, _⟩, h5⟩, h6⟩
          have hi : i = 2 * u := by omega
          subst hi
          exact hc ⟨by omega, by omega, by linear_combination h3⟩
      · by_cases hc : 2 ≤ i ∧ i % 2 = 0 ∧ u ^ 2 + 3 * u = 2 * E
        · rw [if_pos hc, if_pos]
          · exact sgn_eq (by omega)
          · have hi : i = 2 * u := by omega
            subst hi
            exact ⟨⟨⟨⟨by omega, by omega, by linear_combination hc.2.2⟩, by simp⟩, by omega⟩, by omega⟩
        · rw [if_neg hc, if_neg]
          rintro ⟨⟨⟨⟨h1, h2, h3⟩, _⟩, h5⟩, h6⟩
          have hi : i = 2 * u := by omega
          subst hi
          exact hc ⟨by omega, by omega, by linear_combination h3⟩
    · intro p hp
      simp only [mem_filter, mem_reg20] at hp
      obtain ⟨⟨⟨⟨h1, h2, _⟩, h4⟩, h5⟩, h6⟩ := hp
      ext <;> simp <;> omega
    · intro p hp
      simp only [mem_filter, mem_reg20] at hp
      obtain ⟨⟨⟨⟨h1, h2, _⟩, h4⟩, h5⟩, h6⟩ := hp
      ext <;> simp <;> omega
  rw [hint, hbd, sum_neg_distrib]; ring

theorem fe_M (i E : ℤ) : sM i (E - i) = -sM (i + 1) E + uM i E := by
  unfold sM
  rw [← sum_filter_add_sum_filter_not ((reg20 (E - i)).filter _)
    (fun p => 2 * p.2 < p.1 ∧ -(2 * p.2) < p.1)]
  have hint : ∑ p ∈ ((reg20 (E - i)).filter (fun p => -p.1 = i)).filter
        (fun p => 2 * p.2 < p.1 ∧ -(2 * p.2) < p.1), sgn (p.1 + p.2) =
      ∑ p ∈ (reg20 E).filter (fun p => -p.1 = i + 1), -sgn (p.1 + p.2) := by
    refine sum_nbij' (fun p => (p.1 - 1, p.2)) (fun p => (p.1 + 1, p.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_reg20] at hp ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5, h6⟩ := hp
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      simp only [eA] at h3 ⊢; linear_combination h3 + 2 * h4
    · intro p hp
      simp only [mem_filter, mem_reg20] at hp ⊢
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
      refine ⟨⟨⟨by omega, by omega, ?_⟩, by omega⟩, by omega, by omega⟩
      simp only [eA] at h3 ⊢; linear_combination h3 - 2 * h4
    · intro p _; simp
    · intro p _; simp
    · intro p _; dsimp only; rw [sgn_eq_neg (a := p.1 + p.2) (b := p.1 - 1 + p.2) (by omega)]
  have hbd : ∑ p ∈ ((reg20 (E - i)).filter (fun p => -p.1 = i)).filter
      (fun p => ¬ (2 * p.2 < p.1 ∧ -(2 * p.2) < p.1)), sgn (p.1 + p.2) = uM i E := by
    rw [← sum_filter_add_sum_filter_not _ (fun p => 0 ≤ p.2),
      sum_of_forall_eq (x0 := (-i, -(i / 2))), sum_of_forall_eq (x0 := (-i, i / 2))]
    · unfold uM
      simp only [mem_filter, mem_reg20, eA]
      generalize hu : i / 2 = u
      congr 1
      · by_cases hc : i ≤ 0 ∧ i % 2 = 0 ∧ u ^ 2 + 3 * u = 2 * E
        · rw [if_pos hc, if_pos]
          · exact sgn_eq (by omega)
          · have hi : i = 2 * u := by omega
            subst hi
            exact ⟨⟨⟨⟨by omega, by omega, by linear_combination hc.2.2⟩, by simp⟩, by omega⟩, by omega⟩
        · rw [if_neg hc, if_neg]
          rintro ⟨⟨⟨⟨h1, h2, h3⟩, _⟩, h5⟩, h6⟩
          have hi : i = 2 * u := by omega
          subst hi
          exact hc ⟨by omega, by omega, by linear_combination h3⟩
      · by_cases hc : i ≤ -2 ∧ i % 2 = 0 ∧ u ^ 2 + u = 2 * E
        · rw [if_pos hc, if_pos]
          · exact sgn_eq (by omega)
          · have hi : i = 2 * u := by omega
            subst hi
            exact ⟨⟨⟨⟨by omega, by omega, by linear_combination hc.2.2⟩, by simp⟩, by omega⟩, by omega⟩
        · rw [if_neg hc, if_neg]
          rintro ⟨⟨⟨⟨h1, h2, h3⟩, _⟩, h5⟩, h6⟩
          have hi : i = 2 * u := by omega
          subst hi
          exact hc ⟨by omega, by omega, by linear_combination h3⟩
    · intro p hp
      simp only [mem_filter, mem_reg20] at hp
      obtain ⟨⟨⟨⟨h1, h2, _⟩, h4⟩, h5⟩, h6⟩ := hp
      ext <;> simp <;> omega
    · intro p hp
      simp only [mem_filter, mem_reg20] at hp
      obtain ⟨⟨⟨⟨h1, h2, _⟩, h4⟩, h5⟩, h6⟩ := hp
      ext <;> simp <;> omega
  rw [hint, hbd, sum_neg_distrib]

/-- `[z^i q^E] z⁻⁴ q⁻¹ (1 − q z²) j(z²; q)`. -/
def inh2 (i E : ℤ) : ℤ :=
  if i % 2 = 0 then
    sgn (i / 2) * ((if (i / 2) ^ 2 + i / 2 = 2 * E then 1 else 0) +
      (if (i / 2) ^ 2 + 3 * (i / 2) = 2 * E then 1 else 0))
  else 0

/-- **`H₂₀` satisfies (FE₂)**: `L i (E − i) = −L (i + 1) E + inh2 i E`. -/
theorem fe2_L (i E : ℤ) : L i (E - i) = -L (i + 1) E + inh2 i E := by
  have h1 := fe_P i E
  have h2 := fe_M i E
  have key : uP i E + uM i E = inh2 i E := by
    unfold uP uM inh2
    generalize hu : i / 2 = u
    generalize sgn u = g
    generalize u ^ 2 = s
    split_ifs <;> omega
  unfold L
  linear_combination h1 + h2 + key

/-- **`H₂₀(−1) = 0`**, coefficient by coefficient. -/
theorem alt_L (e : ℤ) : ∑ i ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9), sgn i * L i e = 0 := by
  unfold L sP sM
  simp only [mul_add, sum_add_distrib, mul_sum]
  have hP : ∑ i ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9), ∑ p ∈ (reg20 e).filter (fun p => p.1 + 1 = i),
      sgn i * sgn (p.1 + p.2) = ∑ p ∈ reg20 e, sgn (p.1 + 1) * sgn (p.1 + p.2) := by
    rw [← sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => p.1 + 1)
      (t := Icc (-(8 * |e| + 9)) (8 * |e| + 9))]
    · refine sum_congr rfl fun i _ => sum_congr rfl fun p hp => ?_
      rw [(mem_filter.1 hp).2]
    · intro p hp
      obtain ⟨h1, h2, h3⟩ := mem_reg20.1 hp
      have h1' : 2 * |p.2| ≤ p.1 := by
        rcases abs_cases p.2 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> omega
      obtain ⟨he, hn⟩ := bound20 h1' h3
      simp only [mem_Icc, abs_of_nonneg he]; omega
  have hM : ∑ i ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9), ∑ p ∈ (reg20 e).filter (fun p => -p.1 = i),
      sgn i * sgn (p.1 + p.2) = ∑ p ∈ reg20 e, sgn (-p.1) * sgn (p.1 + p.2) := by
    rw [← sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => -p.1)
      (t := Icc (-(8 * |e| + 9)) (8 * |e| + 9))]
    · refine sum_congr rfl fun i _ => sum_congr rfl fun p hp => ?_
      rw [(mem_filter.1 hp).2]
    · intro p hp
      obtain ⟨h1, h2, h3⟩ := mem_reg20.1 hp
      have h1' : 2 * |p.2| ≤ p.1 := by
        rcases abs_cases p.2 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> omega
      obtain ⟨he, hn⟩ := bound20 h1' h3
      simp only [mem_Icc, abs_of_nonneg he]; omega
  rw [hP, hM, ← sum_add_distrib]
  refine sum_eq_zero fun p _ => ?_
  rw [sgn_eq_neg (a := p.1 + 1) (b := -p.1) (by omega)]; ring

/-! ### Uniqueness -/

theorem regA_neg {e : ℤ} (he : e < 0) : regA e = ∅ := by
  refine eq_empty_of_forall_not_mem fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := mem_regA.1 hp
  have h1' : 2 * |p.2| ≤ p.1 := by rw [abs_of_nonneg h1]; exact h2
  exact absurd (bound20 h1' h3).1 (by omega)

theorem regB_neg {e : ℤ} (he : e < 0) : regB e = ∅ := by
  refine eq_empty_of_forall_not_mem fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := mem_regB.1 hp
  have hB : eA p.1 (-p.2) = 2 * e := by simp only [eA, eB] at h3 ⊢; linarith
  have h1' : 2 * |(-p.2)| ≤ p.1 := by rw [abs_neg, abs_of_nonneg (by omega)]; exact h2
  exact absurd (bound20 h1' hB).1 (by omega)

theorem reg20_neg {e : ℤ} (he : e < 0) : reg20 e = ∅ := by
  refine eq_empty_of_forall_not_mem fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := mem_reg20.1 hp
  have h1' : 2 * |p.2| ≤ p.1 := by
    rcases abs_cases p.2 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;> omega
  exact absurd (bound20 h1' h3).1 (by omega)

theorem K_neg {i e : ℤ} (he : e < 0) : K i e = 0 := by
  simp [K, sA1, sA2, sB1, sB2, regA_neg he, regB_neg he]

theorem L_neg {i e : ℤ} (he : e < 0) : L i e = 0 := by
  simp [L, sP, sM, reg20_neg he]

/-- The homogeneous (FE₁) has no nonzero solution in power series. -/
theorem hom1_zero (Y : ℤ → ℤ → ℤ) (hneg : ∀ i e, e < 0 → Y i e = 0)
    (h : ∀ i E, Y i (E - i) = Y (i - 2) (E - 1)) (i e : ℤ) : Y i e = 0 := by
  have step : ∀ s : ℕ, ∀ i e, Y i e = Y (i - 2 * s) (e + s * i - s * s) := by
    intro s
    induction s with
    | zero => intro i e; simp
    | succ s ih =>
      intro i e
      rw [ih i e]
      have := h (i - 2 * s) (e + s * i - s * s + (i - 2 * s))
      rw [show e + (s : ℤ) * i - s * s + (i - 2 * s) - (i - 2 * s) = e + s * i - s * s by ring]
        at this
      rw [this]
      congr 1 <;> push_cast <;> ring
  set S : ℤ := |i| + |e| + 1 with hS
  have hS0 : 0 ≤ S := by positivity
  rw [step S.toNat i e, Int.toNat_of_nonneg hS0]
  apply hneg
  have hS1 : 1 ≤ S := by rw [hS]; linarith [abs_nonneg i, abs_nonneg e]
  have h1 : S * i ≤ S * |i| := mul_le_mul_of_nonneg_left (le_abs_self i) hS0
  have h2 : e ≤ |e| := le_abs_self e
  have h3 : |e| ≤ S * |e| := le_mul_of_one_le_left (abs_nonneg e) hS1
  have h4 : S * S = S * |i| + S * |e| + S := by
    conv_lhs => rw [hS]
    rw [← hS]; ring
  linarith

/-- **(2.18) from (FE₁).** A family of power series in `q` satisfying (FE₁) is `H₁₈`. -/
theorem eq_H18_of_fe1 (F : ℤ → ℤ → ℤ) (hneg : ∀ i e, e < 0 → F i e = 0)
    (hfe : ∀ i E, F i (E - i) = F (i - 2) (E - 1) - inh1 i E) (i e : ℤ) :
    2 * F i e = K i e := by
  have := hom1_zero (fun i e => 2 * F i e - K i e)
    (fun i e he => by simp only [hneg i e he, K_neg he]; ring)
    (fun i E => by simp only; rw [hfe, fe1_K]; ring) i e
  simp only at this; linarith

theorem tri_succ (n : ℤ) : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
  rw [show (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n by ring]
  omega

/-- Homogeneous (FE₂) solutions are `G 0` shifted: `G i e = (−1)^i G 0 (e − i(i−1)/2)`. -/
theorem hom2_shift (G : ℤ → ℤ → ℤ) (h : ∀ i E, G i (E - i) = -G (i + 1) E) :
    ∀ i e, G i e = sgn i * G 0 (e - i * (i - 1) / 2) := by
  have up : ∀ i e, G (i + 1) e = -G i (e - i) := fun i e => by rw [h i e]; ring
  have down : ∀ i x, G i x = -G (i + 1) (x + i) := fun i x => by
    rw [← h i (x + i)]; ring_nf
  have hpos : ∀ n : ℕ, ∀ e, G n e = sgn n * G 0 (e - n * (n - 1) / 2) := by
    intro n
    induction n with
    | zero => intro e; simp [sgn]
    | succ n ih =>
      intro e
      push_cast
      rw [up, ih, tri_succ, sgn_eq_neg (a := (n : ℤ) + 1) (b := n) (by omega)]
      ring_nf
  have hneg : ∀ n : ℕ, ∀ e, G (-(n : ℤ)) e = sgn (-(n : ℤ)) * G 0 (e - (-(n : ℤ)) * (-(n : ℤ) - 1) / 2) := by
    intro n
    induction n with
    | zero => intro e; simpa using hpos 0 e
    | succ n ih =>
      intro e
      push_cast
      rw [down, show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring, ih,
        sgn_eq_neg (a := -((n : ℤ) + 1)) (b := -(n : ℤ)) (by omega)]
      have : (-(n : ℤ)) * (-(n : ℤ) - 1) / 2 = (-((n : ℤ) + 1)) * (-((n : ℤ) + 1) - 1) / 2 - (n + 1) := by
        rw [show (-((n : ℤ) + 1)) * (-((n : ℤ) + 1) - 1) = (-(n : ℤ)) * (-(n : ℤ) - 1) + 2 * (n + 1) by ring]
        omega
      rw [this]; ring_nf
  intro i e
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · exact hpos n e
  · exact hneg n e

/-- **(2.20) from (FE₂).** A family of power series in `q` satisfying (FE₂) and vanishing at
`z = −1` (the alternating sum over the window `|i| ≤ 8|e| + 9`, which contains its `z`-support for
`F₂`) is `H₂₀`. -/
theorem eq_H20_of_fe2 (F : ℤ → ℤ → ℤ) (hneg : ∀ i e, e < 0 → F i e = 0)
    (halt : ∀ e, ∑ i ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9), sgn i * F i e = 0)
    (hfe : ∀ i E, F i (E - i) = -F (i + 1) E + inh2 i E) (i e : ℤ) : F i e = L i e := by
  set G : ℤ → ℤ → ℤ := fun i e => F i e - L i e with hG
  have hGh : ∀ i E, G i (E - i) = -G (i + 1) E := fun i E => by
    simp only [hG]; rw [hfe, fe2_L]; ring
  have hGneg : ∀ i e, e < 0 → G i e = 0 := fun i e he => by
    simp only [hG, hneg i e he, L_neg he]; ring
  have hGalt : ∀ e, ∑ i ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9), sgn i * G i e = 0 := fun e => by
    simp only [hG, mul_sub, sum_sub_distrib, halt e, alt_L e]; ring
  have hsh := hom2_shift G hGh
  have sq1 : ∀ k : ℤ, sgn k * sgn k = 1 := fun k => by unfold sgn; split_ifs <;> norm_num
  have zero0 : ∀ N : ℕ, ∀ e : ℤ, e < N → G 0 e = 0 := by
    intro N
    induction N with
    | zero => intro e he; exact hGneg 0 e (by exact_mod_cast he)
    | succ N ih =>
      intro e he
      push_cast at he
      by_cases hlt : e < N
      · exact ih e hlt
      have h' : ∑ c ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9), G 0 (e - c * (c - 1) / 2) = 0 := by
        have hh : ∑ c ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9), G 0 (e - c * (c - 1) / 2) =
            ∑ c ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9), sgn c * G c e :=
          sum_congr rfl fun c _ => by rw [hsh c e, ← mul_assoc, sq1, one_mul]
        rw [hh]; exact hGalt e
      have hae := abs_nonneg e
      have hW0 : (0 : ℤ) ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9) := by
        simp only [mem_Icc]; constructor <;> linarith
      have hW1 : (1 : ℤ) ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9) := by
        simp only [mem_Icc]; constructor <;> linarith
      have hoth : ∀ c ∈ Icc (-(8 * |e| + 9)) (8 * |e| + 9), c ≠ 0 ∧ c ≠ 1 →
          G 0 (e - c * (c - 1) / 2) = 0 := by
        intro c _ hc
        apply ih
        have hc2 : 2 ≤ c * (c - 1) := by
          rcases le_or_lt c 0 with h0 | h0
          · have : c ≤ -1 := by omega
            nlinarith
          · have : 2 ≤ c := by omega
            nlinarith
        generalize c * (c - 1) = t at hc2 ⊢
        omega
      rw [sum_eq_add (0 : ℤ) 1 (by norm_num) hoth (fun h => absurd hW0 h)
        (fun h => absurd hW1 h)] at h'
      have e0 : (0 : ℤ) * (0 - 1) / 2 = 0 := by norm_num
      have e1 : (1 : ℤ) * (1 - 1) / 2 = 0 := by norm_num
      rw [e0, e1, sub_zero] at h'
      linarith
  have hall : ∀ e, G 0 e = 0 := fun e => zero0 (e.toNat + 1) e (by omega)
  have := hsh i e
  rw [hall, mul_zero] at this
  simp only [hG] at this; linarith

end OPAC001.HeckeFE
