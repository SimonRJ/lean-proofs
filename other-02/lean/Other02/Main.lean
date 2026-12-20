import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.Degrees
import Other02.Defs
import Other02.PolyLemmas

/-!
# The degree-eight case of the Miura-ori flip-graph degree bound

We formalise the logical certificate of the paper (Section 8):

* Lemma 5.1 (six-row uniqueness) and Lemma 7.2 (growth bounds degree) are proved here.
* Proposition 6.1 (`E₈ = p̂₈` on `m, n ≥ 7`), Proposition 7.1 (the aggregate remainder has total
  degree exactly `5`) and Theorem 1.1 (every split remainder has total degree `≤ 5` on the high
  quadrant and on every boundary strip) are derived from explicit, named inputs:
  - `GuptaInputs`: the results of Gupta [3] that the paper quotes (Theorem 8.9, Corollary 3.7 via
    Lemma 4.1, Lemmas 6.2–6.3) and the paper's own Theorem 3.1, whose proof refines Gupta's
    Lemmas 8.1–8.8;
  - `TransferTables`: the exact transfer-matrix values of Tables 1 and 2.
-/

open Finset

namespace Miura8

/-! ### Concrete counts -/

/-- `E₈(m, n)`. -/
noncomputable def E8 (m n : ℕ) : ℕ := Ecount m n 8

/-- The single-side term `f_{(a,b)}(x)` of equation (6) at `d = 8`. -/
def fss (a b x : ℕ) : ℕ :=
  if a = b then 2 * (x - 2).choose 6 else if a = b + 1 ∨ b = a + 1 then (x - 2).choose 6 else 0

/-- The remainder `R_{(a,b)}(m, n) = N_{(a,b)}(m, n) - 2 f_{(a,b)}(n) - 2 f_{(a,b)}(m)`
(equation (5)). -/
noncomputable def R (a b m n : ℕ) : ℤ := Nsplit m n a b - 2 * fss a b n - 2 * fss a b m

/-- The aggregate non-single-side count `A₈ = E₈ - 4 C(m-2, 6) - 4 C(n-2, 6)` (equation (10)). -/
noncomputable def A8 (m n : ℕ) : ℤ := E8 m n - 4 * (m - 2).choose 6 - 4 * (n - 2).choose 6

/-! ### Data from the paper -/

/-- Gupta's displayed polynomial `p̂₈` (equation (9)). -/
def p8hat (m n : ℚ) : ℚ :=
  (1 / 180) * (m ^ 6 + n ^ 6) - (1 / 60) * (m ^ 5 + n ^ 5) + 3 * (m ^ 4 * n + m * n ^ 4) +
  (14 / 3) * (m ^ 3 * n ^ 2 + m ^ 2 * n ^ 3) + (95 / 36) * (m ^ 4 + n ^ 4) +
  (91 / 3) * (m ^ 3 * n + m * n ^ 3) + 210 * m ^ 2 * n ^ 2 - (1399 / 12) * (m ^ 3 + n ^ 3) -
  (2780 / 3) * (m ^ 2 * n + m * n ^ 2) - (41609 / 45) * (m ^ 2 + n ^ 2) - (11822 / 3) * m * n +
  (125353 / 5) * (m + n) - 56788

/-- Coefficients of `p̂₈`: entry `j` of row `i` is the coefficient of `mⁱ nʲ`. -/
def p8L : List (List ℚ) :=
  [[-56788, 125353 / 5, -41609 / 45, -1399 / 12, 95 / 36, -1 / 60, 1 / 180],
   [125353 / 5, -11822 / 3, -2780 / 3, 91 / 3, 3, 0, 0],
   [-41609 / 45, -2780 / 3, 210, 14 / 3, 0, 0, 0],
   [-1399 / 12, 91 / 3, 14 / 3, 0, 0, 0, 0],
   [95 / 36, 3, 0, 0, 0, 0, 0],
   [-1 / 60, 0, 0, 0, 0, 0, 0],
   [1 / 180, 0, 0, 0, 0, 0, 0]]

/-- Coefficients of `p̂₈`. -/
def p8c (i j : ℕ) : ℚ := (p8L.getD i []).getD j 0

lemma ev6_p8c (x y : ℚ) : ev6 p8c x y = p8hat x y := by
  simp only [ev6, sum_range_succ, sum_range_zero, p8c, p8L, p8hat, List.getD_cons_zero,
    List.getD_cons_succ]; ring

lemma p8c_symm (i j : ℕ) (hi : i < 7) (hj : j < 7) : p8c i j = p8c j i := by
  interval_cases i <;> interval_cases j <;> simp [p8c, p8L]

/-- Table 1: exact values of `E₈(m, n)`; row `m - 7`, column `n - 7`. -/
def table1L : List (List ℕ) :=
  [[215820, 348128, 523690, 749616, 1033728, 1384596, 1811578],
   [348128, 540028, 788332, 1101364, 1488232, 1958864, 2524048],
   [523690, 788332, 1124264, 1541080, 2049230, 2660056, 3385832],
   [749616, 1101364, 1541080, 2079684, 2729024, 3501912, 4412164],
   [1033728, 1488232, 2049230, 2729024, 3540916, 4499244, 5619422],
   [1384596, 1958864, 2660056, 3501912, 4499244, 5667972, 7025164]]

/-- Table 1 as a function of `(m, n)`, `7 ≤ m ≤ 12`, `7 ≤ n ≤ 13`. -/
def table1 (m n : ℕ) : ℕ := (table1L.getD (m - 7) []).getD (n - 7) 0

/-- Table 2: exact values of `A₈(m, n)`; row `m - 2`, column `n - 7`. -/
def table2L : List (List ℤ) :=
  [[292, 920, 2400, 5396, 10836, 19952, 34320],
   [4548, 10672, 21686, 39818, 67776, 108764, 166498],
   [20356, 41308, 74776, 124644, 195252, 291412, 418424],
   [56850, 104108, 173028, 268420, 395622, 560516, 769544],
   [120336, 204688, 320804, 474596, 672576, 921872, 1230244]]

/-- Table 2 as a function of `(m, n)`, `2 ≤ m ≤ 6`, `7 ≤ n ≤ 13`. -/
def table2 (m n : ℕ) : ℤ := (table2L.getD (m - 2) []).getD (n - 7) 0

lemma table1_eq_p8hat (r s : ℕ) (hr1 : 7 ≤ r) (hr2 : r ≤ 12) (hs1 : 7 ≤ s) (hs2 : s ≤ 13) :
    (table1 r s : ℚ) = p8hat r s := by
  interval_cases r <;> interval_cases s <;> norm_num [table1, table1L, p8hat]

/-- Coefficients of `C(x-2, 6) = (x-2)(x-3)⋯(x-7)/720`. -/
def binc (k : ℕ) : ℚ := [7, -223 / 20, 319 / 45, -37 / 16, 59 / 144, -3 / 80, 1 / 720].getD k 0

lemma choose_six (x : ℕ) (hx : 7 ≤ x) : ((x - 2).choose 6 : ℚ) = ev6u binc x := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z + 7 := ⟨x - 7, by omega⟩
  have h := Nat.descFactorial_eq_factorial_mul_choose (z + 7 - 2) 6
  rw [show z + 7 - 2 = z + 5 by omega] at h ⊢
  have hd : ((z + 5).descFactorial 6 : ℚ) = (z + 5) * (z + 4) * (z + 3) * (z + 2) * (z + 1) * z := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
    push_cast [show z + 5 - 5 = z by omega, show z + 5 - 4 = z + 1 by omega,
      show z + 5 - 3 = z + 2 by omega, show z + 5 - 2 = z + 3 by omega,
      show z + 5 - 1 = z + 4 by omega, show z + 5 - 0 = z + 5 by omega]
    ring
  have hq : ((z + 5).descFactorial 6 : ℚ) = 720 * ((z + 5).choose 6 : ℚ) := by
    rw [h]; push_cast; norm_num [Nat.factorial]
  simp only [ev6u, sum_range_succ, sum_range_zero, binc, List.getD_cons_zero, List.getD_cons_succ]
  push_cast
  linarith [hd, hq]

/-- Coefficients of the aggregate remainder (Appendix A, divided by `15`). -/
def a8L : List (List ℚ) :=
  [[-56844, 125576 / 5, -953, -322 / 3, 1, 2 / 15],
   [125576 / 5, -11822 / 3, -2780 / 3, 91 / 3, 3],
   [-953, -2780 / 3, 210, 14 / 3],
   [-322 / 3, 91 / 3, 14 / 3],
   [1, 3],
   [2 / 15]]

/-- Coefficients of the aggregate remainder: zero in total degree `> 5`. -/
def a8c (i j : ℕ) : ℚ := if i + j ≤ 5 then (a8L.getD i []).getD j 0 else 0

lemma a8c_low (i j : ℕ) (h : 5 < i + j) : a8c i j = 0 := by
  unfold a8c; rw [if_neg (by omega)]

/-! ### Inputs -/

/-- The results of Gupta [3] quoted by the paper, together with the paper's Theorem 3.1
(split-refined polynomiality), whose proof is a refinement of Gupta's Lemmas 8.1–8.8.
None of these is proved in this repository. -/
structure GuptaInputs : Prop where
  /-- [3, Theorem 8.9]: on `m, n ≥ 7`, `E₈` agrees with a symmetric polynomial of degree at most
  `6` in each variable. -/
  P8_exists : ∃ c : ℕ → ℕ → ℚ, (∀ i j, i < 7 → j < 7 → c i j = c j i) ∧
    ∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (E8 m n : ℚ) = ev6 c m n
  /-- Lemma 4.1 (from the envelope parameter count [3, Corollary 3.7]):
  `E₈(m, n) = O((m + n)¹¹)` on `m, n ≥ 7`. -/
  E8_growth : ∃ C : ℚ, ∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (E8 m n : ℚ) ≤ C * ((m : ℚ) + n) ^ 11
  /-- [3, Lemmas 6.2–6.3]: the remainders in the single-side decomposition are nonnegative. -/
  R_nonneg : ∀ a b m n : ℕ, a + b = 8 → 1 ≤ a → a ≤ b → 2 ≤ m → 2 ≤ n → 0 ≤ R a b m n
  /-- Theorem 3.1, high region: each split count is a polynomial of degree `≤ 6` in each variable
  on `m, n ≥ 7`. -/
  N_high : ∀ a b : ℕ, a + b = 8 → 1 ≤ a → a ≤ b → ∃ c : ℕ → ℕ → ℚ,
    ∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (Nsplit m n a b : ℚ) = ev6 c m n
  /-- Theorem 3.1, rows: for fixed `m ≥ 2`, each split count is a polynomial of degree `≤ 6`
  in `n` on `n ≥ 7`. -/
  N_row : ∀ a b m : ℕ, a + b = 8 → 1 ≤ a → a ≤ b → 2 ≤ m → ∃ e : ℕ → ℚ,
    ∀ n : ℕ, 7 ≤ n → (Nsplit m n a b : ℚ) = ev6u e n
  /-- Theorem 3.1, columns: the same with `m` and `n` interchanged. -/
  N_col : ∀ a b n : ℕ, a + b = 8 → 1 ≤ a → a ≤ b → 2 ≤ n → ∃ e : ℕ → ℚ,
    ∀ m : ℕ, 7 ≤ m → (Nsplit m n a b : ℚ) = ev6u e m

/-- The exact transfer-matrix values of Tables 1 and 2 (computed by the paper's verifier). -/
structure TransferTables : Prop where
  table1_eq : ∀ m n : ℕ, 7 ≤ m → m ≤ 12 → 7 ≤ n → n ≤ 13 → E8 m n = table1 m n
  table2_eq : ∀ m n : ℕ, 2 ≤ m → m ≤ 6 → 7 ≤ n → n ≤ 13 → A8 m n = table2 m n

/-! ### Lemma 5.1 and Proposition 6.1 -/

lemma ev6_sub (c d : ℕ → ℕ → ℚ) (x y : ℚ) :
    ev6 (fun i j => c i j - d i j) x y = ev6 c x y - ev6 d x y := by
  simp only [ev6, sub_mul, sum_sub_distrib]

lemma ev6_congr {c d : ℕ → ℕ → ℚ} (h : ∀ i j, i < 7 → j < 7 → c i j = d i j) (x y : ℚ) :
    ev6 c x y = ev6 d x y := by
  unfold ev6
  apply sum_congr rfl; intro i hi; apply sum_congr rfl; intro j hj
  rw [h i j (mem_range.1 hi) (mem_range.1 hj)]

lemma pts_card (a k : ℕ) : k ≤ ((range k).image (fun i : ℕ => ((a + i : ℕ) : ℚ))).card := by
  rw [card_image_of_injective _ (fun x y h => by simpa using h), card_range]

/-- **Lemma 5.1 (six-row uniqueness)**, in coefficient form: a symmetric polynomial of degree
`≤ 6` in each variable, without `m⁶n⁶` term, vanishing on `{7,…,12} × {7,…,13}`, is zero. -/
lemma six_row_unique (D : ℕ → ℕ → ℚ) (hsym : ∀ i j, i < 7 → j < 7 → D i j = D j i)
    (h66 : D 6 6 = 0) (hz : ∀ r s : ℕ, 7 ≤ r → r ≤ 12 → 7 ≤ s → s ≤ 13 → ev6 D r s = 0) :
    ∀ i j, i < 7 → j < 7 → D i j = 0 := by
  -- each row `r` gives a polynomial in `s` with seven roots
  have hrow : ∀ r : ℕ, 7 ≤ r → r ≤ 12 → ∀ j < 7, ∑ i ∈ range 7, D i j * (r : ℚ) ^ i = 0 := by
    intro r hr1 hr2
    apply coeffs_zero 7 (fun j => ∑ i ∈ range 7, D i j * (r : ℚ) ^ i) _ (pts_card 7 7)
    intro x hx
    simp only [mem_image, mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have := hz r (7 + k) hr1 hr2 (by omega) (by omega)
    rw [← this, ev6, sum_comm]
    apply sum_congr rfl; intro j _; rw [sum_mul]
  -- each column polynomial vanishes at `7, …, 12`
  have hcol : ∀ j < 7, (∀ x ∈ (range 6).image (fun i : ℕ => ((7 + i : ℕ) : ℚ)),
      ∑ i ∈ range 7, D i j * x ^ i = 0) := by
    intro j hj x hx
    simp only [mem_image, mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact hrow (7 + k) (by omega) (by omega) j hj
  have hlow : ∀ j < 7, D 6 j = 0 → ∀ i < 7, D i j = 0 := by
    intro j hj h6 i hi
    rcases Nat.lt_or_ge i 6 with h | h
    · apply coeffs_zero 6 (fun i => D i j) _ (pts_card 7 6) _ i h
      intro x hx
      have := hcol j hj x hx
      rwa [sum_range_succ, h6, zero_mul, add_zero] at this
    · rw [show i = 6 by omega]; exact h6
  have h6col : ∀ i < 7, D i 6 = 0 := hlow 6 (by norm_num) h66
  intro i j hi hj
  exact hlow j hj (by rw [hsym 6 j (by norm_num) hj]; exact h6col j hj) i hi

/-- **Proposition 6.1.** On `m, n ≥ 7`, `E₈(m, n) = p̂₈(m, n)`. -/
theorem E8_eq_p8hat (H : GuptaInputs) (T : TransferTables) (m n : ℕ) (hm : 7 ≤ m)
    (hn : 7 ≤ n) : (E8 m n : ℚ) = p8hat m n := by
  obtain ⟨c, hcsym, hc⟩ := H.P8_exists
  obtain ⟨C, hC⟩ := H.E8_growth
  -- the `m⁶n⁶` coefficient vanishes (Lemma 4.1)
  have h66 : c 6 6 = 0 := by
    have := top_coeff_zero 12 11 (by norm_num)
      (fun r => ∑ i ∈ range 7, ∑ j ∈ range 7, if i + j = r then c i j * (1 : ℚ) ^ i else 0)
      (C * 2 ^ 11) 7 (by
        intro t ht
        have e := ev6_ray c 1 t
        rw [one_mul] at e
        rw [← e, ← hc t t ht ht]
        have h0 : (0 : ℚ) ≤ E8 t t := by positivity
        rw [abs_of_nonneg h0]
        calc (E8 t t : ℚ) ≤ C * ((t : ℚ) + t) ^ 11 := hC t t ht ht
          _ = C * 2 ^ 11 * (t : ℚ) ^ 11 := by ring)
    simpa [sum_range_succ] using this
  set D : ℕ → ℕ → ℚ := fun i j => c i j - p8c i j
  have hD := six_row_unique D
    (fun i j hi hj => by simp only [D]; rw [hcsym i j hi hj, p8c_symm i j hi hj])
    (by simp [D, h66, p8c, p8L])
    (by
      intro r s hr1 hr2 hs1 hs2
      simp only [D]
      rw [ev6_sub, ← hc r s hr1 (by omega), ev6_p8c, T.table1_eq r s hr1 hr2 hs1 hs2,
        table1_eq_p8hat r s hr1 hr2 hs1 hs2]
      ring)
  rw [hc m n hm hn, ← ev6_p8c]
  exact ev6_congr (fun i j hi hj => by have := hD i j hi hj; simp only [D] at this; linarith) _ _

/-! ### Proposition 7.1 -/

/-- **Proposition 7.1.** On `m, n ≥ 7`, `A₈` agrees with the polynomial of Appendix A, which has
total degree exactly `5`. -/
theorem A8_eq (H : GuptaInputs) (T : TransferTables) (m n : ℕ) (hm : 7 ≤ m) (hn : 7 ≤ n) :
    (A8 m n : ℚ) = ev6 a8c m n := by
  unfold A8
  push_cast
  rw [E8_eq_p8hat H T m n hm hn, choose_six m hm, choose_six n hn]
  simp only [ev6, ev6u, sum_range_succ, sum_range_zero, a8c, a8L, binc, p8hat,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  norm_num
  ring

theorem a8c_total_degree : (∀ i j, 5 < i + j → a8c i j = 0) ∧ a8c 5 0 ≠ 0 :=
  ⟨a8c_low, by norm_num [a8c, a8L]⟩

/-! ### Theorem 1.1 -/

lemma A8_eq_sum (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    A8 m n = 2 * R 1 7 m n + 2 * R 2 6 m n + 2 * R 3 5 m n + R 4 4 m n := by
  unfold A8 R E8
  rw [Ecount_eight hm hn]
  simp only [fss]
  norm_num
  ring

lemma R_le_A8 (H : GuptaInputs) (a b m n : ℕ) (hab : a + b = 8) (ha : 1 ≤ a) (hle : a ≤ b)
    (hm : 2 ≤ m) (hn : 2 ≤ n) : 0 ≤ R a b m n ∧ R a b m n ≤ A8 m n := by
  have h17 := H.R_nonneg 1 7 m n rfl le_rfl (by norm_num) hm hn
  have h26 := H.R_nonneg 2 6 m n rfl (by norm_num) (by norm_num) hm hn
  have h35 := H.R_nonneg 3 5 m n rfl (by norm_num) (by norm_num) hm hn
  have h44 := H.R_nonneg 4 4 m n rfl (by norm_num) le_rfl hm hn
  have hsum := A8_eq_sum m n (by omega) (by omega)
  have : (a = 1 ∧ b = 7) ∨ (a = 2 ∧ b = 6) ∨ (a = 3 ∧ b = 5) ∨ (a = 4 ∧ b = 4) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith

/-- The single-side coefficient `κ` with `f_{(a,b)} = κ C(x-2, 6)` for the splits of `8`. -/
lemma fss_eq (a b x : ℕ) (hab : a + b = 8) :
    fss a b x = (if a = b then 2 else 0) * (x - 2).choose 6 := by
  unfold fss
  split_ifs <;> first | rfl | omega

lemma R_eval (a b m n : ℕ) (hab : a + b = 8) :
    (R a b m n : ℚ) = Nsplit m n a b - 2 * (if a = b then 2 else 0) * ((n - 2).choose 6 : ℚ) -
      2 * (if a = b then 2 else 0) * ((m - 2).choose 6 : ℚ) := by
  unfold R
  rw [fss_eq a b n hab, fss_eq a b m hab]
  split_ifs <;> push_cast <;> ring

/-- Boundary rows: `A₈(m, ·)` has degree `≤ 5` for `2 ≤ m ≤ 6`, hence is `O(n⁵)`. -/
lemma A8_row_bound (H : GuptaInputs) (T : TransferTables) (m : ℕ) (hm1 : 2 ≤ m) (hm2 : m ≤ 6) :
    ∃ B : ℚ, ∀ n : ℕ, 7 ≤ n → (A8 m n : ℚ) ≤ B * (n : ℚ) ^ 5 := by
  obtain ⟨e17, h17⟩ := H.N_row 1 7 m rfl le_rfl (by norm_num) hm1
  obtain ⟨e26, h26⟩ := H.N_row 2 6 m rfl (by norm_num) (by norm_num) hm1
  obtain ⟨e35, h35⟩ := H.N_row 3 5 m rfl (by norm_num) (by norm_num) hm1
  obtain ⟨e44, h44⟩ := H.N_row 4 4 m rfl (by norm_num) le_rfl hm1
  set g : ℕ → ℚ := fun k => 2 * e17 k + 2 * e26 k + 2 * e35 k + e44 k - 4 * binc k -
    (if k = 0 then 4 * ((m - 2).choose 6 : ℚ) else 0) with hg
  have hA : ∀ n, 7 ≤ n → (A8 m n : ℚ) = ev6u g n := by
    intro n hn
    unfold A8 E8
    rw [Ecount_eight (by omega) (by omega)]
    push_cast
    rw [h17 n hn, h26 n hn, h35 n hn, h44 n hn, choose_six n hn]
    simp only [ev6u, sum_range_succ, sum_range_zero, hg, binc, List.getD_cons_zero,
      List.getD_cons_succ]
    norm_num
    ring
  -- the sixth difference of the table row vanishes, so the `n⁶` coefficient is `0`
  have hg6 : g 6 = 0 := by
    have hd := delta6_ev6u g 7
    have : delta6 (fun n => ev6u g n) 7 = 0 := by
      simp only [delta6]
      rw [← hA 7 le_rfl, ← hA 8 (by norm_num), ← hA 9 (by norm_num), ← hA 10 (by norm_num),
        ← hA 11 (by norm_num), ← hA 12 (by norm_num), ← hA 13 (by norm_num)]
      rw [T.table2_eq m 7 hm1 hm2 le_rfl (by norm_num), T.table2_eq m 8 hm1 hm2 (by norm_num) (by norm_num),
        T.table2_eq m 9 hm1 hm2 (by norm_num) (by norm_num),
        T.table2_eq m 10 hm1 hm2 (by norm_num) (by norm_num),
        T.table2_eq m 11 hm1 hm2 (by norm_num) (by norm_num),
        T.table2_eq m 12 hm1 hm2 (by norm_num) (by norm_num),
        T.table2_eq m 13 hm1 hm2 (by norm_num) le_rfl]
      interval_cases m <;> norm_num [table2, table2L]
    linarith
  refine ⟨∑ k ∈ range 7, |g k|, fun n hn => ?_⟩
  rw [hA n hn]
  exact (le_abs_self _).trans (abs_ev6u_le g hg6 n (by norm_cast; omega))

/-- Coefficient form of the high-region remainder polynomial. -/
lemma R_high_poly (H : GuptaInputs) (a b : ℕ) (hab : a + b = 8) (ha : 1 ≤ a) (hle : a ≤ b) :
    ∃ c : ℕ → ℕ → ℚ, ∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (R a b m n : ℚ) = ev6 c m n := by
  obtain ⟨cN, hN⟩ := H.N_high a b hab ha hle
  refine ⟨fun i j => cN i j - 2 * (if a = b then 2 else 0) * (if i = 0 then binc j else 0) -
    2 * (if a = b then 2 else 0) * (if j = 0 then binc i else 0), fun m n hm hn => ?_⟩
  rw [R_eval a b m n hab, hN m n hm hn, choose_six m hm, choose_six n hn]
  simp only [ev6, ev6u, sum_range_succ, sum_range_zero, binc, List.getD_cons_zero,
    List.getD_cons_succ]
  by_cases h : a = b <;> simp only [h, if_true, if_false] <;> norm_num <;> ring

lemma R_row_poly (H : GuptaInputs) (a b m : ℕ) (hab : a + b = 8) (ha : 1 ≤ a) (hle : a ≤ b)
    (hm : 2 ≤ m) : ∃ e : ℕ → ℚ, ∀ n : ℕ, 7 ≤ n → (R a b m n : ℚ) = ev6u e n := by
  obtain ⟨eN, hN⟩ := H.N_row a b m hab ha hle hm
  refine ⟨fun k => eN k - 2 * (if a = b then 2 else 0) * binc k -
    (if k = 0 then 2 * (if a = b then 2 else 0) * ((m - 2).choose 6 : ℚ) else 0), fun n hn => ?_⟩
  rw [R_eval a b m n hab, hN n hn, choose_six n hn]
  simp only [ev6u, sum_range_succ, sum_range_zero, binc, List.getD_cons_zero, List.getD_cons_succ]
  by_cases h : a = b <;> simp only [h, if_true, if_false] <;> norm_num <;> ring

lemma R_col_poly (H : GuptaInputs) (a b n : ℕ) (hab : a + b = 8) (ha : 1 ≤ a) (hle : a ≤ b)
    (hn : 2 ≤ n) : ∃ e : ℕ → ℚ, ∀ m : ℕ, 7 ≤ m → (R a b m n : ℚ) = ev6u e m := by
  obtain ⟨eN, hN⟩ := H.N_col a b n hab ha hle hn
  refine ⟨fun k => eN k - 2 * (if a = b then 2 else 0) * binc k -
    (if k = 0 then 2 * (if a = b then 2 else 0) * ((n - 2).choose 6 : ℚ) else 0), fun m hm => ?_⟩
  rw [R_eval a b m n hab, hN m hm, choose_six m hm]
  simp only [ev6u, sum_range_succ, sum_range_zero, binc, List.getD_cons_zero, List.getD_cons_succ]
  by_cases h : a = b <;> simp only [h, if_true, if_false] <;> norm_num <;> ring

/-- **Theorem 1.1 (degree-eight remainder bound)**, coefficient form. For every split `(a, b)`
with `a + b = 8` and `1 ≤ a ≤ b`:
1. on `m, n ≥ 7` the remainder `R_{(a,b)}` agrees with one polynomial of total degree `≤ 5`;
2. for each `m ∈ {2,…,6}`, `n ↦ R_{(a,b)}(m, n)` agrees on `n ≥ 7` with a polynomial of degree `≤ 5`;
3. the same with `m` and `n` interchanged.
(The finite square `2 ≤ m, n ≤ 6` consists of single points.) -/
theorem remainder_bound (H : GuptaInputs) (T : TransferTables) (a b : ℕ) (hab : a + b = 8)
    (ha : 1 ≤ a) (hle : a ≤ b) :
    (∃ c : ℕ → ℕ → ℚ, (∀ i j, 5 < i + j → c i j = 0) ∧
      ∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (R a b m n : ℚ) = ev6 c m n) ∧
    (∀ m, 2 ≤ m → m ≤ 6 → ∃ e : ℕ → ℚ, e 6 = 0 ∧ ∀ n : ℕ, 7 ≤ n → (R a b m n : ℚ) = ev6u e n) ∧
    (∀ n, 2 ≤ n → n ≤ 6 → ∃ e : ℕ → ℚ, e 6 = 0 ∧ ∀ m : ℕ, 7 ≤ m → (R a b m n : ℚ) = ev6u e m) := by
  refine ⟨?_, ?_, ?_⟩
  · -- high region: positivity and the degree-5 aggregate (equation (12))
    obtain ⟨c, hc⟩ := R_high_poly H a b hab ha hle
    set S := ∑ i ∈ range 7, ∑ j ∈ range 7, |a8c i j|
    have hlow := bivariate_low_degree c S 7 (by
      intro m n hm hn
      rw [← hc m n hm hn]
      have hRA := R_le_A8 H a b m n hab ha hle (by omega) (by omega)
      have h1 : (0 : ℚ) ≤ R a b m n := by exact_mod_cast hRA.1
      have h2 : (R a b m n : ℚ) ≤ A8 m n := by exact_mod_cast hRA.2
      rw [abs_of_nonneg h1]
      calc (R a b m n : ℚ) ≤ A8 m n := h2
        _ = ev6 a8c m n := A8_eq H T m n hm hn
        _ ≤ |ev6 a8c m n| := le_abs_self _
        _ ≤ S * ((m : ℚ) + n) ^ 5 :=
          abs_ev6_le a8c a8c_low m n (by norm_cast; omega) (by norm_cast; omega))
    refine ⟨fun i j => if i + j ≤ 5 then c i j else 0, fun i j h => by simp [show ¬ i + j ≤ 5 by omega],
      fun m n hm hn => ?_⟩
    rw [hc m n hm hn]
    apply ev6_congr
    intro i j hi hj
    split_ifs with h
    · rfl
    · exact hlow i j hi hj (by omega)
  · -- boundary rows (equation (13))
    intro m hm1 hm2
    obtain ⟨e, he⟩ := R_row_poly H a b m hab ha hle hm1
    obtain ⟨B, hB⟩ := A8_row_bound H T m hm1 hm2
    refine ⟨e, univariate_low_degree e B 7 (fun n hn => ?_), he⟩
    rw [← he n hn]
    have hRA := R_le_A8 H a b m n hab ha hle hm1 (by omega)
    have h1 : (0 : ℚ) ≤ R a b m n := by exact_mod_cast hRA.1
    have h2 : (R a b m n : ℚ) ≤ A8 m n := by exact_mod_cast hRA.2
    rw [abs_of_nonneg h1]
    exact h2.trans (hB n hn)
  · -- boundary columns, by the transposition symmetry of `A₈`
    intro n hn1 hn2
    obtain ⟨e, he⟩ := R_col_poly H a b n hab ha hle hn1
    obtain ⟨B, hB⟩ := A8_row_bound H T n hn1 hn2
    refine ⟨e, univariate_low_degree e B 7 (fun m hm => ?_), he⟩
    rw [← he m hm]
    have hRA := R_le_A8 H a b m n hab ha hle (by omega) hn1
    have h1 : (0 : ℚ) ≤ R a b m n := by exact_mod_cast hRA.1
    have h2 : (R a b m n : ℚ) ≤ A8 m n := by exact_mod_cast hRA.2
    have hsym : A8 m n = A8 n m := by unfold A8 E8; rw [Ecount_comm]; ring
    rw [abs_of_nonneg h1]
    calc (R a b m n : ℚ) ≤ A8 m n := h2
      _ = A8 n m := by rw [hsym]
      _ ≤ B * (m : ℚ) ^ 5 := hB m hm

/-! ### Statements with Mathlib polynomials -/

lemma mvPoly_of_coeffs (c : ℕ → ℕ → ℚ) (hc : ∀ i j, 5 < i + j → c i j = 0) :
    ∃ P : MvPolynomial (Fin 2) ℚ, P.totalDegree ≤ 5 ∧
      ∀ x y : ℚ, MvPolynomial.eval ![x, y] P = ev6 c x y := by
  classical
  refine ⟨∑ i ∈ range 7, ∑ j ∈ range 7,
    MvPolynomial.C (c i j) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun j _ => ?_)
    by_cases h : 5 < i + j
    · rw [hc i j h]; simp
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow,
        MvPolynomial.totalDegree_X_pow]
      omega
  · intro x y
    simp [ev6, MvPolynomial.eval_X]

lemma poly_of_coeffs (e : ℕ → ℚ) (he : e 6 = 0) :
    ∃ p : Polynomial ℚ, p.natDegree ≤ 5 ∧ ∀ x : ℚ, p.eval x = ev6u e x := by
  refine ⟨∑ k ∈ range 6, Polynomial.C (e k) * Polynomial.X ^ k, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk; rw [mem_range] at hk
    exact (Polynomial.natDegree_C_mul_X_pow_le (e k) k).trans (by omega)
  · intro x
    simp [Polynomial.eval_finset_sum, ev6u, sum_range_succ, he]

/-- **Theorem 1.1 (the degree-eight instance of Gupta's Conjecture 7.2).** Assume Gupta's quoted
results and the paper's Theorem 3.1 (`GuptaInputs`) and the exact transfer counts of Tables 1 and 2
(`TransferTables`).  Then for every split `(a, b)` with `a + b = 8`, `1 ≤ a ≤ b`, the remainder
`R_{(a,b)}` is piecewise polynomial on `m, n ≥ 2` with every piece of total degree at most `5`:
it agrees with one polynomial of total degree `≤ 5` on `m, n ≥ 7`, with a polynomial of degree
`≤ 5` in `n` on each boundary row `m ∈ {2,…,6}`, `n ≥ 7`, and with a polynomial of degree `≤ 5`
in `m` on each boundary column `n ∈ {2,…,6}`, `m ≥ 7`; the remaining square `2 ≤ m, n ≤ 6`
consists of finitely many points. -/
theorem degree_eight_remainder_bound (H : GuptaInputs) (T : TransferTables) (a b : ℕ)
    (hab : a + b = 8) (ha : 1 ≤ a) (hle : a ≤ b) :
    (∃ P : MvPolynomial (Fin 2) ℚ, P.totalDegree ≤ 5 ∧
      ∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (R a b m n : ℚ) = MvPolynomial.eval ![(m : ℚ), n] P) ∧
    (∀ m, 2 ≤ m → m ≤ 6 → ∃ p : Polynomial ℚ, p.natDegree ≤ 5 ∧
      ∀ n : ℕ, 7 ≤ n → (R a b m n : ℚ) = p.eval (n : ℚ)) ∧
    (∀ n, 2 ≤ n → n ≤ 6 → ∃ p : Polynomial ℚ, p.natDegree ≤ 5 ∧
      ∀ m : ℕ, 7 ≤ m → (R a b m n : ℚ) = p.eval (m : ℚ)) := by
  obtain ⟨⟨c, hc0, hc⟩, hrow, hcol⟩ := remainder_bound H T a b hab ha hle
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨P, hP, hPe⟩ := mvPoly_of_coeffs c hc0
    exact ⟨P, hP, fun m n hm hn => by rw [hPe, hc m n hm hn]⟩
  · intro m hm1 hm2
    obtain ⟨e, he6, he⟩ := hrow m hm1 hm2
    obtain ⟨p, hp, hpe⟩ := poly_of_coeffs e he6
    exact ⟨p, hp, fun n hn => by rw [hpe, he n hn]⟩
  · intro n hn1 hn2
    obtain ⟨e, he6, he⟩ := hcol n hn1 hn2
    obtain ⟨p, hp, hpe⟩ := poly_of_coeffs e he6
    exact ⟨p, hp, fun m hm => by rw [hpe, he m hm]⟩

/-- **Propositions 6.1 and 7.1.** On `m, n ≥ 7`, `E₈ = p̂₈`, and the aggregate remainder `A₈`
agrees with the explicit polynomial `∑ a8c i j mⁱ nʲ` of Appendix A, which has total degree exactly
`5` (all coefficients of total degree `> 5` vanish and the coefficient of `m⁵` is `2/15`). -/
theorem aggregate_degree_five (H : GuptaInputs) (T : TransferTables) :
    (∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (E8 m n : ℚ) = p8hat m n) ∧
    (∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (A8 m n : ℚ) = ev6 a8c m n) ∧
    (∀ i j, 5 < i + j → a8c i j = 0) ∧ a8c 5 0 = 2 / 15 ∧
    ∃ P : MvPolynomial (Fin 2) ℚ, P.totalDegree ≤ 5 ∧
      ∀ m n : ℕ, 7 ≤ m → 7 ≤ n → (A8 m n : ℚ) = MvPolynomial.eval ![(m : ℚ), n] P := by
  refine ⟨E8_eq_p8hat H T, A8_eq H T, a8c_low, by norm_num [a8c, a8L], ?_⟩
  obtain ⟨P, hP, hPe⟩ := mvPoly_of_coeffs a8c a8c_low
  exact ⟨P, hP, fun m n hm hn => by rw [hPe, A8_eq H T m n hm hn]⟩

end Miura8
