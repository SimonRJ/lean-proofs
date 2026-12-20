module

public import SchurCone.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Multiset

@[expose] public section

/-!
# Interval degeneration and endpoint lemmas (Anderson §3–§4)

Algebraic formalisation of Anderson's Lemma 3.1 and Lemmas 4.1–4.3.
Pairs are encoded as `(top, bottom) : ℕ × ℕ` with singletons separate;
adapter lemmas to the `Factor` encoding are in `SchurCone/Endpoints.lean`.

Key idea: work in `ℝ[δ]⟦t⟧ = PowerSeries (MvPolynomial ℕ ℝ)`.
Ratios `r_k = 2^(max(x-k,0) - max(k-(y+1),0))`, `G(k) = ∏_{j≤k} r_j`,
perturbation `V(k) = ∏_{j∈[x,y+1], j≤k} (1 - tδ_j)⁻¹`, specialisation
`ψ(h_k) = G(k) V(k)`.  Inside pairs contribute exactly
`t · (positive constant) · (δ_b - δ_{a+1})` to first order; outside
pairs and singletons have positive constant term.  Coefficient
extraction in `t` gives Lemma 3.1 with no analysis.
-/

namespace SchurCone
namespace Interval

open PowerSeries Finset Multiset

/-! ## 1. The sequences `r` and `G` -/

/-- Exponent of the ratio sequence: `x - k` left of `T = [x, y+1]`,
`0` on `T`, `-(k - (y+1))` right of `T`. -/
def eexp (x y k : ℕ) : ℤ := max ((x : ℤ) - k) 0 - max ((k : ℤ) - (y + 1)) 0

/-- Ratio `r_k = G(k) / G(k-1) = 2 ^ e(k)`. -/
noncomputable def ratio (x y k : ℕ) : ℝ := (2 : ℝ) ^ (eexp x y k)

lemma ratio_pos (x y k : ℕ) : 0 < ratio x y k := by
  unfold ratio; positivity

/-- `e` is antitone, and `e b = e (a+1)` (for `b ≤ a`) iff `[b, a] ⊆ [x, y]`. -/
lemma eexp_le_eexp {x y b a : ℕ} (hba : b ≤ a) : eexp x y (a + 1) ≤ eexp x y b := by
  unfold eexp
  have h1 : max ((x : ℤ) - (a + 1)) 0 ≤ max ((x : ℤ) - b) 0 := by
    apply max_le_max _ le_rfl; omega
  have h2 : max ((b : ℤ) - (y + 1)) 0 ≤ max (((a + 1 : ℕ) : ℤ) - (y + 1)) 0 := by
    apply max_le_max _ le_rfl; push_cast; omega
  omega

lemma eexp_eq_iff {x y b a : ℕ} (hba : b ≤ a) :
    eexp x y (a + 1) = eexp x y b ↔ x ≤ b ∧ a ≤ y := by
  unfold eexp
  constructor
  · intro h
    constructor
    · by_contra hb
      rw [not_le] at hb
      -- then max (x - b) 0 = x - b > 0 > ... contradiction via omega with max facts
      have h1 : max ((x : ℤ) - b) 0 = (x : ℤ) - b := max_eq_left (by omega)
      have h2 : max ((x : ℤ) - (a + 1)) 0 < (x : ℤ) - b := by
        apply max_lt <;> omega
      have h3 : max ((b : ℤ) - (y + 1)) 0 ≤ max (((a + 1 : ℕ) : ℤ) - (y + 1)) 0 := by
        apply max_le_max _ le_rfl; push_cast; omega
      omega
    · by_contra ha
      rw [not_le] at ha
      have h1 : max (((a + 1 : ℕ) : ℤ) - (y + 1)) 0 = (a : ℤ) - y := by
        rw [max_eq_left (by push_cast; omega)]; push_cast; ring
      have h2 : max ((b : ℤ) - (y + 1)) 0 < (a : ℤ) - y := by
        apply max_lt <;> omega
      have h3 : max ((x : ℤ) - (a + 1)) 0 ≤ max ((x : ℤ) - b) 0 := by
        apply max_le_max _ le_rfl; omega
      omega
  · rintro ⟨hb, ha⟩
    have h1 : max ((x : ℤ) - (a + 1)) 0 = 0 := max_eq_right (by omega)
    have h2 : max ((x : ℤ) - b) 0 = 0 := max_eq_right (by omega)
    have h3 : max (((a + 1 : ℕ) : ℤ) - (y + 1)) 0 = 0 := by
      apply max_eq_right; push_cast; omega
    have h4 : max ((b : ℤ) - (y + 1)) 0 = 0 := max_eq_right (by omega)
    omega

lemma ratio_le {x y b a : ℕ} (hba : b ≤ a) : ratio x y (a + 1) ≤ ratio x y b := by
  unfold ratio
  exact zpow_le_zpow_right₀ (by norm_num) (eexp_le_eexp hba)

lemma ratio_eq_iff {x y b a : ℕ} (hba : b ≤ a) :
    ratio x y (a + 1) = ratio x y b ↔ x ≤ b ∧ a ≤ y := by
  constructor
  · intro h
    by_contra hcon
    have hlt : ratio x y (a + 1) < ratio x y b := by
      unfold ratio
      apply zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2)
      exact lt_of_le_of_ne (eexp_le_eexp hba)
        (fun he => hcon ((eexp_eq_iff hba).mp he))
    rw [h] at hlt; exact lt_irrefl _ hlt
  · intro h
    unfold ratio
    rw [(eexp_eq_iff hba).mpr h]

lemma ratio_lt_iff {x y b a : ℕ} (hba : b ≤ a) :
    ratio x y (a + 1) < ratio x y b ↔ ¬ (x ≤ b ∧ a ≤ y) := by
  constructor
  · intro h hcon
    have := (ratio_eq_iff hba).mpr hcon
    rw [this] at h; exact lt_irrefl _ h
  · intro h
    exact lt_of_le_of_ne (ratio_le hba)
      (fun he => h ((ratio_eq_iff hba).mp he))

/-- `G(k) = ∏_{j=1}^k r_j`, so `G(0) = 1` and `G(k) = G(k-1) * r_k`. -/
noncomputable def G (x y k : ℕ) : ℝ := ∏ j ∈ Finset.Icc 1 k, ratio x y j

lemma G_zero (x y : ℕ) : G x y 0 = 1 := by simp [G]

lemma G_pos (x y k : ℕ) : 0 < G x y k := by
  unfold G
  exact Finset.prod_pos fun j _ => ratio_pos x y j

lemma G_succ (x y k : ℕ) : G x y (k + 1) = G x y k * ratio x y (k + 1) := by
  unfold G
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]

lemma G_eq_G_pred_mul {x y b : ℕ} (hb : 1 ≤ b) :
    G x y b = G x y (b - 1) * ratio x y b := by
  conv_lhs => rw [← Nat.sub_add_cancel hb]
  rw [G_succ, Nat.sub_add_cancel hb]

/-- The key factorisation: `G(a)G(b) - G(a+1)G(b-1) = G(a)G(b-1)(r_b - r_{a+1})`. -/
lemma G_diff {x y a b : ℕ} (hb : 1 ≤ b) :
    G x y a * G x y b - G x y (a + 1) * G x y (b - 1)
      = G x y a * G x y (b - 1) * (ratio x y b - ratio x y (a + 1)) := by
  rw [G_succ, G_eq_G_pred_mul hb]; ring

lemma G_diff_eq_zero_iff {x y a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    G x y a * G x y b - G x y (a + 1) * G x y (b - 1) = 0 ↔ x ≤ b ∧ a ≤ y := by
  rw [G_diff hb]
  have hpos : G x y a * G x y (b - 1) ≠ 0 :=
    ne_of_gt (mul_pos (G_pos _ _ _) (G_pos _ _ _))
  rw [mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hpos
    · exact (ratio_eq_iff hba).mp h.symm
  · intro h
    exact Or.inr ((ratio_eq_iff hba).mpr h).symm

lemma G_diff_pos_iff {x y a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    0 < G x y a * G x y b - G x y (a + 1) * G x y (b - 1) ↔ ¬ (x ≤ b ∧ a ≤ y) := by
  rw [G_diff hb]
  constructor
  · intro h
    by_contra hcon
    have : ratio x y b - ratio x y (a + 1) = 0 := by
      rw [sub_eq_zero]; exact ((ratio_eq_iff hba).mpr hcon).symm
    rw [this, mul_zero] at h; exact lt_irrefl 0 h
  · intro h
    apply mul_pos (mul_pos (G_pos _ _ _) (G_pos _ _ _))
    rw [sub_pos]; exact (ratio_lt_iff hba).mpr h


/-! ## 2. The perturbation `V` and the specialisation `ψ` -/

/-- Coefficient ring `ℝ[δ]`, `δ_j = MvPolynomial.X j` (all `j : ℕ`;
only `j ∈ [x, y+1]` occur).  Using `ℕ`-indexed variables avoids subtype
coercions in the endpoint lemmas. -/
abbrev Delta := MvPolynomial ℕ ℝ

/-- Target ring `ℝ[δ]⟦t⟧`, `t = PowerSeries.X`. -/
abbrev PS := PowerSeries Delta

/-- The unit `(1 - t δ_j)⁻¹ ∈ ℝ[δ]⟦t⟧`. -/
noncomputable def wfac (j : ℕ) : PS :=
  PowerSeries.invOfUnit (1 - X * C (MvPolynomial.X j)) 1

lemma constantCoeff_wfac (j : ℕ) : constantCoeff (wfac j) = 1 := by
  simp [wfac]

lemma one_sub_mul_wfac (j : ℕ) :
    (1 - X * C (MvPolynomial.X j)) * wfac j = 1 := by
  unfold wfac
  rw [PowerSeries.mul_invOfUnit]
  simp

/-- `V(k) = ∏_{j ∈ [x, y+1], j ≤ k} (1 - t δ_j)⁻¹`.
Only three properties are used: `V(0) = 1`, `constantCoeff (V k) = 1`,
and `V(k-1) = (1 - t δ_k) V(k)` for `k ∈ [x, y+1]`. -/
noncomputable def V (x y k : ℕ) : PS :=
  ∏ j ∈ (Finset.Icc x (y + 1)).filter (· ≤ k), wfac j

lemma constantCoeff_V (x y k : ℕ) : constantCoeff (V x y k) = 1 := by
  unfold V
  rw [map_prod]
  simp [constantCoeff_wfac]

lemma V_zero {x y : ℕ} (hx : 1 ≤ x) : V x y 0 = 1 := by
  unfold V
  rw [Finset.filter_false_of_mem (fun j hj => by
    simp only [Finset.mem_Icc] at hj; omega)]
  simp

lemma V_eq_V_pred_mul {x y k : ℕ} (hk1 : 1 ≤ k) (hkx : x ≤ k) (hky : k ≤ y + 1) :
    V x y k = V x y (k - 1) * wfac k := by
  unfold V
  have hset : (Finset.Icc x (y + 1)).filter (· ≤ k)
      = insert k ((Finset.Icc x (y + 1)).filter (· ≤ k - 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.prod_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega), mul_comm]

lemma one_sub_mul_V {x y k : ℕ} (hk1 : 1 ≤ k) (hkx : x ≤ k) (hky : k ≤ y + 1) :
    (1 - X * C (MvPolynomial.X k)) * V x y k = V x y (k - 1) := by
  rw [V_eq_V_pred_mul hk1 hkx hky]
  calc (1 - X * C (MvPolynomial.X k)) * (V x y (k - 1) * wfac k)
      = V x y (k - 1) * ((1 - X * C (MvPolynomial.X k)) * wfac k) := by ring
    _ = V x y (k - 1) := by rw [one_sub_mul_wfac, mul_one]

/-- The specialisation `ψ : ℝ[h_1, h_2, …] → ℝ[δ]⟦t⟧`, `h_k ↦ G(k) V(k)`. -/
noncomputable def psi (x y : ℕ) : MvPolynomial ℕ ℝ →+* PS :=
  MvPolynomial.eval₂Hom (PowerSeries.C.comp MvPolynomial.C)
    (fun k => C (MvPolynomial.C (G x y k)) * V x y k)

lemma psi_C (x y : ℕ) (r : ℝ) :
    psi x y (MvPolynomial.C r) = C (MvPolynomial.C r) := by
  simp [psi]

lemma psi_X (x y k : ℕ) :
    psi x y (MvPolynomial.X k) = C (MvPolynomial.C (G x y k)) * V x y k := by
  simp [psi]

/-- `h_k` in the source ring, with `h_0 = 1`. -/
noncomputable def h (k : ℕ) : MvPolynomial ℕ ℝ :=
  if k = 0 then 1 else MvPolynomial.X k

lemma psi_h {x y : ℕ} (hx : 1 ≤ x) (k : ℕ) :
    psi x y (h k) = C (MvPolynomial.C (G x y k)) * V x y k := by
  by_cases hk : k = 0
  · subst hk; simp [h, G_zero, V_zero hx]
  · simp [h, hk, psi_X]

/-- Jacobi–Trudi factor `s_(a,b) = h_a h_b - h_{a+1} h_{b-1}`. -/
noncomputable def sPair (a b : ℕ) : MvPolynomial ℕ ℝ :=
  h a * h b - h (a + 1) * h (b - 1)

lemma psi_sPair {x y : ℕ} (hx : 1 ≤ x) (a b : ℕ) :
    psi x y (sPair a b)
      = C (MvPolynomial.C (G x y a * G x y b)) * (V x y a * V x y b)
        - C (MvPolynomial.C (G x y (a + 1) * G x y (b - 1)))
            * (V x y (a + 1) * V x y (b - 1)) := by
  unfold sPair
  rw [map_sub, map_mul, map_mul, psi_h hx a, psi_h hx b,
    psi_h hx (a + 1), psi_h hx (b - 1)]
  have hC : ∀ u v : ℝ, (C (MvPolynomial.C u) : PS) * C (MvPolynomial.C v)
      = C (MvPolynomial.C (u * v)) := by
    intro u v; rw [← map_mul, ← map_mul]
  linear_combination (V x y a * V x y b) * hC (G x y a) (G x y b)
    - (V x y (a + 1) * V x y (b - 1)) * hC (G x y (a + 1)) (G x y (b - 1))

/-! ## 3. Blocks, interval counts, `P_B`, `K_B` -/

/-- A pair `(a, b)` lies inside `I = [x, y]` if `x ≤ b ≤ a ≤ y`. -/
def inside (x y : ℕ) (p : ℕ × ℕ) : Prop := x ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ y

instance (x y : ℕ) (p : ℕ × ℕ) : Decidable (inside x y p) := by
  unfold inside; infer_instance

/-- `s_B` for a block `B` given by its pair multiset and singleton multiset. -/
noncomputable def sBlock (pairs : Multiset (ℕ × ℕ)) (singles : Multiset ℕ) :
    MvPolynomial ℕ ℝ :=
  (pairs.map fun p => sPair p.1 p.2).prod * (singles.map h).prod

/-- `n_I(B)`: number of pairs of `B` inside `I = [x, y]`. -/
def nI (x y : ℕ) (pairs : Multiset (ℕ × ℕ)) : ℕ :=
  (pairs.filter (inside x y)).card

/-- `P_B(δ) = ∏_{(a,b) ∈ B_I} (δ_b - δ_{a+1})`. -/
noncomputable def Ppoly (x y : ℕ) (pairs : Multiset (ℕ × ℕ)) : Delta :=
  ((pairs.filter (inside x y)).map
    fun p => MvPolynomial.X p.2 - MvPolynomial.X (p.1 + 1)).prod

/-- The positive constant contributed by one pair: `G(a)G(b)` if inside,
else `G(a)G(b) - G(a+1)G(b-1) > 0`. -/
noncomputable def kPair (x y : ℕ) (p : ℕ × ℕ) : ℝ :=
  if inside x y p then G x y p.1 * G x y p.2
  else G x y p.1 * G x y p.2 - G x y (p.1 + 1) * G x y (p.2 - 1)

/-- `K_B > 0` from Lemma 3.1. -/
noncomputable def Kconst (x y : ℕ) (pairs : Multiset (ℕ × ℕ))
    (singles : Multiset ℕ) : ℝ :=
  (pairs.map (kPair x y)).prod * (singles.map (G x y)).prod

lemma Kconst_pos {x y : ℕ} {pairs : Multiset (ℕ × ℕ)} {singles : Multiset ℕ}
    (hp : ∀ p ∈ pairs, 1 ≤ p.2 ∧ p.2 ≤ p.1) :
    0 < Kconst x y pairs singles := by
  unfold Kconst
  apply mul_pos
  · apply Multiset.prod_pos
    intro r hr
    obtain ⟨p, hp', rfl⟩ := Multiset.mem_map.mp hr
    unfold kPair
    split_ifs with hin
    · exact mul_pos (G_pos _ _ _) (G_pos _ _ _)
    · have hpp := hp p hp'
      rw [G_diff_pos_iff hpp.1 hpp.2]
      intro hcon
      exact hin ⟨hcon.1, hpp.2, hcon.2⟩
  · apply Multiset.prod_pos
    intro r hr
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hr
    exact G_pos _ _ _

/-- Exponent of `t` contributed by one pair. -/
def eps (x y : ℕ) (p : ℕ × ℕ) : ℕ := if inside x y p then 1 else 0

/-- The cofactor `g` with `ψ(s_(a,b)) = t ^ (eps) * g`. -/
noncomputable def gPair (x y : ℕ) (p : ℕ × ℕ) : PS :=
  if inside x y p then
    C (MvPolynomial.C (G x y p.1 * G x y p.2)) * V x y (p.1 + 1) * V x y p.2
      * C (MvPolynomial.X p.2 - MvPolynomial.X (p.1 + 1))
  else psi x y (sPair p.1 p.2)

/-- Factorisation of one pair factor.  This is equation (6)–(7) of the
manuscript for a single pair, with no analysis. -/
lemma psi_sPair_factor {x y : ℕ} (hx : 1 ≤ x) {p : ℕ × ℕ}
    (hp : 1 ≤ p.2 ∧ p.2 ≤ p.1) :
    psi x y (sPair p.1 p.2) = X ^ (eps x y p) * gPair x y p
    ∧ constantCoeff (gPair x y p)
        = MvPolynomial.C (kPair x y p)
          * (if inside x y p
             then MvPolynomial.X p.2 - MvPolynomial.X (p.1 + 1) else 1) := by
  by_cases hin : inside x y p
  · have hin' := hin
    obtain ⟨hxb, hba, hay⟩ := hin
    have hG : G x y p.1 * G x y p.2 = G x y (p.1 + 1) * G x y (p.2 - 1) := by
      have := (G_diff_eq_zero_iff (a := p.1) (b := p.2) hp.1 hp.2).mpr ⟨hxb, hay⟩
      exact sub_eq_zero.mp this
    have hVa : V x y p.1
        = (1 - X * C (MvPolynomial.X (p.1 + 1))) * V x y (p.1 + 1) := by
      have := one_sub_mul_V (x := x) (y := y) (k := p.1 + 1)
        (by omega) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at this
      exact this.symm
    have hVb : V x y (p.2 - 1)
        = (1 - X * C (MvPolynomial.X p.2)) * V x y p.2 :=
      (one_sub_mul_V (x := x) (y := y) (k := p.2) hp.1 hxb (by omega)).symm
    constructor
    · simp only [eps, gPair, ite_eq_left hin', pow_one]
      rw [psi_sPair hx, ← hG, hVa, hVb]
      simp only [map_sub]
      ring
    · simp [gPair, kPair, hin', map_mul, constantCoeff_V]
  · constructor
    · simp [eps, gPair, hin]
    · simp only [gPair, kPair, ite_eq_right hin, mul_one]
      rw [psi_sPair hx]
      simp [map_sub, map_mul, constantCoeff_V]

/-! ## 4. Coefficient extraction for a whole block -/

lemma prod_X_pow_mul {ι : Type*} (s : Multiset ι) (ε : ι → ℕ) (g : ι → PS) :
    (s.map fun i => X ^ (ε i) * g i).prod
      = X ^ ((s.map ε).sum) * (s.map g).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      rw [ih, pow_add]
      ring

lemma sum_eps (x y : ℕ) (pairs : Multiset (ℕ × ℕ)) :
    (pairs.map (eps x y)).sum = nI x y pairs := by
  unfold eps nI
  induction pairs using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      by_cases ha : inside x y a <;> simp [ha, ih, add_comm]

lemma prod_map_ite_one {ι : Type*} (s : Multiset ι) (q : ι → Prop)
    [DecidablePred q] (f : ι → Delta) :
    (s.map fun i => if q i then f i else 1).prod
      = ((s.filter q).map f).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => by_cases ha : q a <;> simp [ha, ih]

/-- `ψ(s_B) = t ^ (n_I B) * g_B` with `constantCoeff g_B = K_B • P_B`.
This is equation (7) of the manuscript, exact in `ℝ[δ]⟦t⟧`. -/
lemma psi_sBlock_eq {x y : ℕ} (hx : 1 ≤ x)
    {pairs : Multiset (ℕ × ℕ)} {singles : Multiset ℕ}
    (hp : ∀ p ∈ pairs, 1 ≤ p.2 ∧ p.2 ≤ p.1) :
    ∃ g : PS, psi x y (sBlock pairs singles) = X ^ (nI x y pairs) * g
      ∧ constantCoeff g
          = MvPolynomial.C (Kconst x y pairs singles) * Ppoly x y pairs := by
  refine ⟨(pairs.map (gPair x y)).prod
    * (singles.map fun c => C (MvPolynomial.C (G x y c)) * V x y c).prod, ?_, ?_⟩
  · unfold sBlock
    rw [map_mul, map_multiset_prod, map_multiset_prod]
    have h1 : (pairs.map (fun p => sPair p.1 p.2)).map (psi x y)
        = pairs.map (fun p => X ^ (eps x y p) * gPair x y p) := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro p hp'
      exact (psi_sPair_factor hx (hp p hp')).1
    have h2 : (singles.map h).map (psi x y)
        = singles.map (fun c => X ^ (0 : ℕ)
            * (C (MvPolynomial.C (G x y c)) * V x y c)) := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro c _
      simp [psi_h hx]
    rw [h1, h2, prod_X_pow_mul, prod_X_pow_mul, sum_eps]
    simp
    ring
  · rw [map_mul, map_multiset_prod, map_multiset_prod]
    have h1 : (pairs.map (gPair x y)).map constantCoeff
        = pairs.map (fun p => MvPolynomial.C (kPair x y p)
            * (if inside x y p
               then MvPolynomial.X p.2 - MvPolynomial.X (p.1 + 1) else 1)) := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro p hp'
      exact (psi_sPair_factor hx (hp p hp')).2
    have h2 : (singles.map fun c => C (MvPolynomial.C (G x y c)) * V x y c).map
          constantCoeff
        = singles.map (fun c => MvPolynomial.C (G x y c)) := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro c _
      simp [map_mul, constantCoeff_V]
    rw [h1, h2, Multiset.prod_map_mul, prod_map_ite_one]
    have h3 : (pairs.map fun p => (MvPolynomial.C (kPair x y p) : Delta)).prod
        = MvPolynomial.C ((pairs.map (kPair x y)).prod) := by
      have hmap : pairs.map (fun p => (MvPolynomial.C (kPair x y p) : Delta))
          = (pairs.map (kPair x y)).map MvPolynomial.C := by
        rw [Multiset.map_map]; rfl
      rw [hmap, ← map_multiset_prod]
    have h4 : (singles.map fun c => (MvPolynomial.C (G x y c) : Delta)).prod
        = MvPolynomial.C ((singles.map (G x y)).prod) := by
      have hmap : singles.map (fun c => (MvPolynomial.C (G x y c) : Delta))
          = (singles.map (G x y)).map MvPolynomial.C := by
        rw [Multiset.map_map]; rfl
      rw [hmap, ← map_multiset_prod]
    rw [h3, h4]
    unfold Kconst Ppoly
    linear_combination ((pairs.filter (inside x y)).map
        fun p => MvPolynomial.X p.2 - MvPolynomial.X (p.1 + 1)).prod
      * (map_mul (MvPolynomial.C (σ := ℕ)) ((pairs.map (kPair x y)).prod)
          ((singles.map (G x y)).prod)).symm

lemma coeff_psi_sBlock_lt {x y : ℕ} (hx : 1 ≤ x)
    {pairs : Multiset (ℕ × ℕ)} {singles : Multiset ℕ}
    (hp : ∀ p ∈ pairs, 1 ≤ p.2 ∧ p.2 ≤ p.1) {n : ℕ}
    (hn : n < nI x y pairs) :
    coeff n (psi x y (sBlock pairs singles)) = 0 := by
  obtain ⟨g, hg, _⟩ := psi_sBlock_eq hx hp
  rw [hg, coeff_X_pow_mul']
  simp [show ¬ nI x y pairs ≤ n by omega]

lemma coeff_psi_sBlock_self {x y : ℕ} (hx : 1 ≤ x)
    {pairs : Multiset (ℕ × ℕ)} {singles : Multiset ℕ}
    (hp : ∀ p ∈ pairs, 1 ≤ p.2 ∧ p.2 ≤ p.1) :
    coeff (nI x y pairs) (psi x y (sBlock pairs singles))
      = MvPolynomial.C (Kconst x y pairs singles) * Ppoly x y pairs := by
  obtain ⟨g, hg, hg2⟩ := psi_sBlock_eq hx hp
  rw [hg]
  have h := coeff_X_pow_mul (R := Delta) g (nI x y pairs) 0
  simpa [coeff_zero_eq_constantCoeff_apply, hg2] using h

/-- Evaluating `P_B` at the strictly decreasing point `δ_j = -j` gives a
positive number (each factor is `a + 1 - b ≥ 1`). -/
lemma eval_Ppoly_pos {x y : ℕ} {pairs : Multiset (ℕ × ℕ)}
    (hp : ∀ p ∈ pairs, 1 ≤ p.2 ∧ p.2 ≤ p.1) :
    0 < MvPolynomial.eval (fun j : ℕ => -(j : ℝ)) (Ppoly x y pairs) := by
  unfold Ppoly
  rw [map_multiset_prod]
  apply Multiset.prod_pos
  intro z hz
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hz
  obtain ⟨p, hp', rfl⟩ := Multiset.mem_map.mp hq
  obtain ⟨hp'', -⟩ := Multiset.mem_filter.mp hp'
  have hpp := hp p hp''
  simp only [map_sub, MvPolynomial.eval_X]
  have hle : (p.2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hpp.2
  push_cast
  linarith

/-! ## 5. Lemma 3.1 (interval degeneration) -/

/-- Anderson manuscript Lemma 3.1.  `A` is `(pairsA, singlesA)`, the
competitors are `(pairs i, singles i)`, `i ∈ S`, with positive
coefficients `c i`, and `s_A = Σ c_i s_{B_i}` in `ℝ[h_1, h_2, …]`.
No nestedness is assumed anywhere. -/
theorem interval_degeneration {ι : Type*} {x y : ℕ} (hx : 1 ≤ x)
    {pairsA : Multiset (ℕ × ℕ)} {singlesA : Multiset ℕ}
    (hpA : ∀ p ∈ pairsA, 1 ≤ p.2 ∧ p.2 ≤ p.1)
    {S : Finset ι} {pairs : ι → Multiset (ℕ × ℕ)}
    {singles : ι → Multiset ℕ} {c : ι → ℝ}
    (hS : S.Nonempty) (hc : ∀ i ∈ S, 0 < c i)
    (hp : ∀ i ∈ S, ∀ p ∈ pairs i, 1 ≤ p.2 ∧ p.2 ≤ p.1)
    (hdecomp : sBlock pairsA singlesA
      = ∑ i ∈ S, MvPolynomial.C (c i) * sBlock (pairs i) (singles i)) :
    (∀ i ∈ S, nI x y pairsA ≤ nI x y (pairs i))
    ∧ MvPolynomial.C (Kconst x y pairsA singlesA) * Ppoly x y pairsA
        = ∑ i ∈ S.filter (fun i => nI x y (pairs i) = nI x y pairsA),
            MvPolynomial.C (c i * Kconst x y (pairs i) (singles i))
              * Ppoly x y (pairs i) := by
  have hpsi := congrArg (psi x y) hdecomp
  rw [map_sum] at hpsi
  simp only [map_mul, psi_C] at hpsi
  have hcoeff : ∀ n : ℕ,
      coeff n (psi x y (sBlock pairsA singlesA))
        = ∑ i ∈ S, MvPolynomial.C (c i)
            * coeff n (psi x y (sBlock (pairs i) (singles i))) := by
    intro n
    rw [hpsi, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_C_mul]
  -- (4): the count inequality, via the minimal exponent and `δ_j = -j`.
  have hcount : ∀ i ∈ S, nI x y pairsA ≤ nI x y (pairs i) := by
    obtain ⟨i0, hi0, hmin⟩ :=
      Finset.exists_min_image S (fun i => nI x y (pairs i)) hS
    suffices h : nI x y pairsA ≤ nI x y (pairs i0) from
      fun i hi => le_trans h (hmin i hi)
    by_contra hlt
    rw [not_le] at hlt
    set r := nI x y (pairs i0) with hr
    have hLHS : coeff r (psi x y (sBlock pairsA singlesA)) = 0 :=
      coeff_psi_sBlock_lt hx hpA hlt
    rw [hcoeff r] at hLHS
    -- Only indices with `nI = r` contribute.
    have hsum : ∑ i ∈ S, MvPolynomial.C (c i)
          * coeff r (psi x y (sBlock (pairs i) (singles i)))
        = ∑ i ∈ S.filter (fun i => nI x y (pairs i) = r),
            MvPolynomial.C (c i)
              * (MvPolynomial.C (Kconst x y (pairs i) (singles i))
                  * Ppoly x y (pairs i)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hri : nI x y (pairs i) = r
      · rw [ite_eq_left hri, ← hri]
        exact congrArg _ (coeff_psi_sBlock_self hx (hp i hi))
      · rw [ite_eq_right hri]
        have hgt : r < nI x y (pairs i) :=
          lt_of_le_of_ne (hmin i hi) (Ne.symm hri)
        rw [coeff_psi_sBlock_lt hx (hp i hi) hgt, mul_zero]
    rw [hsum] at hLHS
    -- Evaluate at `δ_j = -j`: a nonempty sum of positives equals `0`.
    have heval := congrArg (MvPolynomial.eval (fun j : ℕ => -(j : ℝ))) hLHS
    rw [map_sum] at heval
    have hz : MvPolynomial.eval (fun j : ℕ => -(j : ℝ)) (0 : Delta) = 0 :=
      map_zero _
    rw [hz] at heval
    have hpos : 0 < ∑ i ∈ S.filter (fun i => nI x y (pairs i) = r),
        MvPolynomial.eval (fun j : ℕ => -(j : ℝ))
          (MvPolynomial.C (c i)
            * (MvPolynomial.C (Kconst x y (pairs i) (singles i))
                * Ppoly x y (pairs i))) := by
      apply Finset.sum_pos
      · intro i hi
        obtain ⟨hiS, -⟩ := Finset.mem_filter.mp hi
        simp only [map_mul, MvPolynomial.eval_C]
        exact mul_pos (hc i hiS)
          (mul_pos (Kconst_pos (hp i hiS)) (eval_Ppoly_pos (hp i hiS)))
      · exact ⟨i0, Finset.mem_filter.mpr ⟨hi0, rfl⟩⟩
    rw [heval] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hcount, ?_⟩
  -- (5): compare coefficients of `t ^ (nI A)`.
  have hLHS := coeff_psi_sBlock_self (x := x) (y := y) (pairs := pairsA) (singles := singlesA) hx hpA
  rw [hcoeff (nI x y pairsA)] at hLHS
  rw [← hLHS]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hmi : nI x y (pairs i) = nI x y pairsA
  · rw [ite_eq_left hmi, ← hmi, coeff_psi_sBlock_self (pairs := pairs i) (singles := singles i) hx (hp i hi),
      ← mul_assoc, ← map_mul]
  · rw [ite_eq_right hmi]
    have hgt : nI x y pairsA < nI x y (pairs i) :=
      lt_of_le_of_ne (hcount i hi) (Ne.symm hmi)
    rw [coeff_psi_sBlock_lt hx (hp i hi) hgt, mul_zero]



/-! ## 6. Lemma 4.2 via a general extremal-weight coefficient lemma

The manuscript's Lemma 4.2 is a special case of the following: in
`∏ i, (δ_{b_i} - δ_{a_i+1})`, expanding gives one monomial per subset
`S` (choose `δ_{b_i}` for `i ∈ S`, `-δ_{a_i+1}` otherwise).  Given a
weight `w : ℕ → ℤ` and a preferred choice `ch i ∈ {b_i, a_i+1}` of
strictly smaller weight than the other choice, the preferred monomial
is the unique minimum-weight term.  Hence any target monomial of
weight at most the minimum has coefficient `0` unless it is the
preferred monomial, in which case the coefficient is the sign.

Specialisations:
* `w k = k`, `ch i = b_i`: Lemma 4.2(1) (all-bottom monomial).
* `w k = -k`, `ch i = a_i + 1`: Lemma 4.2(2) (all-top monomial).
* `w k = -k` for `k ≤ c`, `w k = k` for `k > c`, with lower-block
  pairs preferring tops and upper-block pairs preferring bottoms:
  the mixed monomial `θ` of §5.2 of the manuscript.  This avoids a
  separate "disjoint variable sets" coefficient-factorisation lemma:
  apply the extremal lemma to the combined index type
  `Fin m₋ ⊕ Fin m₊` (or a single `Fin (m₋ + m₊)`), with target `θ_D`;
  the weight hypothesis `wt θ_D ≤ wt θ_M` is exactly the two sum
  inequalities from Lemma 4.1, and equality of exponents then gives
  `τ(M₋) = τ(D₋)` and `β(M₊) = β(D₊)` by looking at counts at
  indices `≤ c` and `> c` respectively. -/

/-- Weight of a monomial exponent. -/
def wt (w : ℕ → ℤ) (e : ℕ →₀ ℕ) : ℤ := e.sum fun k v => w k * (v : ℤ)

lemma wt_zero (w : ℕ → ℤ) : wt w 0 = 0 := by simp [wt]

lemma wt_add (w : ℕ → ℤ) (e f : ℕ →₀ ℕ) : wt w (e + f) = wt w e + wt w f := by
  unfold wt
  rw [Finsupp.sum_add_index']
  · intro k; simp
  · intro k v₁ v₂; push_cast; ring

lemma wt_single (w : ℕ → ℤ) (k : ℕ) : wt w (Finsupp.single k 1) = w k := by
  simp [wt, Finsupp.sum_single_index]

lemma wt_sum {ι : Type*} (w : ℕ → ℤ) (s : Finset ι) (e : ι → ℕ →₀ ℕ) :
    wt w (∑ i ∈ s, e i) = ∑ i ∈ s, wt w (e i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [wt_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, wt_add, ih, Finset.sum_insert ha]

lemma wt_sum_single {m : ℕ} (w : ℕ → ℤ) (f : Fin m → ℕ) :
    wt w (∑ i, Finsupp.single (f i) 1) = ∑ i, w (f i) := by
  rw [wt_sum]
  exact Finset.sum_congr rfl fun i _ => wt_single w (f i)

/-- Exponent of the monomial `δ^s` for a multiset `s` of indices. -/
lemma expOf_eq_sum_single (s : Multiset ℕ) :
    s.toFinsupp = (s.map fun v => Finsupp.single v 1).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      rw [← Multiset.singleton_add, Multiset.toFinsupp_add,
        Multiset.toFinsupp_singleton, Multiset.map_add, Multiset.sum_add, ih]
      simp

lemma sum_single_eq_expOf_map {m : ℕ} (f : Fin m → ℕ) :
    (∑ i, Finsupp.single (f i) 1) = (Finset.univ.val.map f).toFinsupp := by
  rw [expOf_eq_sum_single, Multiset.map_map]
  rfl

lemma wt_expOf (s : Multiset ℕ) :
    wt (fun k => (k : ℤ)) s.toFinsupp = (s.sum : ℤ) := by
  induction s using Multiset.induction with
  | empty => simp [wt_zero]
  | cons a s ih =>
      rw [← Multiset.singleton_add, Multiset.toFinsupp_add,
        Multiset.toFinsupp_singleton, wt_add, wt_single, ih]
      rw [Multiset.sum_add, Multiset.sum_singleton]
      push_cast
      ring

lemma wt_single_general (w : ℕ → ℤ) (k v : ℕ) :
    wt w (Finsupp.single k v) = w k * (v : ℤ) := by
  by_cases hv : v = 0
  · subst hv; simp [wt_zero]
  · simp [wt, Finsupp.sum_single_index]

lemma wt_neg (w : ℕ → ℤ) (e : ℕ →₀ ℕ) :
    wt (fun k => -w k) e = -wt w e := by
  induction e using Finsupp.induction with
  | zero => simp [wt_zero]
  | single_add a v e ha hv ih =>
      rw [wt_add, wt_add, ih, wt_single_general, wt_single_general]
      ring

lemma X_eq_monomial' (k : ℕ) :
    (MvPolynomial.X k : Delta) = MvPolynomial.monomial (Finsupp.single k 1) 1 := by
  rw [← MvPolynomial.C_mul_X_eq_monomial]
  simp

lemma prod_X_eq_monomial {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, (MvPolynomial.X (f i) : Delta)
      = MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (f i) 1) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_eq_monomial',
        MvPolynomial.monomial_mul_monomial, mul_one]

lemma prod_neg_X_eq_monomial {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, (-(MvPolynomial.X (f i) : Delta))
      = MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (f i) 1) ((-1 : ℝ) ^ s.card) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_eq_monomial',
        Finset.card_insert_of_notMem ha, pow_succ]
      have hneg : (-(MvPolynomial.monomial (Finsupp.single (f a) 1) (1 : ℝ) : Delta))
          = MvPolynomial.monomial (Finsupp.single (f a) 1) (-1) := by
        have h1 : MvPolynomial.monomial (Finsupp.single (f a) 1) (-1 : ℝ)
            = MvPolynomial.C (-1)
              * MvPolynomial.monomial (Finsupp.single (f a) 1) 1 := by
          rw [MvPolynomial.C_mul_monomial]; simp
        rw [h1]; simp
      rw [hneg, MvPolynomial.monomial_mul_monomial]
      congr 1
      ring

/-- The choice of endpoint for index `i` determined by a subset `S`:
bottom if `i ∈ S`, top-plus-one otherwise. -/
def choiceOf {m : ℕ} (a b : Fin m → ℕ) (S : Finset (Fin m)) (i : Fin m) : ℕ :=
  if i ∈ S then b i else a i + 1

/-- Expansion of `P_M = ∏ i, (δ_{b_i} - δ_{a_i+1})` by subsets. -/
lemma coeff_prod_sub_X {m : ℕ} (a b : Fin m → ℕ) (e : ℕ →₀ ℕ) :
    (∏ i, ((MvPolynomial.X (b i) : Delta) - MvPolynomial.X (a i + 1))).coeff e
      = ∑ S ∈ Finset.powerset Finset.univ,
          if (∑ i, Finsupp.single (choiceOf a b S i) 1) = e
          then (-1 : ℝ) ^ (m - S.card) else 0 := by
  have hprod : ∏ i, ((MvPolynomial.X (b i) : Delta) - MvPolynomial.X (a i + 1))
      = ∑ S ∈ Finset.powerset Finset.univ,
          MvPolynomial.monomial (∑ i, Finsupp.single (choiceOf a b S i) 1)
            ((-1 : ℝ) ^ (m - S.card)) := by
    have h1 : ∀ i : Fin m, ((MvPolynomial.X (b i) : Delta)
          - MvPolynomial.X (a i + 1))
        = MvPolynomial.X (b i) + (-MvPolynomial.X (a i + 1)) :=
      fun i => by rw [sub_eq_add_neg]
    rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_add]
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [prod_X_eq_monomial S b, prod_neg_X_eq_monomial (Finset.univ \ S)
      (fun i => a i + 1)]
    have hcard : (Finset.univ \ S).card = m - S.card := by
      rw [Finset.card_sdiff_of_subset hS, Finset.card_univ, Fintype.card_fin]
    have hexp : (∑ i, Finsupp.single (choiceOf a b S i) 1)
        = (∑ i ∈ S, Finsupp.single (b i) 1)
          + ∑ i ∈ Finset.univ \ S, Finsupp.single (a i + 1) 1 := by
      rw [← Finset.sum_sdiff hS, add_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        unfold choiceOf
        rw [ite_eq_left hi]
      · apply Finset.sum_congr rfl
        intro i hi
        have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        unfold choiceOf
        rw [ite_eq_right hiS]
    rw [hexp, hcard, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hprod, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [MvPolynomial.coeff_monomial]
  by_cases h : (∑ i, Finsupp.single (choiceOf a b S i) 1) = e
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (fun hcon => h hcon.symm), ite_eq_right h]

lemma prod_ite_one_neg {m : ℕ} (ch b : Fin m → ℕ) :
    (∏ i, if ch i = b i then (1 : ℝ) else -1)
      = (-1) ^ (m - (Finset.univ.filter (fun i => ch i = b i)).card) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => ch i = b i)
    (fun i => if ch i = b i then (1 : ℝ) else -1)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => ch i = b i),
        (if ch i = b i then (1 : ℝ) else -1) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    rw [ite_eq_left (Finset.mem_filter.mp hi).2]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ ch i = b i),
        (if ch i = b i then (1 : ℝ) else -1)
      = (-1) ^ (Finset.univ.filter (fun i => ¬ ch i = b i)).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    rw [ite_eq_right (Finset.mem_filter.mp hi).2]
  rw [h1, h2, one_mul]
  congr 1
  have hcard := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun i => ch i = b i)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hle : (Finset.univ.filter (fun i => ch i = b i)).card ≤ m := by
    calc _ ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ = m := by rw [Finset.card_univ, Fintype.card_fin]
  omega

/-- General extremal-weight coefficient lemma (Lemma 4.2 and the mixed
monomial of §5.2).  `ch i` is the preferred endpoint, of strictly
smaller `w`-weight than the other endpoint. -/
theorem coeff_extremal {m : ℕ} {a b : Fin m → ℕ} (hab : ∀ i, b i ≤ a i)
    {w : ℕ → ℤ} {ch : Fin m → ℕ}
    (hch : ∀ i, ch i = b i ∨ ch i = a i + 1)
    (hw : ∀ i, w (ch i) < w (if ch i = b i then a i + 1 else b i))
    {e : ℕ →₀ ℕ} (he : wt w e ≤ ∑ i, w (ch i)) :
    (∏ i, ((MvPolynomial.X (b i) : Delta) - MvPolynomial.X (a i + 1))).coeff e
      = if e = ∑ i, Finsupp.single (ch i) 1
        then ∏ i, (if ch i = b i then (1 : ℝ) else -1) else 0 := by
  have hchoice : ∀ (S : Finset (Fin m)) (i : Fin m),
      w (ch i) < w (choiceOf a b S i) ∨ choiceOf a b S i = ch i := by
    intro S i
    unfold choiceOf
    by_cases hcb : ch i = b i
    · by_cases hi : i ∈ S
      · exact Or.inr (by rw [ite_eq_left hi, hcb])
      · refine Or.inl ?_
        rw [ite_eq_right hi]
        have := hw i
        rwa [ite_eq_left hcb] at this
    · have hca : ch i = a i + 1 := (hch i).resolve_left hcb
      by_cases hi : i ∈ S
      · refine Or.inl ?_
        rw [ite_eq_left hi]
        have := hw i
        rwa [ite_eq_right hcb] at this
      · exact Or.inr (by rw [ite_eq_right hi, hca])
  have key : ∀ S ∈ Finset.powerset Finset.univ,
      (∑ i, Finsupp.single (choiceOf a b S i) 1) = e →
      S = Finset.univ.filter (fun i => ch i = b i)
        ∧ e = ∑ i, Finsupp.single (ch i) 1 := by
    intro S _ heS
    have hge : ∀ i, w (ch i) ≤ w (choiceOf a b S i) := by
      intro i
      rcases hchoice S i with h | h
      · exact le_of_lt h
      · rw [h]
    have hsum_le : ∑ i, w (ch i) ≤ ∑ i, w (choiceOf a b S i) :=
      Finset.sum_le_sum fun i _ => hge i
    have hsum_eq : ∑ i, w (ch i) = ∑ i, w (choiceOf a b S i) := by
      apply le_antisymm hsum_le
      calc ∑ i, w (choiceOf a b S i)
          = wt w (∑ i, Finsupp.single (choiceOf a b S i) 1) :=
            (wt_sum_single w _).symm
        _ = wt w e := by rw [heS]
        _ ≤ ∑ i, w (ch i) := he
    have hchoice_eq : ∀ i, choiceOf a b S i = ch i := by
      have hterm := (Finset.sum_eq_sum_iff_of_le
        (fun i _ => hge i)).mp hsum_eq
      intro i
      rcases hchoice S i with h | h
      · exfalso
        rw [hterm i (Finset.mem_univ i)] at h
        exact lt_irrefl _ h
      · exact h
    constructor
    · ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        have h1 : choiceOf a b S i = b i := by
          unfold choiceOf; rw [ite_eq_left hi]
        rw [hchoice_eq i] at h1
        exact h1
      · intro hi
        by_contra hni
        have h1 : choiceOf a b S i = a i + 1 := by
          unfold choiceOf; rw [ite_eq_right hni]
        rw [hchoice_eq i, hi] at h1
        have := hab i
        omega
    · rw [← heS]
      apply Finset.sum_congr rfl
      intro i _
      rw [hchoice_eq i]
  rw [coeff_prod_sub_X]
  set Sstar := Finset.univ.filter (fun i => ch i = b i) with hSstar
  rw [Finset.sum_eq_single Sstar]
  · have hchoice_star : ∀ i, choiceOf a b Sstar i = ch i := by
      intro i
      unfold choiceOf Sstar
      by_cases hcb : ch i = b i
      · have hi : i ∈ Finset.univ.filter (fun i => ch i = b i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcb⟩
        rw [ite_eq_left hi, hcb]
      · have hca : ch i = a i + 1 := (hch i).resolve_left hcb
        have hi : i ∉ Finset.univ.filter (fun i => ch i = b i) :=
          fun hi => hcb (Finset.mem_filter.mp hi).2
        rw [ite_eq_right hi, hca]
    have hexp : (∑ i, Finsupp.single (choiceOf a b Sstar i) 1)
        = ∑ i, Finsupp.single (ch i) 1 :=
      Finset.sum_congr rfl fun i _ => by rw [hchoice_star i]
    by_cases hee : e = ∑ i, Finsupp.single (ch i) 1
    · rw [ite_eq_left (by rw [hexp]; exact hee.symm), ite_eq_left hee, prod_ite_one_neg]
    · rw [ite_eq_right (fun hcon => hee (by rw [← hexp]; exact hcon.symm)), ite_eq_right hee]
  · intro S hS hne
    by_cases heS : (∑ i, Finsupp.single (choiceOf a b S i) 1) = e
    · exact absurd (key S hS heS).1 hne
    · rw [ite_eq_right heS]
  · intro hnotmem
    exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) hnotmem

/-- Lemma 4.2(1): coefficient of the all-bottom monomial `δ^{β(D)}`. -/
theorem coeff_bottom {m : ℕ} {a b : Fin m → ℕ} (hab : ∀ i, b i ≤ a i)
    {D : Multiset ℕ} (hD : D.sum ≤ ∑ i, b i) :
    (∏ i, ((MvPolynomial.X (b i) : Delta) - MvPolynomial.X (a i + 1))).coeff
        D.toFinsupp
      = if D = Finset.univ.val.map b then 1 else 0 := by
  have h := coeff_extremal (a := a) (b := b) hab (w := fun k => (k : ℤ))
    (ch := b) (fun i => Or.inl rfl)
    (fun i => by rw [ite_eq_left rfl]; have := hab i; omega)
    (e := D.toFinsupp) (by
      rw [wt_expOf]
      exact_mod_cast hD)
  rw [h, sum_single_eq_expOf_map]
  by_cases hDb : D = Finset.univ.val.map b
  · rw [ite_eq_left (by rw [hDb]), ite_eq_left hDb]
    simp
  · rw [ite_eq_right (fun hcon => hDb (Multiset.toFinsupp.injective hcon)), ite_eq_right hDb]

/-- Lemma 4.2(2): coefficient of the all-top monomial `δ^{τ(D)+1}`,
written as the exponent of `D.map (·+1)`. -/
theorem coeff_top {m : ℕ} {a b : Fin m → ℕ} (hab : ∀ i, b i ≤ a i)
    {D : Multiset ℕ} (hcard : D.card = m) (hD : ∑ i, a i ≤ D.sum) :
    (∏ i, ((MvPolynomial.X (b i) : Delta) - MvPolynomial.X (a i + 1))).coeff
        (D.map (· + 1)).toFinsupp
      = if D.map (· + 1) = (Finset.univ.val.map a).map (· + 1)
        then (-1 : ℝ) ^ m else 0 := by
  have hwt : wt (fun k => -(k : ℤ)) (D.map (· + 1)).toFinsupp
      ≤ ∑ i, (-((a i + 1 : ℕ) : ℤ)) := by
    have h1 : wt (fun k => -(k : ℤ)) (D.map (· + 1)).toFinsupp
        = -(((D.map (· + 1)).sum : ℕ) : ℤ) := by
      rw [wt_neg, wt_expOf]
    rw [h1]
    have hsum : (D.map (· + 1)).sum = D.sum + m := by
      rw [Multiset.sum_map_add]
      simp [hcard]
    rw [hsum]
    have h2 : ∑ i, (-((a i + 1 : ℕ) : ℤ)) = -((∑ i, a i : ℕ) : ℤ) - m := by
      rw [Finset.sum_neg_distrib]
      push_cast
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_const, Finset.card_univ]
      ring
    rw [h2]
    have h3 : ((∑ i, a i : ℕ) : ℤ) ≤ (D.sum : ℤ) := by exact_mod_cast hD
    push_cast
    push_cast at h3
    omega
  have h := coeff_extremal (a := a) (b := b) hab (w := fun k => -(k : ℤ))
    (ch := fun i => a i + 1) (fun i => Or.inr rfl)
    (fun i => by
      have hbi : a i + 1 ≠ b i := by have := hab i; omega
      rw [ite_eq_right hbi]
      have := hab i
      omega)
    (e := (D.map (· + 1)).toFinsupp) hwt
  rw [h]
  have hexp : (∑ i, Finsupp.single (a i + 1) 1)
      = ((Finset.univ.val.map a).map (· + 1)).toFinsupp := by
    rw [sum_single_eq_expOf_map]
    congr 1
    rw [Multiset.map_map]
    rfl
  rw [hexp]
  by_cases hDb : D.map (· + 1) = (Finset.univ.val.map a).map (· + 1)
  · rw [ite_eq_left (by rw [hDb]), ite_eq_left hDb]
    have hprod : (∏ i, if a i + 1 = b i then (1 : ℝ) else -1)
        = ∏ _i : Fin m, (-1 : ℝ) :=
      Finset.prod_congr rfl (fun i _ => by
        have hbi : a i + 1 ≠ b i := by have := hab i; omega
        rw [ite_eq_right hbi])
    rw [hprod]
    simp [Finset.prod_const]
  · rw [ite_eq_right (fun hcon => hDb (Multiset.toFinsupp.injective hcon)), ite_eq_right hDb]

/-! ## 7. Lemma 4.1 in count form (layer cake)

Instead of sorted lists, we prove exactly what §5 uses: sum
inequalities for bottoms and tops, and that equality of sums forces
equality of the endpoint multisets.  The input is the family of
interval-count inequalities; the mechanism is the layer-cake identity
`Σ s = Σ_{k≥1} #{v ∈ s : v ≥ k}` (and its dual). -/

lemma layer_cake_ge (s : Multiset ℕ) (u : ℕ) (hs : ∀ v ∈ s, v ≤ u) :
    s.sum = ∑ k ∈ Finset.Icc 1 u, (s.filter (k ≤ ·)).card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      have ha : a ≤ u := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ v ∈ s, v ≤ u :=
        fun v hv => hs v (Multiset.mem_cons_of_mem hv)
      rw [Multiset.sum_cons, ih hs']
      have hterm : ∀ k ∈ Finset.Icc 1 u,
          ((a ::ₘ s).filter (k ≤ ·)).card
            = (s.filter (k ≤ ·)).card + (if k ≤ a then 1 else 0) := by
        intro k _
        rw [Multiset.filter_cons]
        by_cases hk : k ≤ a <;> simp [hk]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hfilter : (Finset.Icc 1 u).filter (· ≤ a) = Finset.Icc 1 a := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      have hsum_ite : ∑ k ∈ Finset.Icc 1 u, (if k ≤ a then 1 else 0) = a := by
        calc ∑ k ∈ Finset.Icc 1 u, (if k ≤ a then 1 else 0)
            = ∑ k ∈ (Finset.Icc 1 u).filter (· ≤ a), 1 :=
              (Finset.sum_filter _ _).symm
          _ = ((Finset.Icc 1 u).filter (· ≤ a)).card := by simp
          _ = a := by rw [hfilter, Nat.card_Icc]; omega
      rw [hsum_ite, add_comm]

lemma layer_cake_lt (s : Multiset ℕ) (u : ℕ) (hs : ∀ v ∈ s, v ≤ u) :
    s.sum = ∑ k ∈ Finset.Ico 0 u, (s.filter (k < ·)).card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
      have ha : a ≤ u := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ v ∈ s, v ≤ u :=
        fun v hv => hs v (Multiset.mem_cons_of_mem hv)
      rw [Multiset.sum_cons, ih hs']
      have hterm : ∀ k ∈ Finset.Ico 0 u,
          ((a ::ₘ s).filter (k < ·)).card
            = (s.filter (k < ·)).card + (if k < a then 1 else 0) := by
        intro k _
        rw [Multiset.filter_cons]
        by_cases hk : k < a <;> simp [hk]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hfilter : (Finset.Ico 0 u).filter (· < a) = Finset.Ico 0 a := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Ico]
        omega
      have hsum_ite : ∑ k ∈ Finset.Ico 0 u, (if k < a then 1 else 0) = a := by
        calc ∑ k ∈ Finset.Ico 0 u, (if k < a then 1 else 0)
            = ∑ k ∈ (Finset.Ico 0 u).filter (· < a), 1 :=
              (Finset.sum_filter _ _).symm
          _ = ((Finset.Ico 0 u).filter (· < a)).card := by simp
          _ = a := by rw [hfilter, Nat.card_Ico]; omega
      rw [hsum_ite, add_comm]

/-- `count v s = #{w ∈ s : w ≥ v} - #{w ∈ s : w ≥ v+1}` (as an equation
in `ℕ`, avoiding subtraction). -/
lemma card_filter_ge_eq_count_add (s : Multiset ℕ) (v : ℕ) :
    (s.filter (v ≤ ·)).card = s.count v + (s.filter (v + 1 ≤ ·)).card := by
  have hpart : s.filter (v ≤ ·)
      = s.filter (v = ·) + s.filter (v + 1 ≤ ·) := by
    rw [← Multiset.filter_add_not (v = ·) (s.filter (v ≤ ·))]
    congr 1
    · rw [Multiset.filter_filter]
      apply Multiset.filter_congr
      intro a _
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, by omega⟩
    · rw [Multiset.filter_filter]
      apply Multiset.filter_congr
      intro a _
      constructor
      · rintro ⟨h1, h2⟩; omega
      · intro h; exact ⟨by omega, by omega⟩
  rw [hpart, Multiset.card_add, Multiset.count_eq_card_filter_eq]

/-- `count v s = #{w ∈ s : w ≤ v} - #{w ∈ s : w ≤ v-1}` for `v ≥ 1`. -/
lemma card_filter_le_eq_count_add (s : Multiset ℕ) {v : ℕ} (hv : 1 ≤ v) :
    (s.filter (· ≤ v)).card = s.count v + (s.filter (· ≤ v - 1)).card := by
  have hpart : s.filter (· ≤ v)
      = s.filter (v = ·) + s.filter (· ≤ v - 1) := by
    rw [← Multiset.filter_add_not (v = ·) (s.filter (· ≤ v))]
    congr 1
    · rw [Multiset.filter_filter]
      apply Multiset.filter_congr
      intro a _
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, by omega⟩
    · rw [Multiset.filter_filter]
      apply Multiset.filter_congr
      intro a _
      constructor
      · rintro ⟨h1, h2⟩; omega
      · intro h; exact ⟨by omega, by omega⟩
  rw [hpart, Multiset.card_add, Multiset.count_eq_card_filter_eq]

/-- Generic form of Lemma 4.1 for bottoms: if every upper level set of
`s` is no larger than that of `t`, then `Σ s ≤ Σ t`, with equality
only if `s = t` (given both supported in `[1, u]`). -/
lemma sum_le_and_eq_of_card_filter_ge_le {s t : Multiset ℕ} {u : ℕ}
    (hs : ∀ v ∈ s, 1 ≤ v ∧ v ≤ u) (ht : ∀ v ∈ t, 1 ≤ v ∧ v ≤ u)
    (h : ∀ k, (s.filter (k ≤ ·)).card ≤ (t.filter (k ≤ ·)).card) :
    s.sum ≤ t.sum ∧ (s.sum = t.sum → s = t) := by
  have hlayer_s := layer_cake_ge s u (fun v hv => (hs v hv).2)
  have hlayer_t := layer_cake_ge t u (fun v hv => (ht v hv).2)
  constructor
  · rw [hlayer_s, hlayer_t]
    exact Finset.sum_le_sum fun k _ => h k
  · intro hsum
    have hcard_eq : ∀ k ∈ Finset.Icc 1 u,
        (s.filter (k ≤ ·)).card = (t.filter (k ≤ ·)).card := by
      have hsum' : ∑ k ∈ Finset.Icc 1 u, (s.filter (k ≤ ·)).card
          = ∑ k ∈ Finset.Icc 1 u, (t.filter (k ≤ ·)).card := by
        rw [← hlayer_s, ← hlayer_t]; exact hsum
      exact (Finset.sum_eq_sum_iff_of_le
        (fun k _ => h k)).mp hsum'
    have hcard_all : ∀ k, 1 ≤ k →
        (s.filter (k ≤ ·)).card = (t.filter (k ≤ ·)).card := by
      intro k hk1
      by_cases hk : k ∈ Finset.Icc 1 u
      · exact hcard_eq k hk
      · simp only [Finset.mem_Icc, not_and, not_le] at hk
        · have hku : u < k := hk hk1
          have hs0 : (s.filter (k ≤ ·)).card = 0 := by
            rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
            intro v hv
            have := (hs v hv).2
            omega
          have ht0 : (t.filter (k ≤ ·)).card = 0 := by
            rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
            intro v hv
            have := (ht v hv).2
            omega
          rw [hs0, ht0]
    rw [Multiset.ext]
    intro v
    by_cases hv : v = 0
    · subst hv
      have hs0 : s.count 0 = 0 := by
        rw [Multiset.count_eq_zero_of_notMem]
        intro hmem
        have := (hs 0 hmem).1
        omega
      have ht0 : t.count 0 = 0 := by
        rw [Multiset.count_eq_zero_of_notMem]
        intro hmem
        have := (ht 0 hmem).1
        omega
      rw [hs0, ht0]
    · have h1 := card_filter_ge_eq_count_add s v
      have h2 := card_filter_ge_eq_count_add t v
      have hv1 : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr hv
      have e1 := hcard_all v hv1
      have e2 := hcard_all (v + 1) (by omega)
      omega



/-- Generic form of Lemma 4.1 for tops: if every lower level set of
`t` is no larger than that of `s` and `|s| = |t|`, then `Σ s ≤ Σ t`,
with equality only if `s = t` (given both supported in `[1, u]`). -/
lemma sum_le_and_eq_of_card_filter_le_le {s t : Multiset ℕ} {u : ℕ}
    (hs : ∀ v ∈ s, 1 ≤ v ∧ v ≤ u) (ht : ∀ v ∈ t, 1 ≤ v ∧ v ≤ u)
    (hcard : s.card = t.card)
    (h : ∀ k, (t.filter (· ≤ k)).card ≤ (s.filter (· ≤ k)).card) :
    s.sum ≤ t.sum ∧ (s.sum = t.sum → s = t) := by
  have hfilter_lt : ∀ (r : Multiset ℕ) (k : ℕ),
      (r.filter (k < ·)).card = r.card - (r.filter (· ≤ k)).card := by
    intro r k
    have hpart : (r.filter (k < ·)).card
        + (r.filter (fun a => ¬ k < a)).card = r.card := by
      rw [← Multiset.card_add, Multiset.filter_add_not]
    have hnot : r.filter (fun a => ¬ k < a) = r.filter (· ≤ k) := by
      apply Multiset.filter_congr
      intro a _
      omega
    rw [hnot] at hpart
    have hle : (r.filter (· ≤ k)).card ≤ r.card := Multiset.card_le_card (Multiset.filter_le _ _)
    omega
  have hlayer_s := layer_cake_lt s u (fun v hv => (hs v hv).2)
  have hlayer_t := layer_cake_lt t u (fun v hv => (ht v hv).2)
  have hterm : ∀ k ∈ Finset.Ico 0 u,
      (s.filter (k < ·)).card ≤ (t.filter (k < ·)).card := by
    intro k _
    rw [hfilter_lt, hfilter_lt, hcard]
    exact Nat.sub_le_sub_left (h k) _
  constructor
  · rw [hlayer_s, hlayer_t]
    exact Finset.sum_le_sum hterm
  · intro hsum
    have hcard_eq : ∀ k ∈ Finset.Ico 0 u,
        (s.filter (k < ·)).card = (t.filter (k < ·)).card := by
      have hsum' : ∑ k ∈ Finset.Ico 0 u, (s.filter (k < ·)).card
          = ∑ k ∈ Finset.Ico 0 u, (t.filter (k < ·)).card := by
        rw [← hlayer_s, ← hlayer_t]; exact hsum
      exact (Finset.sum_eq_sum_iff_of_le hterm).mp hsum'
    have hfilter_all : ∀ k,
        (s.filter (· ≤ k)).card = (t.filter (· ≤ k)).card := by
      intro k
      by_cases hk : k < u
      · have h1 := hcard_eq k (Finset.mem_Ico.mpr ⟨Nat.zero_le k, hk⟩)
        rw [hfilter_lt, hfilter_lt, hcard] at h1
        have hle_s : (s.filter (· ≤ k)).card ≤ s.card :=
          Multiset.card_le_card (Multiset.filter_le _ _)
        have hle_t : (t.filter (· ≤ k)).card ≤ t.card :=
          Multiset.card_le_card (Multiset.filter_le _ _)
        omega
      · have hku : u ≤ k := Nat.le_of_not_lt hk
        have hs_eq : s.filter (· ≤ k) = s :=
          Multiset.filter_eq_self.mpr
            (fun v hv => le_trans (hs v hv).2 hku)
        have ht_eq : t.filter (· ≤ k) = t :=
          Multiset.filter_eq_self.mpr
            (fun v hv => le_trans (ht v hv).2 hku)
        rw [hs_eq, ht_eq, hcard]
    rw [Multiset.ext]
    intro v
    by_cases hv : v = 0
    · subst hv
      have hs0 : s.count 0 = 0 := by
        rw [Multiset.count_eq_zero_of_notMem]
        intro hmem
        have := (hs 0 hmem).1
        omega
      have ht0 : t.count 0 = 0 := by
        rw [Multiset.count_eq_zero_of_notMem]
        intro hmem
        have := (ht 0 hmem).1
        omega
      rw [hs0, ht0]
    · have hv1 : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr hv
      have h1 := card_filter_le_eq_count_add s hv1
      have h2 := card_filter_le_eq_count_add t hv1
      have e1 := hfilter_all v
      have e2 := hfilter_all (v - 1)
      omega

/-- Multiset of tops of a pair multiset. -/
def tops (M : Multiset (ℕ × ℕ)) : Multiset ℕ := M.map Prod.fst

/-- Multiset of bottoms of a pair multiset. -/
def bottoms (M : Multiset (ℕ × ℕ)) : Multiset ℕ := M.map Prod.snd

lemma card_filter_bottoms_ge {w u k : ℕ} {M : Multiset (ℕ × ℕ)}
    (hM : ∀ p ∈ M, w ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ u) (_hku : k ≤ u) :
    ((bottoms M).filter (k ≤ ·)).card = nI k u M := by
  unfold bottoms nI
  rw [Multiset.filter_map, Multiset.card_map]
  congr 1
  apply Multiset.filter_congr
  intro p hp
  obtain ⟨-, h2, h3⟩ := hM p hp
  unfold inside
  exact ⟨fun h => ⟨h, h2, h3⟩, fun h => h.1⟩

lemma card_filter_tops_le {w u k : ℕ} {M : Multiset (ℕ × ℕ)}
    (hM : ∀ p ∈ M, w ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ u) (_hwk : w ≤ k) :
    ((tops M).filter (· ≤ k)).card = nI w k M := by
  unfold tops nI
  rw [Multiset.filter_map, Multiset.card_map]
  congr 1
  apply Multiset.filter_congr
  intro p hp
  obtain ⟨h1, h2, -⟩ := hM p hp
  unfold inside
  exact ⟨fun h => ⟨h1, h2, h⟩, fun h => h.2.2⟩

/-- Lemma 4.1 (endpoint inequalities), in the form used in §5:
sum inequalities for bottoms and tops, with equality forcing equality
of the endpoint multisets.  `D, M` consist of pairs inside `[w, u]`
with the same cardinality, and `n_J(M) ≥ n_J(D)` for every subinterval
`J ⊆ [w, u]`.  (The manuscript's sorted-list formulation is equivalent
via the same level-set counts; this form is what the proof consumes.) -/
theorem endpoint_inequalities {w u : ℕ} (hw : 1 ≤ w)
    {D M : Multiset (ℕ × ℕ)}
    (hD : ∀ p ∈ D, w ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ u)
    (hM : ∀ p ∈ M, w ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ u)
    (hcard : M.card = D.card)
    (hI : ∀ x y, w ≤ x → x ≤ y → y ≤ u → nI x y D ≤ nI x y M) :
    ((bottoms D).sum ≤ (bottoms M).sum
      ∧ ((bottoms D).sum = (bottoms M).sum → bottoms D = bottoms M))
    ∧ ((tops M).sum ≤ (tops D).sum
      ∧ ((tops M).sum = (tops D).sum → tops M = tops D)) := by
  have hbottoms_bounds : ∀ (N : Multiset (ℕ × ℕ)),
      (∀ p ∈ N, w ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ u) →
      ∀ v ∈ bottoms N, 1 ≤ v ∧ v ≤ u := by
    intro N hN v hv
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hv
    obtain ⟨h1, h2, h3⟩ := hN p hp
    exact ⟨by omega, by omega⟩
  have htops_bounds : ∀ (N : Multiset (ℕ × ℕ)),
      (∀ p ∈ N, w ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ u) →
      ∀ v ∈ tops N, 1 ≤ v ∧ v ≤ u := by
    intro N hN v hv
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hv
    obtain ⟨h1, h2, h3⟩ := hN p hp
    exact ⟨by omega, h3⟩
  constructor
  · apply sum_le_and_eq_of_card_filter_ge_le
      (hbottoms_bounds D hD) (hbottoms_bounds M hM)
    intro k
    by_cases hk1 : k ≤ w
    · have hD_eq : (bottoms D).filter (k ≤ ·) = bottoms D :=
        Multiset.filter_eq_self.mpr (fun v hv =>
          le_trans hk1 (by
            obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hv
            exact (hD p hp).1))
      have hM_eq : (bottoms M).filter (k ≤ ·) = bottoms M :=
        Multiset.filter_eq_self.mpr (fun v hv =>
          le_trans hk1 (by
            obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hv
            exact (hM p hp).1))
      rw [hD_eq, hM_eq]
      simp only [bottoms, Multiset.card_map]
      omega
    · by_cases hk2 : u < k
      · have hD0 : ((bottoms D).filter (k ≤ ·)).card = 0 := by
          rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
          intro v hv
          have := (hbottoms_bounds D hD v hv).2
          omega
        have hM0 : ((bottoms M).filter (k ≤ ·)).card = 0 := by
          rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
          intro v hv
          have := (hbottoms_bounds M hM v hv).2
          omega
        rw [hD0, hM0]
      · have hkw : w < k := Nat.lt_of_not_le hk1
        have hku : k ≤ u := Nat.le_of_not_lt hk2
        rw [card_filter_bottoms_ge hD hku, card_filter_bottoms_ge hM hku]
        exact hI k u (le_of_lt hkw) hku le_rfl
  · apply sum_le_and_eq_of_card_filter_le_le
      (htops_bounds M hM) (htops_bounds D hD)
    · simp only [tops, Multiset.card_map]
      exact hcard
    · intro k
      by_cases hk1 : k < w
      · have hD0 : ((tops D).filter (· ≤ k)).card = 0 := by
          rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
          intro v hv
          obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hv
          obtain ⟨h1, h2, -⟩ := hD p hp
          omega
        have hM0 : ((tops M).filter (· ≤ k)).card = 0 := by
          rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
          intro v hv
          obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hv
          obtain ⟨h1, h2, -⟩ := hM p hp
          omega
        rw [hD0, hM0]
      · by_cases hk2 : u ≤ k
        · have hD_eq : (tops D).filter (· ≤ k) = tops D :=
            Multiset.filter_eq_self.mpr (fun v hv =>
              le_trans (htops_bounds D hD v hv).2 hk2)
          have hM_eq : (tops M).filter (· ≤ k) = tops M :=
            Multiset.filter_eq_self.mpr (fun v hv =>
              le_trans (htops_bounds M hM v hv).2 hk2)
          rw [hD_eq, hM_eq]
          simp only [tops, Multiset.card_map]
          omega
        · have hkw : w ≤ k := Nat.le_of_not_lt hk1
          have hku : k < u := Nat.lt_of_not_le hk2
          rw [card_filter_tops_le hD hkw, card_filter_tops_le hM hkw]
          exact hI w k le_rfl hkw (le_of_lt hku)

/-! ## 8. Lemma 4.3 (reconstruction of a nested pair multiset)

A nested multiset of pairs is determined by its tops and bottoms.
Proof by strong induction on cardinality, following the manuscript:
let `b` be the largest bottom.  The tops paired with `b` form a
submultiset `A` of `τ` characterised by: `|A| = count b β`, all
elements `≥ b`, and every element of `τ - A` that is `≥ b` is `≥`
every element of `A` (otherwise interlacing).  Such an `A` is unique
given `τ, b, |A|` (level-set count: `#{a ∈ A : a ≤ v} =
min |A| #{t ∈ τ : b ≤ t ≤ v}`).  Remove the pairs with bottom `b`
and induct. -/

/-- A multiset of pairs is nested if no two members interlace:
there are no `(a, b), (d, e)` with `a > d ≥ b > e`. -/
def nestedPairs (M : Multiset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ M, ∀ q ∈ M, ¬ (p.1 > q.1 ∧ q.1 ≥ p.2 ∧ p.2 > q.2)

lemma nestedPairs_filter {M : Multiset (ℕ × ℕ)} (hM : nestedPairs M)
    (q : ℕ × ℕ → Prop) [DecidablePred q] : nestedPairs (M.filter q) :=
  fun p hp r hr => hM p (Multiset.mem_filter.mp hp).1 r
    (Multiset.mem_filter.mp hr).1

/-- Manuscript claim: tops paired with a smaller bottom that reach `b`
(the largest bottom) are at least every top paired with `b`. -/
lemma tops_paired_with_largest_bottom {M : Multiset (ℕ × ℕ)}
    (hM : nestedPairs M) {b : ℕ} (hb : ∀ p ∈ M, p.2 ≤ b) :
    ∀ t ∈ tops M - ((M.filter (fun p => p.2 = b)).map Prod.fst), b ≤ t →
      ∀ a ∈ (M.filter (fun p => p.2 = b)).map Prod.fst, a ≤ t := by
  have hsplit : tops M
      = ((M.filter (fun p => p.2 = b)).map Prod.fst)
        + ((M.filter (fun p => ¬ p.2 = b)).map Prod.fst) := by
    unfold tops
    rw [← Multiset.map_add, Multiset.filter_add_not]
  rw [hsplit, add_tsub_cancel_left]
  intro t ht hbt a ha
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp ht
  obtain ⟨hqM, hqb⟩ := Multiset.mem_filter.mp hq
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨hpM, hpb⟩ := Multiset.mem_filter.mp hp
  by_contra hlt
  rw [not_le] at hlt
  exact hM p hpM q hqM ⟨hlt, by omega, by have := hb q hqM; omega⟩

/-- Uniqueness of the submultiset of tops paired with the largest
bottom, given `τ`, `b ≥ 1`, and its cardinality. -/
lemma eq_of_tops_paired_unique {τ A A' : Multiset ℕ} {b r : ℕ} (hb : 1 ≤ b)
    (hA : A ≤ τ) (hA' : A' ≤ τ) (hcardA : A.card = r) (hcardA' : A'.card = r)
    (hAge : ∀ a ∈ A, b ≤ a) (hA'ge : ∀ a ∈ A', b ≤ a)
    (hprop : ∀ t ∈ τ - A, b ≤ t → ∀ a ∈ A, a ≤ t)
    (hprop' : ∀ t ∈ τ - A', b ≤ t → ∀ a ∈ A', a ≤ t) :
    A = A' := by
  have hcount : ∀ X : Multiset ℕ, X ≤ τ → X.card = r →
      (∀ a ∈ X, b ≤ a) → (∀ t ∈ τ - X, b ≤ t → ∀ a ∈ X, a ≤ t) →
      ∀ v, (X.filter (· ≤ v)).card
        = min r ((τ.filter (fun t => b ≤ t ∧ t ≤ v)).card) := by
    intro X hX hcard hge hpropX v
    by_cases hv : v < b
    · have hX0 : (X.filter (· ≤ v)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro a ha
        have := hge a ha
        omega
      have hτ0 : (τ.filter (fun t => b ≤ t ∧ t ≤ v)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro t _
        omega
      rw [hX0, hτ0]
      simp
    · have hτsplit : (τ.filter (fun t => b ≤ t ∧ t ≤ v)).card
          = (X.filter (· ≤ v)).card
            + ((τ - X).filter (fun t => b ≤ t ∧ t ≤ v)).card := by
        conv_lhs => rw [← add_tsub_cancel_of_le hX]
        rw [Multiset.filter_add, Multiset.card_add]
        congr 1
        congr 1
        apply Multiset.filter_congr
        intro a ha
        have := hge a ha
        constructor
        · intro h; exact h.2
        · intro h; exact ⟨this, h⟩
      by_cases hcomp : ((τ - X).filter (fun t => b ≤ t ∧ t ≤ v)).card = 0
      · rw [hτsplit, hcomp, add_zero]
        apply Eq.symm
        apply min_eq_right
        calc (X.filter (· ≤ v)).card ≤ X.card := Multiset.card_le_card (Multiset.filter_le _ _)
          _ = r := hcard
      · have hpos : 0 < ((τ - X).filter (fun t => b ≤ t ∧ t ≤ v)).card :=
          Nat.pos_of_ne_zero hcomp
        obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
        obtain ⟨htX, htb, htv⟩ := Multiset.mem_filter.mp ht
        have hXfilter : X.filter (· ≤ v) = X :=
          Multiset.filter_eq_self.mpr (fun a ha =>
            le_trans (hpropX t htX htb a ha) htv)
        rw [hXfilter, hcard]
        apply Eq.symm
        apply min_eq_left
        rw [hτsplit, hXfilter, hcard]
        exact Nat.le_add_right r _
  rw [Multiset.ext]
  intro v
  by_cases hv : v < b
  · have hA0 : A.count v = 0 := by
      rw [Multiset.count_eq_zero_of_notMem]
      intro hmem
      have := hAge v hmem
      omega
    have hA'0 : A'.count v = 0 := by
      rw [Multiset.count_eq_zero_of_notMem]
      intro hmem
      have := hA'ge v hmem
      omega
    rw [hA0, hA'0]
  · have hv1 : 1 ≤ v := by omega
    have h1 := card_filter_le_eq_count_add A hv1
    have h2 := card_filter_le_eq_count_add A' hv1
    have e1 : (A.filter (· ≤ v)).card = (A'.filter (· ≤ v)).card := by
      rw [hcount A hA hcardA hAge hprop v,
        hcount A' hA' hcardA' hA'ge hprop' v]
    have e2 : (A.filter (· ≤ v - 1)).card = (A'.filter (· ≤ v - 1)).card := by
      rw [hcount A hA hcardA hAge hprop (v - 1),
        hcount A' hA' hcardA' hA'ge hprop' (v - 1)]
    omega

/-- Lemma 4.3: a nested multiset of pairs is determined by its tops
and its bottoms. -/
theorem nestedPairs_eq_of_tops_bottoms_eq {M M' : Multiset (ℕ × ℕ)}
    (hM : nestedPairs M) (hM' : nestedPairs M')
    (hvalid : ∀ p ∈ M, 1 ≤ p.2 ∧ p.2 ≤ p.1)
    (hvalid' : ∀ p ∈ M', 1 ≤ p.2 ∧ p.2 ≤ p.1)
    (htops : tops M = tops M') (hbottoms : bottoms M = bottoms M') :
    M = M' := by
  have main : ∀ n : ℕ, ∀ M M' : Multiset (ℕ × ℕ),
      nestedPairs M → nestedPairs M' →
      (∀ p ∈ M, 1 ≤ p.2 ∧ p.2 ≤ p.1) →
      (∀ p ∈ M', 1 ≤ p.2 ∧ p.2 ≤ p.1) →
      tops M = tops M' → bottoms M = bottoms M' → M.card = n → M = M' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro M M' hM hM' hvalid hvalid' htops hbottoms hcardn
      by_cases hMempty : M = 0
      · subst hMempty
        have hbot0 : bottoms M' = 0 := by
          have : bottoms (0 : Multiset (ℕ × ℕ)) = 0 := by simp [bottoms]
          rw [this] at hbottoms
          exact hbottoms.symm
        have : M'.card = 0 := by
          have h1 : (bottoms M').card = M'.card := by
            simp [bottoms]
          rw [hbot0] at h1
          simpa using h1.symm
        exact (Multiset.card_eq_zero.mp this).symm
      · obtain ⟨p0, hp0⟩ := Multiset.exists_mem_of_ne_zero hMempty
        set b := (bottoms M).toFinset.max'
          ⟨p0.2, Multiset.mem_toFinset.mpr
            (Multiset.mem_map.mpr ⟨p0, hp0, rfl⟩)⟩ with hb_def
        have hb_mem : b ∈ bottoms M :=
          Multiset.mem_toFinset.mp (Finset.max'_mem _ _)
        have hb_max : ∀ p ∈ M, p.2 ≤ b := fun p hp =>
          Finset.le_max' _ _ (Multiset.mem_toFinset.mpr
            (Multiset.mem_map.mpr ⟨p, hp, rfl⟩))
        have hb_max' : ∀ p ∈ M', p.2 ≤ b := by
          intro p hp
          apply Finset.le_max'
          apply Multiset.mem_toFinset.mpr
          rw [hbottoms]
          exact Multiset.mem_map.mpr ⟨p, hp, rfl⟩
        have hb1 : 1 ≤ b := by
          obtain ⟨p, hp, hpb⟩ := Multiset.mem_map.mp hb_mem
          have := (hvalid p hp).1
          omega
        set A := (M.filter (fun p => p.2 = b)).map Prod.fst with hA_def
        set A' := (M'.filter (fun p => p.2 = b)).map Prod.fst with hA'_def
        have hcard_filter : ∀ N : Multiset (ℕ × ℕ),
            (N.filter (fun p => p.2 = b)).card = (bottoms N).count b := by
          intro N
          rw [Multiset.count_eq_card_filter_eq]
          unfold bottoms
          rw [Multiset.filter_map, Multiset.card_map]
          congr 1
          apply Multiset.filter_congr
          intro p _
          exact eq_comm
        have hcardA : A.card = (bottoms M).count b := by
          rw [hA_def, Multiset.card_map, hcard_filter]
        have hcardA' : A'.card = (bottoms M).count b := by
          rw [hA'_def, Multiset.card_map, hcard_filter, ← hbottoms]
        have hA_le : A ≤ tops M := by
          unfold tops
          exact Multiset.map_le_map (Multiset.filter_le _ _)
        have hA'_le : A' ≤ tops M := by
          rw [htops]
          unfold tops
          exact Multiset.map_le_map (Multiset.filter_le _ _)
        have hAge : ∀ a ∈ A, b ≤ a := by
          intro a ha
          obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
          obtain ⟨hpM, hpb⟩ := Multiset.mem_filter.mp hp
          have := (hvalid p hpM).2
          omega
        have hA'ge : ∀ a ∈ A', b ≤ a := by
          intro a ha
          obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp ha
          obtain ⟨hpM, hpb⟩ := Multiset.mem_filter.mp hp
          have := (hvalid' p hpM).2
          omega
        have hAeq : A = A' := by
          apply eq_of_tops_paired_unique hb1 hA_le hA'_le hcardA hcardA'
            hAge hA'ge
          · exact tops_paired_with_largest_bottom hM hb_max
          · intro t ht hbt
            rw [htops] at ht
            exact tops_paired_with_largest_bottom hM' hb_max' t ht hbt
        set M1 := M.filter (fun p => ¬ p.2 = b) with hM1_def
        set M1' := M'.filter (fun p => ¬ p.2 = b) with hM1'_def
        have hsplit_tops : ∀ N : Multiset (ℕ × ℕ),
            tops N = ((N.filter (fun p => p.2 = b)).map Prod.fst)
              + tops (N.filter (fun p => ¬ p.2 = b)) := by
          intro N
          unfold tops
          rw [← Multiset.map_add, Multiset.filter_add_not]
        have htops1 : tops M1 = tops M1' := by
          have h1 := hsplit_tops M
          have h2 := hsplit_tops M'
          rw [← hA_def] at h1
          rw [← hA'_def] at h2
          rw [← hM1_def] at h1
          rw [← hM1'_def] at h2
          rw [h1, h2, hAeq] at htops
          exact add_left_cancel htops
        have hsplit_bottoms : ∀ N : Multiset (ℕ × ℕ),
            bottoms N = Multiset.replicate ((bottoms N).count b) b
              + bottoms (N.filter (fun p => ¬ p.2 = b)) := by
          intro N
          have h1 : bottoms N
              = ((N.filter (fun p => p.2 = b)).map Prod.snd)
                + bottoms (N.filter (fun p => ¬ p.2 = b)) := by
            unfold bottoms
            rw [← Multiset.map_add, Multiset.filter_add_not]
          nth_rewrite 1 [h1]
          congr 1
          apply Multiset.eq_replicate.mpr
          constructor
          · rw [Multiset.card_map, hcard_filter]
          · intro v hv
            obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hv
            exact (Multiset.mem_filter.mp hp).2
        have hbottoms1 : bottoms M1 = bottoms M1' := by
          have h1 := hsplit_bottoms M
          have h2 := hsplit_bottoms M'
          rw [← hM1_def] at h1
          rw [← hM1'_def] at h2
          nth_rewrite 2 [← hbottoms] at h2
          rw [h1, h2] at hbottoms
          exact add_left_cancel hbottoms
        have hr_pos : 0 < (bottoms M).count b :=
          Multiset.count_pos.mpr hb_mem
        have hcardM1 : M1.card < n := by
          have hsplit_card : M.card
              = (M.filter (fun p => p.2 = b)).card + M1.card := by
            rw [hM1_def, ← Multiset.card_add, Multiset.filter_add_not]
          rw [hcard_filter] at hsplit_card
          omega
        have hM1eq : M1 = M1' :=
          ih M1.card hcardM1 M1 M1'
            (nestedPairs_filter hM _)
            (nestedPairs_filter hM' _)
            (fun p hp => hvalid p (Multiset.mem_filter.mp hp).1)
            (fun p hp => hvalid' p (Multiset.mem_filter.mp hp).1)
            htops1 hbottoms1 rfl
        have hfilter_eq : M.filter (fun p => p.2 = b)
            = M'.filter (fun p => p.2 = b) := by
          have hA_map : A.map (fun a => (a, b)) = M.filter (fun p => p.2 = b) := by
            rw [hA_def, Multiset.map_map]
            nth_rewrite 2 [← Multiset.map_id' (M.filter (fun p => p.2 = b))]
            apply Multiset.map_congr rfl
            intro p hp
            obtain ⟨-, hpb⟩ := Multiset.mem_filter.mp hp
            exact Prod.ext rfl hpb.symm
          have hA'_map : A'.map (fun a => (a, b))
              = M'.filter (fun p => p.2 = b) := by
            rw [hA'_def, Multiset.map_map]
            nth_rewrite 2 [← Multiset.map_id' (M'.filter (fun p => p.2 = b))]
            apply Multiset.map_congr rfl
            intro p hp
            obtain ⟨-, hpb⟩ := Multiset.mem_filter.mp hp
            exact Prod.ext rfl hpb.symm
          rw [← hA_map, ← hA'_map, hAeq]
        calc M = M.filter (fun p => p.2 = b) + M1 := by
              rw [hM1_def, Multiset.filter_add_not]
          _ = M'.filter (fun p => p.2 = b) + M1' := by
              rw [hfilter_eq, hM1eq]
          _ = M' := by
              rw [hM1'_def, Multiset.filter_add_not]
  exact main M.card M M' hM hM' hvalid hvalid' htops hbottoms rfl




end Interval
end SchurCone
