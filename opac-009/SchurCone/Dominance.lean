module

public import SchurCone.Basic

@[expose] public section

/-!
# Dominance from a positive decomposition, via concave weights

This replaces White's Proposition 6 (Schur support/positivity) in the
Anderson proof: the only consequence needed is that in a positive
decomposition `s_A = ∑ c_B s_B`, every `B` satisfies `φ(B) ▷ φ(A)` in
dominance order.  For a strictly concave weight `w`, each factor has a
unique maximum-weight monomial `h_a h_b`, so `s_A` has unique
maximum-weight monomial `h^{φ(A)}` with coefficient `1`.  Choosing `B₀`
of maximum weight in the decomposition, no cancellation is possible at
`h^{φ(B₀)}`, giving `∑_{p∈φ(B)} w p ≤ ∑_{p∈φ(A)} w p` for all strictly
concave `w`.  Threshold weights `w(p) = -(p-s)₊ - δp²` then give the
dominance inequalities.
-/

namespace SchurCone

open MvPolynomial Finset

/-- Exponent of the leading monomial `h_a h_b` (resp. `h_a`) of a factor. -/
noncomputable def leadExp (p : Factor) : ℕ →₀ ℕ :=
  Finsupp.single p.a 1 + if p.b = 0 then 0 else Finsupp.single p.b 1

/-- Exponent of the other monomial `h_{a+1} h_{b-1}` of a pair factor. -/
noncomputable def otherExp (p : Factor) : ℕ →₀ ℕ :=
  Finsupp.single (p.a + 1) 1 + if p.b - 1 = 0 then 0 else Finsupp.single (p.b - 1) 1

/-- Exponent of the leading monomial `h^{φ(A)}` of `s_A`. -/
noncomputable def leadExpA (A : Multiset Factor) : ℕ →₀ ℕ :=
  (A.map leadExp).sum

/-- Weight of a monomial exponent under `w : ℕ → ℝ`. -/
noncomputable def weightExp (w : ℕ → ℝ) (e : ℕ →₀ ℕ) : ℝ :=
  e.sum fun i n => (n : ℝ) * w i

/-- Total weight `∑_{p ∈ φ(A)} w p`, written factor by factor
(using `w 0 = 0` for singletons). -/
noncomputable def weightA (w : ℕ → ℝ) (A : Multiset Factor) : ℝ :=
  (A.map fun p => w p.a + w p.b).sum

/-- Strict concavity in the only form needed: the leading monomial of a pair
factor strictly outweighs the other monomial. -/
def Concave (w : ℕ → ℝ) : Prop :=
  w 0 = 0 ∧ ∀ a b : ℕ, 1 ≤ b → b ≤ a → w (a + 1) + w (b - 1) < w a + w b

/-! ### Weight of exponents -/

lemma weightExp_zero (w : ℕ → ℝ) : weightExp w 0 = 0 := by
  simp [weightExp]

lemma weightExp_add (w : ℕ → ℝ) (e₁ e₂ : ℕ →₀ ℕ) :
    weightExp w (e₁ + e₂) = weightExp w e₁ + weightExp w e₂ := by
  unfold weightExp
  rw [Finsupp.sum_add_index']
  · intro i; simp
  · intro i a b; push_cast; ring

lemma weightExp_single (w : ℕ → ℝ) (i n : ℕ) :
    weightExp w (Finsupp.single i n) = (n : ℝ) * w i := by
  unfold weightExp
  rw [Finsupp.sum_single_index]
  simp

lemma weightExp_leadExp {w : ℕ → ℝ} (hw : w 0 = 0) (p : Factor) :
    weightExp w (leadExp p) = w p.a + w p.b := by
  unfold leadExp
  rw [weightExp_add, weightExp_single]
  by_cases hb : p.b = 0
  · simp [hb, hw, weightExp_zero]
  · simp [hb, weightExp_single]

lemma weightExp_otherExp {w : ℕ → ℝ} (hw : w 0 = 0) (p : Factor) :
    weightExp w (otherExp p) = w (p.a + 1) + w (p.b - 1) := by
  unfold otherExp
  rw [weightExp_add, weightExp_single]
  by_cases hb : p.b - 1 = 0
  · simp [hb, hw, weightExp_zero]
  · simp [hb, weightExp_single]

lemma weightExp_leadExpA {w : ℕ → ℝ} (hw : w 0 = 0) (A : Multiset Factor) :
    weightExp w (leadExpA A) = weightA w A := by
  induction A using Multiset.induction with
  | empty => simp [leadExpA, weightA, weightExp_zero]
  | cons p A ih =>
    simp only [leadExpA, weightA, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [weightExp_add, weightExp_leadExp hw, ih]

/-! ### The factor polynomial as one or two monomials -/

lemma h_eq_monomial {n : ℕ} (hn : n ≠ 0) :
    h n = monomial (Finsupp.single n 1) 1 := by
  rw [h_of_pos (Nat.pos_of_ne_zero hn)]
  simp [MvPolynomial.X]

lemma factorPoly_eq (p : Factor) :
    factorPoly p = monomial (leadExp p) 1
      - (if p.b = 0 then 0 else monomial (otherExp p) 1) := by
  have ha := p.ha
  have hba := p.hb
  by_cases hb : p.b = 0
  · have hfp : factorPoly p = h p.a := by simp [factorPoly, hb]
    rw [hfp, h_eq_monomial (by omega : p.a ≠ 0)]
    simp [hb, leadExp]
  · have h1 : h p.a * h p.b = monomial (leadExp p) 1 := by
      rw [h_eq_monomial (by omega : p.a ≠ 0), h_eq_monomial hb,
        monomial_mul_monomial]
      simp [leadExp, hb]
    have h2 : h (p.a + 1) * h (p.b - 1) = monomial (otherExp p) 1 := by
      by_cases hb1 : p.b - 1 = 0
      · have hh : h (p.b - 1) = 1 := by simp [h, hb1]
        rw [hh, mul_one, h_eq_monomial (by omega : p.a + 1 ≠ 0)]
        simp [otherExp, hb1]
      · rw [h_eq_monomial (by omega : p.a + 1 ≠ 0), h_eq_monomial hb1,
          monomial_mul_monomial]
        simp [otherExp, hb1]
    simp [factorPoly, hb, h1, h2]

lemma leadExp_ne_otherExp (p : Factor) :
    leadExp p ≠ otherExp p := by
  have ha := p.ha
  have hba := p.hb
  intro heq
  have h1 : leadExp p (p.a + 1) = 0 := by
    unfold leadExp
    rw [add_apply]
    have s1 : Finsupp.single p.a 1 (p.a + 1) = 0 := by
      simp
    have s2 : (if p.b = 0 then (0 : ℕ →₀ ℕ) else Finsupp.single p.b 1) (p.a + 1) = 0 := by
      split_ifs with hb
      · rfl
      · simp [show p.b ≠ p.a + 1 by omega]
    rw [s1, s2, add_zero]
  have h2 : otherExp p (p.a + 1) = 1 := by
    unfold otherExp
    rw [add_apply]
    have s1 : Finsupp.single (p.a + 1) 1 (p.a + 1) = 1 := by
      simp
    have s2 : (if p.b - 1 = 0 then (0 : ℕ →₀ ℕ)
        else Finsupp.single (p.b - 1) 1) (p.a + 1) = 0 := by
      split_ifs with hb
      · rfl
      · simp [show p.b - 1 ≠ p.a + 1 by omega]
    rw [s1, s2, add_zero]
  rw [heq] at h1
  omega

/-- Coefficients of a factor: only the leading monomial (coeff `1`) and possibly
the other monomial (coeff `-1`) occur. -/
lemma factorPoly_coeff (p : Factor) (e : ℕ →₀ ℕ)
    (he : (factorPoly p).coeff e ≠ 0) :
    (e = leadExp p ∧ (factorPoly p).coeff e = 1)
      ∨ (p.b ≠ 0 ∧ e = otherExp p ∧ (factorPoly p).coeff e = -1) := by
  rw [factorPoly_eq p] at he ⊢
  by_cases hb : p.b = 0
  · left
    simp only [hb, ite_true, sub_zero] at he ⊢
    rw [coeff_monomial] at he ⊢
    split_ifs at he with hcond
    · exact ⟨hcond, by rw [ite_eq_left hcond]⟩
    · exact absurd rfl he
  · simp only [hb, ite_false] at he ⊢
    simp only [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_monomial] at he ⊢
    by_cases hlead : e = leadExp p
    · left
      have hother : ¬ e = otherExp p := by
        intro ho
        exact leadExp_ne_otherExp p (hlead.symm.trans ho)
      exact ⟨hlead, by rw [ite_eq_left hlead, ite_eq_right hother]; norm_num⟩
    · right
      by_cases hother : e = otherExp p
      · exact ⟨hb, hother, by rw [ite_eq_right hlead, ite_eq_left hother]; norm_num⟩
      · simp [hlead, hother] at he

lemma factorPoly_coeff_leadExp (p : Factor) :
    (factorPoly p).coeff (leadExp p) = 1 := by
  rw [factorPoly_eq p, AddMonoidAlgebra.coeff_sub]
  by_cases hb : p.b = 0
  · simp [hb, coeff_monomial]
  · simp [hb, coeff_monomial, leadExp_ne_otherExp p]

/-! ### Leading monomial of `s_A` -/

lemma factor_weight_bound {w : ℕ → ℝ} (hw : Concave w) (p : Factor)
    (e : ℕ →₀ ℕ) (he : (factorPoly p).coeff e ≠ 0) :
    weightExp w e ≤ w p.a + w p.b ∧ (weightExp w e = w p.a + w p.b → e = leadExp p) := by
  rcases factorPoly_coeff p e he with ⟨rfl, -⟩ | ⟨hb, rfl, -⟩
  · rw [weightExp_leadExp hw.1]
    exact ⟨le_rfl, fun _ => rfl⟩
  · rw [weightExp_otherExp hw.1]
    have hlt := hw.2 p.a p.b (by omega) p.hb
    exact ⟨hlt.le, fun hEq => absurd hEq (ne_of_lt hlt)⟩

/-- **Leading monomial lemma.** For strictly concave `w`, `s_A` has coefficient
`1` at `h^{φ(A)}`, and every monomial occurring in `s_A` has weight at most
`weightA w A`, with equality only for `h^{φ(A)}`. -/
lemma prodPoly_leading {w : ℕ → ℝ} (hw : Concave w) (A : Multiset Factor)
    :
    (prodPoly A).coeff (leadExpA A) = 1 ∧
      ∀ e : ℕ →₀ ℕ, (prodPoly A).coeff e ≠ 0 →
        weightExp w e ≤ weightA w A ∧
          (weightExp w e = weightA w A → e = leadExpA A) := by
  induction A using Multiset.induction with
  | empty =>
    constructor
    · simp [prodPoly, leadExpA]
    · intro e he
      simp only [prodPoly, Multiset.map_zero, Multiset.prod_zero] at he
      rw [coeff_one] at he
      split_ifs at he with hcond
      · subst hcond
        simp [leadExpA, weightA, weightExp_zero]
      · exact absurd rfl he
  | cons p A ih =>
    obtain ⟨ihcoeff, ihbound⟩ := ih
    have hprodPoly : prodPoly (p ::ₘ A) = factorPoly p * prodPoly A := by
      simp [prodPoly]
    have hlead : leadExpA (p ::ₘ A) = leadExp p + leadExpA A := by
      simp [leadExpA]
    have hweight : weightA w (p ::ₘ A) = (w p.a + w p.b) + weightA w A := by
      simp [weightA]
    constructor
    · rw [hprodPoly, hlead, coeff_mul]
      rw [Finset.sum_eq_single (leadExp p, leadExpA A)]
      · simp [factorPoly_coeff_leadExp p, ihcoeff]
      · intro x hx hxne
        rw [Finset.mem_antidiagonal] at hx
        by_contra hterm
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hterm
        -- x.1 must be the leading exponent: the other exponent is too heavy
        -- to be compensated by any monomial of `s_A`.
        have hx1 : x.1 = leadExp p := by
          rcases factorPoly_coeff p x.1 h1 with ⟨h, -⟩ | ⟨hb, h, -⟩
          · exact h
          · exfalso
            have hbound2 := (ihbound x.2 h2).1
            have hsum : weightExp w x.1 + weightExp w x.2
                = (w p.a + w p.b) + weightA w A := by
              rw [← weightExp_add, hx, weightExp_add, weightExp_leadExp hw.1,
                weightExp_leadExpA hw.1]
            rw [h, weightExp_otherExp hw.1] at hsum
            have hlt := hw.2 p.a p.b (by omega) p.hb
            linarith
        have hx2 : x.2 = leadExpA A := by
          have hx' := hx
          rw [hx1] at hx'
          exact add_left_cancel hx'
        exact hxne (Prod.ext_iff.mpr ⟨hx1, hx2⟩)
      · intro hnotmem
        have hmem : (leadExp p, leadExpA A)
            ∈ Finset.antidiagonal (leadExp p + leadExpA A) :=
          Finset.mem_antidiagonal.mpr rfl
        exact absurd hmem hnotmem
    · intro e he
      rw [hprodPoly, coeff_mul] at he
      obtain ⟨x, hx, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [Finset.mem_antidiagonal] at hx
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hterm
      obtain ⟨hb1, heq1⟩ := factor_weight_bound hw p x.1 h1
      obtain ⟨hb2, heq2⟩ := ihbound x.2 h2
      have hsum : weightExp w e = weightExp w x.1 + weightExp w x.2 := by
        rw [← hx, weightExp_add]
      constructor
      · rw [hweight, hsum]; linarith
      · intro hEq
        rw [hweight, hsum] at hEq
        have e1 : weightExp w x.1 = w p.a + w p.b := by linarith
        have e2 : weightExp w x.2 = weightA w A := by linarith
        rw [hlead, ← hx, heq1 e1, heq2 e2]

/-- Coefficient of the leading monomial of `s_{B₀}` in a positive combination
in which `B₀` has maximum weight: at least `c B₀` (no cancellation). -/
lemma coeff_sum_prodPoly_ge {w : ℕ → ℝ} (hw : Concave w)
    {S : Finset (Multiset Factor)} {c : Multiset Factor → ℝ}
    (hc : ∀ B ∈ S, 0 < c B)
    {B₀ : Multiset Factor} (hB₀ : B₀ ∈ S)
    (hmax : ∀ B' ∈ S, weightA w B' ≤ weightA w B₀) :
    c B₀ ≤ ∑ B' ∈ S, c B' * (prodPoly B').coeff (leadExpA B₀) := by
  have hterm_nonneg : ∀ B' ∈ S, 0 ≤ c B' * (prodPoly B').coeff (leadExpA B₀) := by
    intro B' hB'
    by_cases hzero : (prodPoly B').coeff (leadExpA B₀) = 0
    · simp [hzero]
    · have hbound := ((prodPoly_leading hw B').2 _ hzero)
      rw [weightExp_leadExpA hw.1] at hbound
      have heq : weightA w B₀ = weightA w B' :=
        le_antisymm hbound.1 (hmax B' hB')
      have hexp : leadExpA B₀ = leadExpA B' := hbound.2 heq
      have hcoeff1 : (prodPoly B').coeff (leadExpA B₀) = 1 := by
        rw [hexp]; exact (prodPoly_leading hw B').1
      rw [hcoeff1, mul_one]
      exact (hc B' hB').le
  have hterm_B₀ : c B₀ * (prodPoly B₀).coeff (leadExpA B₀) = c B₀ := by
    rw [(prodPoly_leading hw B₀).1, mul_one]
  rw [← hterm_B₀]
  exact Finset.single_le_sum hterm_nonneg hB₀

/-! ### Positive decompositions: weight comparison -/

/-- **Weight comparison.** In a positive decomposition `s_A = ∑ c_B s_B`,
every `B` has weight at most that of `A`, for every strictly concave `w`.
(No nestedness or equal-degree hypothesis on `B` is needed.) -/
lemma weightA_le_of_decomp {w : ℕ → ℝ} (hw : Concave w)
    {A : Multiset Factor}
    {S : Finset (Multiset Factor)} {c : Multiset Factor → ℝ}
    (hc : ∀ B ∈ S, 0 < c B)
    (hdecomp : prodPoly A = ∑ B ∈ S, c B • prodPoly B)
    {B : Multiset Factor} (hB : B ∈ S) :
    weightA w B ≤ weightA w A := by
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image S (weightA w) ⟨B, hB⟩
  suffices h : weightA w B₀ ≤ weightA w A from le_trans (hmax B hB) h
  by_contra hnot
  push Not at hnot
  -- Coefficient of the leading monomial of `s_{B₀}` on both sides.
  have hcoeff : (prodPoly A).coeff (leadExpA B₀)
      = ∑ B' ∈ S, c B' * (prodPoly B').coeff (leadExpA B₀) := by
    rw [hdecomp, coeff_sum]
    apply Finset.sum_congr rfl
    intro B' _
    rw [AddMonoidAlgebra.coeff_smul]; rfl
  have hLHS : (prodPoly A).coeff (leadExpA B₀) = 0 := by
    by_contra hne
    have hbound := ((prodPoly_leading hw A).2 _ hne).1
    rw [weightExp_leadExpA hw.1] at hbound
    linarith
  have hsum_ge : c B₀ ≤ ∑ B' ∈ S, c B' * (prodPoly B').coeff (leadExpA B₀) :=
    coeff_sum_prodPoly_ge hw hc hB₀ hmax
  rw [hLHS] at hcoeff
  have hpos := hc B₀ hB₀
  linarith

/-! ### Threshold weights and dominance -/

/-- `∑_{q ∈ φ(A)} (q - s)` with natural subtraction. -/
def thresholdSum (s : ℕ) (A : Multiset Factor) : ℕ :=
  ((partsMultiset A).map fun q => q - s).sum

/-- `∑_{q ∈ φ(A)} q^2`. -/
def partsSqSum (A : Multiset Factor) : ℕ :=
  ((partsMultiset A).map fun q => q ^ 2).sum

/-- The weight `w q = -((q - s : ℕ) : ℝ) - δ q^2` is strictly concave for `δ > 0`. -/
lemma concave_threshold (s : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Concave (fun q : ℕ => -((q - s : ℕ) : ℝ) - δ * (q : ℝ) ^ 2) := by
  constructor
  · simp
  · intro a b hb1 hba
    -- The threshold part contributes a difference in `{0, 1}`, monotone in the
    -- index; the quadratic part contributes at least `2δ`.
    have hmono : ((b - s : ℕ) : ℝ) - ((b - 1 - s : ℕ) : ℝ)
        ≤ ((a + 1 - s : ℕ) : ℝ) - ((a - s : ℕ) : ℝ) := by
      by_cases hs : s < b
      · have e1 : b - s = (b - 1 - s) + 1 := by omega
        have e2 : a + 1 - s = (a - s) + 1 := by omega
        rw [e1, e2]; push_cast; linarith
      · have e1 : b - s = 0 := by omega
        have e2 : b - 1 - s = 0 := by omega
        have hle : a - s ≤ a + 1 - s := by omega
        rw [e1, e2]
        simp only [Nat.cast_zero, sub_zero]
        have : ((a - s : ℕ) : ℝ) ≤ ((a + 1 - s : ℕ) : ℝ) := by exact_mod_cast hle
        linarith
    have hb1' : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      rw [Nat.cast_sub hb1]; simp
    have hba' : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
    have hδ' : 0 < δ * (2 * (a : ℝ) - 2 * (b : ℝ) + 2) := by
      apply mul_pos hδ
      linarith
    show -(((a + 1) - s : ℕ) : ℝ) - δ * ((a + 1 : ℕ) : ℝ) ^ 2
          + (-((b - 1 - s : ℕ) : ℝ) - δ * ((b - 1 : ℕ) : ℝ) ^ 2)
        < -((a - s : ℕ) : ℝ) - δ * (a : ℝ) ^ 2
          + (-((b - s : ℕ) : ℝ) - δ * (b : ℝ) ^ 2)
    have ha1 : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
    rw [ha1, hb1']
    nlinarith [hmono, hδ']

lemma weightA_threshold (s : ℕ) (δ : ℝ) (A : Multiset Factor) :
    weightA (fun q : ℕ => -((q - s : ℕ) : ℝ) - δ * (q : ℝ) ^ 2) A
      = -(thresholdSum s A : ℝ) - δ * (partsSqSum A : ℝ) := by
  induction A using Multiset.induction with
  | empty => simp [weightA, thresholdSum, partsSqSum, partsMultiset]
  | cons p A ih =>
    have hparts : partsMultiset (p ::ₘ A)
        = (if p.b = 0 then {p.a} else {p.a, p.b}) + partsMultiset A := by
      simp [partsMultiset, Factor.parts]
    simp only [weightA, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [ih]
    unfold thresholdSum partsSqSum at *
    rw [hparts, Multiset.map_add, Multiset.map_add, Multiset.sum_add,
      Multiset.sum_add]
    by_cases hb : p.b = 0
    · simp [hb]
      ring
    · simp [hb]
      ring

/-- **Threshold inequalities.** In a positive decomposition, every `B` satisfies
`∑_{q ∈ φ(B)} (q - s) ≥ ∑_{q ∈ φ(A)} (q - s)` for all `s`. -/
lemma thresholdSum_le_of_decomp
    {A : Multiset Factor}
    {S : Finset (Multiset Factor)} {c : Multiset Factor → ℝ}
    (hc : ∀ B ∈ S, 0 < c B)
    (hdecomp : prodPoly A = ∑ B ∈ S, c B • prodPoly B)
    {B : Multiset Factor} (hB : B ∈ S) (s : ℕ) :
    thresholdSum s A ≤ thresholdSum s B := by
  by_contra hnot
  push Not at hnot
  -- `thresholdSum s B < thresholdSum s A`, so the gap is at least `1`;
  -- choose `δ` small enough that the quadratic error cannot cover it.
  set Q : ℝ := (partsSqSum B : ℝ) with hQdef
  have hQ : 0 ≤ Q := by positivity
  set δ : ℝ := 1 / (2 * (Q + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hle : weightA (fun q : ℕ => -((q - s : ℕ) : ℝ) - δ * (q : ℝ) ^ 2) B
      ≤ weightA (fun q : ℕ => -((q - s : ℕ) : ℝ) - δ * (q : ℝ) ^ 2) A :=
    weightA_le_of_decomp (concave_threshold s hδ) hc hdecomp hB
  rw [weightA_threshold, weightA_threshold] at hle
  have hgap : (thresholdSum s B : ℝ) + 1 ≤ (thresholdSum s A : ℝ) := by
    have : thresholdSum s B + 1 ≤ thresholdSum s A := hnot
    exact_mod_cast this
  have hδQ : δ * Q < 1 := by
    rw [hδdef, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  have hQA : (0 : ℝ) ≤ (partsSqSum A : ℝ) := by positivity
  nlinarith [hle, hgap, hδQ, hQdef, mul_nonneg hδ.le hQA]

/-- Sum of the `k` largest parts of a multiset (zero-padded). -/
def topSum (k : ℕ) (P : Multiset ℕ) : ℕ :=
  ((P.sort (· ≥ ·)).take k).sum

lemma list_take_sum_le (L : List ℕ) (k t : ℕ) :
    (L.take k).sum ≤ k * t + (L.map fun q => q - t).sum := by
  induction L generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h := ih k
      have e : (k + 1) * t = k * t + t := by ring
      simp only [List.take_succ_cons, List.sum_cons, List.map_cons]
      omega

lemma list_exists_threshold_eq (L : List ℕ) (hL : L.Pairwise (· ≥ ·))
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ t, (L.take k).sum = k * t + (L.map fun q => q - t).sum ∧ (t = 0 ∨ t ∈ L) := by
  induction L generalizing k with
  | nil => exact ⟨0, by simp, Or.inl rfl⟩
  | cons x xs ih =>
    rw [List.pairwise_cons] at hL
    obtain ⟨hxge, hxs⟩ := hL
    cases k with
    | zero => omega
    | succ k =>
    cases k with
    | zero =>
      refine ⟨x, ?_, Or.inr List.mem_cons_self⟩
      have hzero : (xs.map fun q => q - x).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro y hy
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
        exact Nat.sub_eq_zero_of_le (hxge q hq)
      simp [hzero]
    | succ k =>
      obtain ⟨t, heq, ht⟩ := ih hxs (k := k + 1) (by omega)
      have htx : t ≤ x := by
        rcases ht with rfl | ht
        · exact Nat.zero_le x
        · exact hxge t ht
      refine ⟨t, ?_, ht.imp id (fun h => List.mem_cons_of_mem x h)⟩
      have e1 : (k + 1 + 1) * t = (k + 1) * t + t := by ring
      simp only [List.take_succ_cons, List.sum_cons, List.map_cons]
      omega

lemma map_sub_sum_sort (P : Multiset ℕ) (t : ℕ) :
    ((P.sort (· ≥ ·)).map fun q => q - t).sum = ((P.map fun q => q - t).sum) := by
  have h := congrArg (fun Q : Multiset ℕ => (Q.map fun q => q - t).sum)
    (Multiset.sort_eq (s := P) (r := (· ≥ ·)))
  rw [Multiset.map_coe] at h
  exact h

lemma topSum_le_threshold (P : Multiset ℕ) (k t : ℕ) :
    topSum k P ≤ k * t + ((P.map fun q => q - t).sum) := by
  unfold topSum
  rw [← map_sub_sum_sort]
  exact list_take_sum_le _ k t

lemma exists_threshold_eq_topSum (P : Multiset ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ t, topSum k P = k * t + ((P.map fun q => q - t).sum) := by
  obtain ⟨t, heq, -⟩ := list_exists_threshold_eq (P.sort (· ≥ ·))
    (Multiset.pairwise_sort P (· ≥ ·)) hk
  exact ⟨t, by unfold topSum; rw [heq, map_sub_sum_sort]⟩

/-- **Dominance from a positive decomposition** (the consequence of White's
Proposition 6 used in the Anderson manuscript, Lemma 2.2): if
`s_A = ∑_{B ∈ S} c_B s_B` with `c_B > 0`, then `φ(B)` dominates `φ(A)`:
the sum of the `k` largest parts of `φ(B)` is at least that of `φ(A)`,
for every `k` and every `B ∈ S`. -/
theorem topSum_parts_le_of_decomp
    {A : Multiset Factor}
    {S : Finset (Multiset Factor)} {c : Multiset Factor → ℝ}
    (hc : ∀ B ∈ S, 0 < c B)
    (hdecomp : prodPoly A = ∑ B ∈ S, c B • prodPoly B)
    {B : Multiset Factor} (hB : B ∈ S) (k : ℕ) :
    topSum k (partsMultiset A) ≤ topSum k (partsMultiset B) := by
  cases k with
  | zero => simp [topSum]
  | succ k =>
    obtain ⟨t, ht⟩ := exists_threshold_eq_topSum (partsMultiset B) (k := k + 1) (by omega)
    have hthr := thresholdSum_le_of_decomp hc hdecomp hB t
    have hle := topSum_le_threshold (partsMultiset A) (k + 1) t
    unfold thresholdSum at hthr
    omega

/-- **Pointedness.** A nonempty positive combination of the `s_B` is nonzero
(take `w q = -q^2`).  This replaces the appeal to the Schur-positive cone for
pointedness of White's cone. -/
theorem sum_prodPoly_ne_zero
    {S : Finset (Multiset Factor)} {c : Multiset Factor → ℝ}
    (hc : ∀ B ∈ S, 0 < c B)
    (hSne : S.Nonempty) :
    (∑ B ∈ S, c B • prodPoly B) ≠ 0 := by
  have hw : Concave (fun q : ℕ => -(q : ℝ) ^ 2) := by
    constructor
    · simp
    · intro a b hb1 hba
      have hb1' : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
        rw [Nat.cast_sub hb1]; simp
      have hba' : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
      simp only []
      push_cast [hb1']
      nlinarith [hba']
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image S
    (weightA (fun q : ℕ => -(q : ℝ) ^ 2)) hSne
  intro hzero
  have hcoeff : (∑ B ∈ S, c B • prodPoly B).coeff (leadExpA B₀)
      = ∑ B' ∈ S, c B' * (prodPoly B').coeff (leadExpA B₀) := by
    rw [coeff_sum]
    apply Finset.sum_congr rfl
    intro B' _
    rw [AddMonoidAlgebra.coeff_smul]; rfl
  rw [hzero] at hcoeff
  simp at hcoeff
  have hge := coeff_sum_prodPoly_ge hw hc hB₀ hmax
  have hpos := hc B₀ hB₀
  linarith


end SchurCone
