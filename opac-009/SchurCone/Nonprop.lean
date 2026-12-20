module

public import SchurCone.Endpoints

@[expose] public section

/-!
# OPAC-009: non-proportionality of distinct generators (Lemma 2.1)

If `prodPoly A = t • prodPoly B` then `A = B` (and `t = 1`); in
particular this holds when `totalDegree A = totalDegree B`, which is the
form Lemma 2.1 is used in.  (The degree hypothesis turns out to be
unnecessary.)

Proof (route via interval counts): the evaluation functional
`h_k ↦ 1 / k!` is strictly positive on every `prodPoly`, so `t > 0`.
Applying Anderson's interval degeneration (Lemma 3.1, in the Factor
encoding `interval_degeneration_factor`) to the one-term decompositions
`prodPoly A = t • prodPoly B` and `prodPoly B = t⁻¹ • prodPoly A` gives
`intervalCount x y A = intervalCount x y B` for all `1 ≤ x` and all `y`.
Möbius inversion over the interval counts recovers the multiplicity of
each pair `(a, b)`, hence `pairsOf A = pairsOf B`.  Cancelling the
(nonzero) product over the pair factors leaves an equality of monomials
`∏_{c ∈ singlesOf A} X_c = t • ∏_{c ∈ singlesOf B} X_c`, whose
coefficients give `singlesOf A = singlesOf B` and `t = 1`.  Finally `A`
is determined by `pairsOf A` and `singlesOf A`.

Note: the positivity functional is reproved privately here (as
`evalFact`) rather than imported from `SchurCone.Necessity`, because
`SchurCone.Necessity` and `SchurCone.Endpoints` currently cannot be
imported together: both declare `SchurCone.factorPoly_pair` and
`SchurCone.factorPoly_singleton`.  Once that name clash is resolved,
`evalFact` can be replaced by `SchurCone.L` /
`SchurCone.L_prodPoly_pos`.
-/

namespace SchurCone

open MvPolynomial

/-! ### The positive evaluation functional (private copy of `L`) -/

/-- Evaluation at `h_k = 1 / k!`. -/
private noncomputable def evalFact : MvPolynomial ℕ ℝ →ₐ[ℝ] ℝ :=
  MvPolynomial.aeval (fun k => 1 / (k.factorial : ℝ))

private lemma evalFact_h (k : ℕ) : evalFact (h k) = 1 / (k.factorial : ℝ) := by
  by_cases hk : k = 0
  · subst hk; simp [evalFact]
  · rw [h_of_pos (Nat.pos_of_ne_zero hk)]; simp [evalFact]

private lemma evalFact_factorPoly_pos (f : Factor) :
    0 < evalFact (factorPoly f) := by
  by_cases hb : f.b = 0
  · have hf : factorPoly f = h f.a := by simp [factorPoly, hb]
    rw [hf, evalFact_h]
    exact one_div_pos.mpr (by exact_mod_cast Nat.factorial_pos f.a)
  · have hb1 : 1 ≤ f.b := by omega
    have hba : f.b ≤ f.a := f.hb
    have e : evalFact (factorPoly f)
        = 1 / (f.a.factorial : ℝ) * (1 / (f.b.factorial : ℝ))
          - 1 / ((f.a + 1).factorial : ℝ) * (1 / ((f.b - 1).factorial : ℝ)) := by
      simp [factorPoly, hb, map_sub, map_mul, evalFact_h]
    have e2 : ((f.a + 1).factorial : ℝ) = ((f.a : ℝ) + 1) * f.a.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have e3 : (f.b.factorial : ℝ) = (f.b : ℝ) * (f.b - 1).factorial := by
      conv_lhs => rw [show f.b = (f.b - 1) + 1 by omega]
      rw [Nat.factorial_succ]
      push_cast [Nat.cast_sub hb1]
      ring
    have key : 1 / (f.a.factorial : ℝ) * (1 / (f.b.factorial : ℝ))
          - 1 / ((f.a + 1).factorial : ℝ) * (1 / ((f.b - 1).factorial : ℝ))
        = ((f.a : ℝ) + 1 - f.b) / ((f.a + 1).factorial * f.b.factorial) := by
      rw [e2, e3]
      field_simp
    rw [e, key]
    apply div_pos
    · have hba' : (f.b : ℝ) ≤ f.a := by exact_mod_cast hba
      linarith
    · positivity

private lemma evalFact_prodPoly_pos (A : Multiset Factor) :
    0 < evalFact (prodPoly A) := by
  rw [prodPoly, map_multiset_prod, Multiset.map_map]
  apply Multiset.prod_pos
  intro x hx
  obtain ⟨f, -, rfl⟩ := Multiset.mem_map.mp hx
  exact evalFact_factorPoly_pos f

private lemma prodPoly_ne_zero_of_evalFact (A : Multiset Factor) :
    prodPoly A ≠ 0 :=
  fun h0 => ne_of_gt (evalFact_prodPoly_pos A) (by rw [h0]; simp)

/-! ### Recovering pairs from interval counts (Möbius inversion) -/

/-- Number of pairs `p` in `P` with `x ≤ p.2` and `p.1 ≤ y`.  For
`1 ≤ x` this is `intervalCount x y A` when `P = pairsOf A`. -/
private def pairCount (x y : ℕ) (P : Multiset (ℕ × ℕ)) : ℕ :=
  (P.filter fun p => x ≤ p.2 ∧ p.1 ≤ y).card

private lemma intervalCount_eq_pairCount {x y : ℕ} (hx : 1 ≤ x)
    (A : Multiset Factor) :
    intervalCount x y A = pairCount x y (pairsOf A) := by
  rw [intervalCount_eq_card_filter hx]
  unfold pairCount pairsOf
  rw [Multiset.filter_map, Multiset.card_map, Multiset.filter_filter]
  congr 1
  apply Multiset.filter_congr
  intro f _
  simp only [Function.comp_apply]
  omega

private lemma card_filter_congr {α : Type*} (s : Multiset α)
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ a, P a ↔ Q a) :
    (s.filter P).card = (s.filter Q).card :=
  congrArg Multiset.card (Multiset.filter_congr fun a _ => h a)

private lemma card_filter_split {α : Type*} (s : Multiset α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (s.filter P).card
      = (s.filter fun a => P a ∧ Q a).card
        + (s.filter fun a => P a ∧ ¬ Q a).card := by
  have h := congrArg Multiset.card
    (Multiset.filter_add_not (p := Q) (s := s.filter P))
  rw [Multiset.card_add, Multiset.filter_filter, Multiset.filter_filter] at h
  -- `h : (filter (Q ∧ P) s).card + (filter (¬Q ∧ P) s).card
  --        = (filter P s).card`
  rw [card_filter_congr s (P := fun a => Q a ∧ P a)
      (Q := fun a => P a ∧ Q a) (fun a => and_comm),
    card_filter_congr s (P := fun a => ¬ Q a ∧ P a)
      (Q := fun a => P a ∧ ¬ Q a) (fun a => and_comm)] at h
  exact h.symm

/-- Möbius inversion: the multiplicity of the pair `(a, b)` (with
`1 ≤ b ≤ a`) is recovered from the four interval counts
`n_[b,a]`, `n_[b,a-1]`, `n_[b+1,a]`, `n_[b+1,a-1]`, in the
subtraction-free form
`count (a,b) + n_[b,a-1] + n_[b+1,a] = n_[b,a] + n_[b+1,a-1]`. -/
private lemma count_pair_add_pairCounts (P : Multiset (ℕ × ℕ))
    {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    P.count (a, b) + pairCount b (a - 1) P + pairCount (b + 1) a P
      = pairCount b a P + pairCount (b + 1) (a - 1) P := by
  set u := (P.filter fun p => p.2 = b ∧ p.1 ≤ a - 1).card with hu
  have h1 : pairCount b a P
      = pairCount (b + 1) a P + (u + P.count (a, b)) := by
    unfold pairCount
    rw [card_filter_split P (fun p => b ≤ p.2 ∧ p.1 ≤ a) (fun p => b + 1 ≤ p.2)]
    congr 1
    · apply card_filter_congr
      intro p
      omega
    · rw [card_filter_split P
        (fun p => (b ≤ p.2 ∧ p.1 ≤ a) ∧ ¬ b + 1 ≤ p.2) (fun p => p.1 ≤ a - 1)]
      congr 1
      · rw [hu]
        apply card_filter_congr
        intro p
        omega
      · rw [Multiset.count_eq_card_filter_eq]
        apply card_filter_congr
        intro p
        constructor
        · intro h
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
          have hp1 : p.1 = a := by omega
          have hp2 : p.2 = b := by omega
          exact Prod.ext hp1.symm hp2.symm
        · intro h
          rw [← h]
          exact ⟨⟨⟨le_refl b, le_refl a⟩, by omega⟩, by omega⟩
  have h2 : pairCount b (a - 1) P = pairCount (b + 1) (a - 1) P + u := by
    unfold pairCount
    rw [card_filter_split P (fun p => b ≤ p.2 ∧ p.1 ≤ a - 1)
      (fun p => b + 1 ≤ p.2)]
    congr 1
    · apply card_filter_congr
      intro p
      omega
    · rw [hu]
      apply card_filter_congr
      intro p
      omega
  omega

private lemma pairsOf_eq_of_intervalCount_eq {A B : Multiset Factor}
    (h : ∀ x y, 1 ≤ x → intervalCount x y A = intervalCount x y B) :
    pairsOf A = pairsOf B := by
  apply Multiset.ext.mpr
  intro p
  obtain ⟨a, b⟩ := p
  by_cases hv : 1 ≤ b ∧ b ≤ a
  · have keyA := count_pair_add_pairCounts (pairsOf A) hv.1 hv.2
    have keyB := count_pair_add_pairCounts (pairsOf B) hv.1 hv.2
    have e1 : pairCount b (a - 1) (pairsOf A)
        = pairCount b (a - 1) (pairsOf B) := by
      rw [← intervalCount_eq_pairCount hv.1, ← intervalCount_eq_pairCount hv.1]
      exact h b (a - 1) hv.1
    have e2 : pairCount (b + 1) a (pairsOf A)
        = pairCount (b + 1) a (pairsOf B) := by
      rw [← intervalCount_eq_pairCount (by omega : 1 ≤ b + 1),
        ← intervalCount_eq_pairCount (by omega : 1 ≤ b + 1)]
      exact h (b + 1) a (by omega)
    have e3 : pairCount b a (pairsOf A) = pairCount b a (pairsOf B) := by
      rw [← intervalCount_eq_pairCount hv.1, ← intervalCount_eq_pairCount hv.1]
      exact h b a hv.1
    have e4 : pairCount (b + 1) (a - 1) (pairsOf A)
        = pairCount (b + 1) (a - 1) (pairsOf B) := by
      rw [← intervalCount_eq_pairCount (by omega : 1 ≤ b + 1),
        ← intervalCount_eq_pairCount (by omega : 1 ≤ b + 1)]
      exact h (b + 1) (a - 1) (by omega)
    omega
  · have hA : (a, b) ∉ pairsOf A :=
      fun hm => hv (pairsOf_valid A _ hm)
    have hB : (a, b) ∉ pairsOf B :=
      fun hm => hv (pairsOf_valid B _ hm)
    rw [Multiset.count_eq_zero.mpr hA, Multiset.count_eq_zero.mpr hB]

/-! ### Reconstruction from pairs and singletons -/

private lemma factor_ext_of_a_b {f g : Factor}
    (ha : f.a = g.a) (hb : f.b = g.b) : f = g := by
  obtain ⟨a, b, ha1, hb1⟩ := f
  obtain ⟨a', b', ha2, hb2⟩ := g
  simp only [] at ha hb
  subst ha
  subst hb
  rfl

/-- A multiset of factors is determined by its pairs and its singletons. -/
private lemma eq_of_pairsOf_singlesOf_eq {A B : Multiset Factor}
    (hp : pairsOf A = pairsOf B) (hs : singlesOf A = singlesOf B) :
    A = B := by
  apply Multiset.ext.mpr
  intro f
  by_cases hf : 1 ≤ f.b
  · have key : ∀ C : Multiset Factor,
        C.count f = (pairsOf C).count (f.a, f.b) := by
      intro C
      unfold pairsOf
      rw [Multiset.count_map, Multiset.count_eq_card_filter_eq,
        Multiset.filter_filter]
      apply card_filter_congr
      intro g
      constructor
      · intro hg
        subst hg
        exact ⟨rfl, hf⟩
      · intro hg
        obtain ⟨hpair, -⟩ := hg
        exact factor_ext_of_a_b (congrArg Prod.fst hpair)
          (congrArg Prod.snd hpair)
    rw [key A, hp, key B]
  · have hf0 : f.b = 0 := by omega
    have key : ∀ C : Multiset Factor,
        C.count f = (singlesOf C).count f.a := by
      intro C
      unfold singlesOf
      rw [Multiset.count_map, Multiset.count_eq_card_filter_eq,
        Multiset.filter_filter]
      apply card_filter_congr
      intro g
      constructor
      · intro hg
        subst hg
        exact ⟨rfl, hf0⟩
      · intro hg
        obtain ⟨hga, hgb⟩ := hg
        exact factor_ext_of_a_b hga (by rw [hf0, hgb])
    rw [key A, hs, key B]

/-! ### The singleton monomial -/

private lemma prod_map_X_eq_monomial (S : Multiset ℕ) :
    (S.map fun c => (MvPolynomial.X c : MvPolynomial ℕ ℝ)).prod
      = MvPolynomial.monomial S.toFinsupp 1 := by
  induction S using Multiset.induction with
  | empty => simp
  | cons c S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    have hX : (MvPolynomial.X c : MvPolynomial ℕ ℝ)
        = MvPolynomial.monomial (Finsupp.single c 1) 1 := by
      rw [← MvPolynomial.C_mul_X_eq_monomial]
      simp
    rw [hX, MvPolynomial.monomial_mul_monomial, mul_one]
    congr 1
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton]

private lemma prodPoly_filter_singleton (A : Multiset Factor) :
    prodPoly (A.filter fun f => f.b = 0)
      = ((singlesOf A).map fun c => (MvPolynomial.X c : MvPolynomial ℕ ℝ)).prod := by
  unfold prodPoly singlesOf
  rw [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro f hf
  have hf0 : f.b = 0 := (Multiset.mem_filter.mp hf).2
  simp only [Function.comp_apply]
  simp [factorPoly, hf0, h_of_pos f.ha]

/-! ### Lemma 2.1: non-proportionality -/

/-- **Lemma 2.1 (non-proportionality), strong form.**  If
`s_A = t • s_B` then `A = B` and `t = 1`.  No hypothesis on the total
degrees is needed. -/
theorem eq_and_eq_one_of_prodPoly_eq_smul {A B : Multiset Factor} {t : ℝ}
    (h : prodPoly A = t • prodPoly B) :
    A = B ∧ t = 1 := by
  -- `t > 0`, via positivity of the evaluation functional.
  have ht : 0 < t := by
    have hL := congrArg evalFact h
    simp only [smul_eq_C_mul, map_mul] at hL
    -- `hL : evalFact (prodPoly A) = evalFact (C t) * evalFact (prodPoly B)`
    rw [show evalFact (MvPolynomial.C t) = t from by
      simp [evalFact]] at hL
    have hA := evalFact_prodPoly_pos A
    have hB := evalFact_prodPoly_pos B
    by_contra hnt
    push Not at hnt
    have hle := mul_nonpos_of_nonpos_of_nonneg hnt hB.le
    linarith
  -- Equal interval counts, applying Lemma 3.1 in both directions.
  have hcount : ∀ x y, 1 ≤ x → intervalCount x y A = intervalCount x y B := by
    intro x y hx
    have hle1 : intervalCount x y A ≤ intervalCount x y B := by
      have hdeg := (interval_degeneration_factor (x := x) (y := y) hx (A := A) (S := {B})
        (c := fun _ => t) (by simp)
        (by
          intro B' hB'
          simp only [Finset.mem_singleton] at hB'
          subst hB'
          exact ht)
        (by simp [h])).1
      exact hdeg B (by simp)
    have hle2 : intervalCount x y B ≤ intervalCount x y A := by
      have hB' : prodPoly B = t⁻¹ • prodPoly A := by
        rw [h, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      have hdeg := (interval_degeneration_factor (x := x) (y := y) hx (A := B) (S := {A})
        (c := fun _ => t⁻¹) (by simp)
        (by
          intro A' hA'
          simp only [Finset.mem_singleton] at hA'
          subst hA'
          exact inv_pos.mpr ht)
        (by simp [hB'])).1
      exact hdeg A (by simp)
    exact le_antisymm hle1 hle2
  -- Hence the pairs agree.
  have hpairs : pairsOf A = pairsOf B :=
    pairsOf_eq_of_intervalCount_eq hcount
  -- The pair-factor parts of `A` and `B` agree.
  have hpairFilter : A.filter (fun f => 1 ≤ f.b)
      = B.filter (fun f => 1 ≤ f.b) := by
    apply eq_of_pairsOf_eq_of_all_pairs
    · intro f hf
      exact (Multiset.mem_filter.mp hf).2
    · intro f hf
      exact (Multiset.mem_filter.mp hf).2
    · have key : ∀ C : Multiset Factor,
          pairsOf (C.filter fun f => 1 ≤ f.b) = pairsOf C := by
        intro C
        unfold pairsOf
        rw [Multiset.filter_filter]
        congr 1
        apply Multiset.filter_congr
        intro f _
        omega
      rw [key A, key B]
      exact hpairs
  -- Cancel the (nonzero) pair product.
  have hsinglesProd :
      ((singlesOf A).map fun c => (MvPolynomial.X c : MvPolynomial ℕ ℝ)).prod
        = t • ((singlesOf B).map
            fun c => (MvPolynomial.X c : MvPolynomial ℕ ℝ)).prod := by
    have hdecompA : prodPoly A
        = prodPoly (A.filter fun f => 1 ≤ f.b)
          * prodPoly (A.filter fun f => f.b = 0) := by
      conv_lhs => rw [← filter_pair_add_singleton A]
      rw [prodPoly_add]
    have hdecompB : prodPoly B
        = prodPoly (B.filter fun f => 1 ≤ f.b)
          * prodPoly (B.filter fun f => f.b = 0) := by
      conv_lhs => rw [← filter_pair_add_singleton B]
      rw [prodPoly_add]
    rw [hdecompA, hdecompB, hpairFilter, ← mul_smul_comm] at h
    have hPne : prodPoly (B.filter fun f => 1 ≤ f.b) ≠ 0 :=
      prodPoly_ne_zero_of_evalFact _
    have hcancel := mul_left_cancel₀ hPne h
    rw [prodPoly_filter_singleton, prodPoly_filter_singleton] at hcancel
    exact hcancel
  -- Compare coefficients of the singleton monomials.
  rw [prod_map_X_eq_monomial, prod_map_X_eq_monomial] at hsinglesProd
  have hcoeff := congrArg
    (fun p : MvPolynomial ℕ ℝ => p.coeff (singlesOf A).toFinsupp) hsinglesProd
  simp only [smul_eq_C_mul, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff
  -- `hcoeff : 1 = t * (if (singlesOf A).toFinsupp = (singlesOf B).toFinsupp
  --   then 1 else 0)`
  have hexp : (singlesOf A).toFinsupp = (singlesOf B).toFinsupp := by
    by_contra hne
    rw [ite_eq_right hne] at hcoeff
    simp at hcoeff
  rw [ite_eq_left hexp, mul_one] at hcoeff
  have ht1 : t = 1 := hcoeff.symm
  have hsingles : singlesOf A = singlesOf B := by
    apply Multiset.ext.mpr
    intro c
    have hc := congrArg (fun e : ℕ →₀ ℕ => e c) hexp
    rwa [Multiset.toFinsupp_apply, Multiset.toFinsupp_apply] at hc
  exact ⟨eq_of_pairsOf_singlesOf_eq hpairs hsingles, ht1⟩

/-- **Lemma 2.1 (non-proportionality).**  If `A` and `B` have the same
total degree and `s_A = t • s_B`, then `A = B`. -/
theorem eq_of_prodPoly_eq_smul {A B : Multiset Factor} {t : ℝ}
    (_hdeg : totalDegree A = totalDegree B)
    (h : prodPoly A = t • prodPoly B) :
    A = B :=
  (eq_and_eq_one_of_prodPoly_eq_smul h).1

/-- **Lemma 2.1 (non-proportionality), `C t *` form.**  If `A` and `B`
have the same total degree and `s_A = C t * s_B`, then `A = B` and
`t = 1`. -/
theorem eq_and_eq_one_of_prodPoly_eq_C_mul {A B : Multiset Factor} {t : ℝ}
    (_hdeg : totalDegree A = totalDegree B)
    (h : prodPoly A = MvPolynomial.C t * prodPoly B) :
    A = B ∧ t = 1 := by
  rw [← smul_eq_C_mul] at h
  exact eq_and_eq_one_of_prodPoly_eq_smul h

end SchurCone
