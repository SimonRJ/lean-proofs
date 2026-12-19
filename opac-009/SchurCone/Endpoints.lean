module

public import SchurCone.Interval

@[expose] public section

/-!
# Adapter between the `Factor` encoding and the pair encoding of §3–§4

`SchurCone/Interval.lean` proves Anderson's Lemma 3.1 (interval
degeneration) and Lemmas 4.1–4.3 (endpoint inequalities, endpoint
monomials, reconstruction) for pairs encoded as `(top, bottom) : ℕ × ℕ`
with singletons kept separately, in the namespace `SchurCone.Interval`.
This file restates those results in the `Factor` encoding of
`SchurCone/Basic.lean`, which is what the main assembly (§5) consumes.

## API summary

* `pairsOf A`, `singlesOf A`: split a factor multiset into its pairs
  `(a, b)`, `b ≥ 1`, and its singleton parts `a` (for `b = 0`).
  `prodPoly_eq_sBlock : prodPoly A = Interval.sBlock (pairsOf A) (singlesOf A)`.
* `topsOf A`, `bottomsOf A`: tops/bottoms of the pairs of `A`
  (equal to `Interval.tops (pairsOf A)` / `Interval.bottoms (pairsOf A)`
  by definition; `topsOf_of_all_pairs` rewrites them as `A.map Factor.a`
  when every factor is a pair).
* `intervalCount x y A = Interval.nI x y (pairsOf A)`, with
  `intervalCount_eq_card_filter` giving the Factor-level description
  `#{f ∈ A | x ≤ f.b ∧ f.a ≤ y}` for `1 ≤ x`.
* `intervalPoly x y A = Interval.Ppoly x y (pairsOf A)` (the polynomial
  `P_A` of Lemma 3.1) and `intervalConst x y A = Interval.Kconst …`
  (the positive constant `K_A`, positivity: `intervalConst_pos`).
  `intervalPoly_eq_endpointPoly_filter` identifies `intervalPoly x y A`
  with `endpointPoly` of the pairs of `A` inside `[x, y]`.
* `endpointPoly D = ∏ f ∈ D, (δ_{f.b} - δ_{f.a+1})` for a multiset `D`
  of pair factors; `expOf P = P.toFinsupp` is the exponent of `δ^P`
  (see `expOf_eq_sum_single`).
* `interval_degeneration_factor`: Lemma 3.1 in Factor encoding.
* `endpoint_inequalities_factor`: Lemma 4.1.  Note the form proved in
  `Interval.lean`: sum inequalities for bottoms/tops, with equality of
  sums forcing equality of the endpoint multisets (equivalent to, and
  what §5 consumes in place of, the sorted-list formulation).
* `coeff_endpointPoly_bottom`, `coeff_endpointPoly_top`: Lemma 4.2(1),(2).
  `coeff_endpointPoly_extremal`: the general extremal-weight form
  (mixed monomial `θ` of §5.2), with the preferred endpoint `ch f`
  allowed to depend on the factor `f`.
* `nestedPairs_pairsOf`: nestedness transfers to the pair encoding.
  `nested_eq_of_topsOf_bottomsOf_eq`: Lemma 4.3 (reconstruction) for
  nested multisets of pair factors; `pairsOf_eq_of_topsOf_bottomsOf_eq`
  is the version for the pair parts of arbitrary nested multisets.
-/

namespace SchurCone

/-! ## Splitting factors into pairs and singletons -/

/-- The pairs of `A`, as `(top, bottom)` pairs. -/
def pairsOf (A : Multiset Factor) : Multiset (ℕ × ℕ) :=
  (A.filter fun f => 1 ≤ f.b).map fun f => (f.a, f.b)

/-- The singleton parts of `A` (the `a` of each factor with `b = 0`). -/
def singlesOf (A : Multiset Factor) : Multiset ℕ :=
  (A.filter fun f => f.b = 0).map Factor.a

/-- Tops of the pairs of `A`. -/
def topsOf (A : Multiset Factor) : Multiset ℕ :=
  Interval.tops (pairsOf A)

/-- Bottoms of the pairs of `A`. -/
def bottomsOf (A : Multiset Factor) : Multiset ℕ :=
  Interval.bottoms (pairsOf A)

/-- `n_I(A)`: number of pairs of `A` inside `I = [x, y]`. -/
def intervalCount (x y : ℕ) (A : Multiset Factor) : ℕ :=
  Interval.nI x y (pairsOf A)

/-- `P_A(δ) = ∏_{(a,b) ∈ A_I} (δ_b - δ_{a+1})` from Lemma 3.1. -/
noncomputable def intervalPoly (x y : ℕ) (A : Multiset Factor) :
    MvPolynomial ℕ ℝ :=
  Interval.Ppoly x y (pairsOf A)

/-- The positive constant `K_A` from Lemma 3.1 (for the interval `[x, y]`). -/
noncomputable def intervalConst (x y : ℕ) (A : Multiset Factor) : ℝ :=
  Interval.Kconst x y (pairsOf A) (singlesOf A)

/-- `P_D(δ) = ∏_{f ∈ D} (δ_{f.b} - δ_{f.a+1})` for a multiset `D` of
pair factors (Lemma 4.2). -/
noncomputable def endpointPoly (D : Multiset Factor) : MvPolynomial ℕ ℝ :=
  (D.map fun f => (MvPolynomial.X f.b : MvPolynomial ℕ ℝ)
    - MvPolynomial.X (f.a + 1)).prod

/-- Exponent of the monomial `δ^P` for a multiset `P` of indices. -/
def expOf (P : Multiset ℕ) : ℕ →₀ ℕ :=
  P.toFinsupp

lemma expOf_eq_sum_single (P : Multiset ℕ) :
    expOf P = (P.map fun k => Finsupp.single k 1).sum :=
  Interval.expOf_eq_sum_single P

@[simp] lemma expOf_zero : expOf 0 = 0 := by simp [expOf]

lemma expOf_add (P Q : Multiset ℕ) : expOf (P + Q) = expOf P + expOf Q := by
  simp [expOf, Multiset.toFinsupp_add]

lemma mem_pairsOf {p : ℕ × ℕ} {A : Multiset Factor} :
    p ∈ pairsOf A ↔ ∃ f ∈ A, 1 ≤ f.b ∧ (f.a, f.b) = p := by
  simp [pairsOf, and_assoc]

lemma pairsOf_valid (A : Multiset Factor) :
    ∀ p ∈ pairsOf A, 1 ≤ p.2 ∧ p.2 ≤ p.1 := by
  intro p hp
  obtain ⟨f, -, hb, rfl⟩ := mem_pairsOf.mp hp
  exact ⟨hb, f.hb⟩

lemma singlesOf_pos (A : Multiset Factor) :
    ∀ c ∈ singlesOf A, 1 ≤ c := by
  intro c hc
  obtain ⟨f, -, rfl⟩ := Multiset.mem_map.mp hc
  exact f.ha

lemma card_pairsOf (A : Multiset Factor) :
    (pairsOf A).card = (A.filter fun f => 1 ≤ f.b).card := by
  simp [pairsOf]

lemma card_singlesOf (A : Multiset Factor) :
    (singlesOf A).card = (A.filter fun f => f.b = 0).card := by
  simp [singlesOf]

private lemma filter_singleton_eq (A : Multiset Factor) :
    A.filter (fun f => f.b = 0) = A.filter (fun f => ¬1 ≤ f.b) :=
  Multiset.filter_congr fun f _ => by omega

lemma filter_pair_add_singleton (A : Multiset Factor) :
    A.filter (fun f => 1 ≤ f.b) + A.filter (fun f => f.b = 0) = A := by
  rw [filter_singleton_eq]
  exact Multiset.filter_add_not (p := fun f => 1 ≤ f.b) A

lemma pairsOf_card_add_singlesOf_card (A : Multiset Factor) :
    (pairsOf A).card + (singlesOf A).card = A.card := by
  rw [card_pairsOf, card_singlesOf, ← Multiset.card_add,
    filter_pair_add_singleton]

lemma pairsOf_of_all_pairs {A : Multiset Factor}
    (hA : ∀ f ∈ A, 1 ≤ f.b) :
    pairsOf A = A.map fun f => (f.a, f.b) := by
  unfold pairsOf
  rw [Multiset.filter_eq_self.mpr hA]

lemma singlesOf_of_all_pairs {A : Multiset Factor}
    (hA : ∀ f ∈ A, 1 ≤ f.b) :
    singlesOf A = 0 := by
  unfold singlesOf
  rw [Multiset.filter_eq_nil.mpr]
  · simp
  · intro f hf
    have := hA f hf
    omega

lemma card_pairsOf_of_all_pairs {A : Multiset Factor}
    (hA : ∀ f ∈ A, 1 ≤ f.b) :
    (pairsOf A).card = A.card := by
  rw [pairsOf_of_all_pairs hA, Multiset.card_map]

lemma topsOf_eq (A : Multiset Factor) :
    topsOf A = (A.filter fun f => 1 ≤ f.b).map Factor.a := by
  simp [topsOf, Interval.tops, pairsOf, Multiset.map_map]

lemma bottomsOf_eq (A : Multiset Factor) :
    bottomsOf A = (A.filter fun f => 1 ≤ f.b).map Factor.b := by
  simp [bottomsOf, Interval.bottoms, pairsOf, Multiset.map_map]

lemma topsOf_of_all_pairs {A : Multiset Factor}
    (hA : ∀ f ∈ A, 1 ≤ f.b) :
    topsOf A = A.map Factor.a := by
  rw [topsOf_eq, Multiset.filter_eq_self.mpr hA]

lemma bottomsOf_of_all_pairs {A : Multiset Factor}
    (hA : ∀ f ∈ A, 1 ≤ f.b) :
    bottomsOf A = A.map Factor.b := by
  rw [bottomsOf_eq, Multiset.filter_eq_self.mpr hA]

lemma card_topsOf (A : Multiset Factor) :
    (topsOf A).card = (pairsOf A).card := by
  simp [topsOf, Interval.tops]

lemma card_bottomsOf (A : Multiset Factor) :
    (bottomsOf A).card = (pairsOf A).card := by
  simp [bottomsOf, Interval.bottoms]

/-! ## `prodPoly` as an `Interval.sBlock` -/

lemma h_eq_interval_h (k : ℕ) : h k = Interval.h k := by
  cases k with
  | zero => simp [Interval.h]
  | succ k => simp [h_succ, Interval.h]

lemma factorPoly_pair {f : Factor} (hf : 1 ≤ f.b) :
    factorPoly f = Interval.sPair f.a f.b := by
  unfold factorPoly Interval.sPair
  rw [ite_eq_right (by omega : ¬f.b = 0)]
  simp only [h_eq_interval_h]

lemma factorPoly_singleton {f : Factor} (hf : f.b = 0) :
    factorPoly f = Interval.h f.a := by
  unfold factorPoly
  rw [ite_eq_left hf, h_eq_interval_h]

/-- The Schur product `s_A` in the pair/singleton block encoding. -/
theorem prodPoly_eq_sBlock (A : Multiset Factor) :
    prodPoly A = Interval.sBlock (pairsOf A) (singlesOf A) := by
  conv_lhs => rw [← filter_pair_add_singleton A]
  rw [prodPoly_add]
  unfold Interval.sBlock
  congr 1
  · unfold prodPoly pairsOf
    rw [Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro f hf
    exact factorPoly_pair (Multiset.mem_filter.mp hf).2
  · unfold prodPoly singlesOf
    rw [Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro f hf
    exact factorPoly_singleton (Multiset.mem_filter.mp hf).2

/-! ## Interval counts and polynomials in Factor terms -/

/-- For `1 ≤ x`, the pairs of `A` inside `[x, y]` are exactly the
factors `f ∈ A` with `x ≤ f.b` and `f.a ≤ y` (singletons have `b = 0 < x`). -/
lemma intervalCount_eq_card_filter {x y : ℕ} (hx : 1 ≤ x)
    (A : Multiset Factor) :
    intervalCount x y A
      = (A.filter fun f => x ≤ f.b ∧ f.a ≤ y).card := by
  unfold intervalCount Interval.nI pairsOf
  rw [Multiset.filter_map, Multiset.card_map, Multiset.filter_filter]
  congr 1
  apply Multiset.filter_congr
  intro f _
  have hba := f.hb
  simp only [Function.comp_apply, Interval.inside]
  omega

/-- `P_A` for the interval `[x, y]` is the endpoint polynomial of the
pairs of `A` inside `[x, y]`. -/
lemma intervalPoly_eq_endpointPoly_filter {x y : ℕ} (hx : 1 ≤ x)
    (A : Multiset Factor) :
    intervalPoly x y A
      = endpointPoly (A.filter fun f => x ≤ f.b ∧ f.a ≤ y) := by
  unfold intervalPoly Interval.Ppoly pairsOf endpointPoly
  rw [Multiset.filter_map, Multiset.map_map, Multiset.filter_filter]
  have hfilter :
      A.filter (fun f => Interval.inside x y (f.a, f.b) ∧ 1 ≤ f.b)
        = A.filter (fun f => x ≤ f.b ∧ f.a ≤ y) := by
    apply Multiset.filter_congr
    intro f _
    have hba := f.hb
    simp only [Interval.inside]
    omega
  simp only [Function.comp_apply]
  rw [hfilter]

lemma endpointPoly_zero : endpointPoly 0 = 1 := by simp [endpointPoly]

lemma endpointPoly_cons (f : Factor) (D : Multiset Factor) :
    endpointPoly (f ::ₘ D)
      = ((MvPolynomial.X f.b : MvPolynomial ℕ ℝ) - MvPolynomial.X (f.a + 1))
        * endpointPoly D := by
  simp [endpointPoly]

lemma endpointPoly_add (D M : Multiset Factor) :
    endpointPoly (D + M) = endpointPoly D * endpointPoly M := by
  simp [endpointPoly, Multiset.map_add, Multiset.prod_add]

/-- If all factors of `D` are pairs inside `[x, y]`, then `P_D` for that
interval is the endpoint polynomial of `D`. -/
lemma intervalPoly_eq_endpointPoly_of_inside {x y : ℕ} (hx : 1 ≤ x)
    {D : Multiset Factor} (hD : ∀ f ∈ D, x ≤ f.b ∧ f.a ≤ y) :
    intervalPoly x y D = endpointPoly D := by
  rw [intervalPoly_eq_endpointPoly_filter hx,
    Multiset.filter_eq_self.mpr hD]

lemma intervalConst_pos (x y : ℕ) (A : Multiset Factor) :
    0 < intervalConst x y A :=
  Interval.Kconst_pos (pairsOf_valid A)

/-! ## Lemma 3.1 in Factor encoding -/

/-- **Anderson Lemma 3.1** (interval degeneration), Factor encoding.
If `s_A = ∑_{B ∈ S} c_B s_B` with `c_B > 0`, then every `B ∈ S` has at
least as many pairs inside `I = [x, y]` as `A`, and the endpoint
polynomials satisfy `K_A P_A = ∑_{B : n_I(B) = n_I(A)} c_B K_B P_B`,
with `K_A, K_B > 0` (`intervalConst_pos`).  No nestedness is assumed. -/
theorem interval_degeneration_factor {x y : ℕ} (hx : 1 ≤ x)
    {A : Multiset Factor}
    {S : Finset (Multiset Factor)} {c : Multiset Factor → ℝ}
    (hS : S.Nonempty) (hc : ∀ B ∈ S, 0 < c B)
    (hdecomp : prodPoly A = ∑ B ∈ S, c B • prodPoly B) :
    (∀ B ∈ S, intervalCount x y A ≤ intervalCount x y B)
    ∧ MvPolynomial.C (intervalConst x y A) * intervalPoly x y A
        = ∑ B ∈ S.filter (fun B => intervalCount x y B = intervalCount x y A),
            MvPolynomial.C (c B * intervalConst x y B) * intervalPoly x y B := by
  have hdecomp' : Interval.sBlock (pairsOf A) (singlesOf A)
      = ∑ B ∈ S, MvPolynomial.C (c B)
          * Interval.sBlock (pairsOf B) (singlesOf B) := by
    rw [← prodPoly_eq_sBlock, hdecomp]
    apply Finset.sum_congr rfl
    intro B _
    rw [MvPolynomial.smul_eq_C_mul, prodPoly_eq_sBlock]
  exact Interval.interval_degeneration hx (pairsOf_valid A) hS hc
    (fun B _ => pairsOf_valid B) hdecomp'

/-! ## Lemma 4.1 in Factor encoding -/

/-- **Anderson Lemma 4.1** (endpoint inequalities), Factor encoding, in
the sum form used in §5: if `D, M` consist of pairs inside `[w, u]`
(`1 ≤ w`, so `w ≤ f.b` already forces `f` to be a pair) with
`|M| = |D|` and `n_J(M) ≥ n_J(D)` for every subinterval `J ⊆ [w, u]`,
then the bottoms of `M` have sum at least those of `D`, the tops of `M`
have sum at most those of `D`, and equality in either sum forces
equality of the corresponding endpoint multisets. -/
theorem endpoint_inequalities_factor {w u : ℕ} (hw : 1 ≤ w)
    {D M : Multiset Factor}
    (hD : ∀ f ∈ D, w ≤ f.b ∧ f.a ≤ u)
    (hM : ∀ f ∈ M, w ≤ f.b ∧ f.a ≤ u)
    (hcard : M.card = D.card)
    (hI : ∀ x y, w ≤ x → x ≤ y → y ≤ u →
      intervalCount x y D ≤ intervalCount x y M) :
    ((bottomsOf D).sum ≤ (bottomsOf M).sum
      ∧ ((bottomsOf D).sum = (bottomsOf M).sum → bottomsOf D = bottomsOf M))
    ∧ ((topsOf M).sum ≤ (topsOf D).sum
      ∧ ((topsOf M).sum = (topsOf D).sum → topsOf M = topsOf D)) := by
  have hDb : ∀ f ∈ D, 1 ≤ f.b := fun f hf => le_trans hw (hD f hf).1
  have hMb : ∀ f ∈ M, 1 ≤ f.b := fun f hf => le_trans hw (hM f hf).1
  have hD' : ∀ p ∈ pairsOf D, w ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ u := by
    intro p hp
    obtain ⟨f, hf, -, rfl⟩ := mem_pairsOf.mp hp
    exact ⟨(hD f hf).1, f.hb, (hD f hf).2⟩
  have hM' : ∀ p ∈ pairsOf M, w ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ u := by
    intro p hp
    obtain ⟨f, hf, -, rfl⟩ := mem_pairsOf.mp hp
    exact ⟨(hM f hf).1, f.hb, (hM f hf).2⟩
  have hcard' : (pairsOf M).card = (pairsOf D).card := by
    rw [card_pairsOf_of_all_pairs hMb, card_pairsOf_of_all_pairs hDb, hcard]
  exact Interval.endpoint_inequalities hw hD' hM' hcard' hI

/-! ## Lemma 4.2 in Factor encoding

The `Interval` versions are indexed by `Fin m`; we enumerate the factor
multiset by a list to convert. -/

private lemma univ_val_map_get {β : Type*} (L : List Factor)
    (g : Factor → β) :
    Finset.univ.val.map (fun i : Fin L.length => g (L.get i))
      = (↑L : Multiset Factor).map g := by
  simp [Multiset.map_coe]

private lemma sum_get_eq {β : Type*} [AddCommMonoid β] (L : List Factor)
    (g : Factor → β) :
    (∑ i : Fin L.length, g (L.get i)) = ((↑L : Multiset Factor).map g).sum := by
  simp [Multiset.map_coe]

private lemma prod_get_eq {β : Type*} [CommMonoid β] (L : List Factor)
    (g : Factor → β) :
    (∏ i : Fin L.length, g (L.get i)) = ((↑L : Multiset Factor).map g).prod := by
  simp [Multiset.map_coe]

private lemma endpointPoly_coe_list (L : List Factor) :
    endpointPoly ↑L
      = ∏ i : Fin L.length,
          ((MvPolynomial.X (L.get i).b : MvPolynomial ℕ ℝ)
            - MvPolynomial.X ((L.get i).a + 1)) := by
  rw [prod_get_eq L (fun f => (MvPolynomial.X f.b : MvPolynomial ℕ ℝ)
    - MvPolynomial.X (f.a + 1))]
  rfl

/-- **Anderson Lemma 4.2(1)**: if the bottoms of `D` have sum at most
those of the pair multiset `M`, the coefficient of `δ^{β(D)}` in `P_M`
is `1` if `β(D) = β(M)` and `0` otherwise. -/
theorem coeff_endpointPoly_bottom {D M : Multiset Factor}
    (hM : ∀ f ∈ M, 1 ≤ f.b)
    (hsum : (bottomsOf D).sum ≤ (bottomsOf M).sum) :
    (endpointPoly M).coeff (expOf (bottomsOf D))
      = if bottomsOf D = bottomsOf M then 1 else 0 := by
  obtain ⟨L, rfl⟩ : ∃ L : List Factor, (↑L : Multiset Factor) = M :=
    Quotient.exists_rep M
  have hbot : bottomsOf (↑L : Multiset Factor) = (↑L : Multiset Factor).map Factor.b :=
    bottomsOf_of_all_pairs hM
  have h := Interval.coeff_bottom (a := fun i : Fin L.length => (L.get i).a)
    (b := fun i : Fin L.length => (L.get i).b)
    (fun i => (L.get i).hb) (D := bottomsOf D)
    (by rwa [sum_get_eq, ← hbot])
  rw [endpointPoly_coe_list]
  rw [univ_val_map_get, ← hbot] at h
  exact h

/-- **Anderson Lemma 4.2(2)**: if the tops of the pair multiset `M` have
sum at most those of `D`, and `|τ(D)| = |M|`, the coefficient of
`δ^{τ(D)+1}` in `P_M` is `(-1)^|M|` if `τ(D) = τ(M)` and `0` otherwise. -/
theorem coeff_endpointPoly_top {D M : Multiset Factor}
    (hM : ∀ f ∈ M, 1 ≤ f.b)
    (hcard : (topsOf D).card = M.card)
    (hsum : (topsOf M).sum ≤ (topsOf D).sum) :
    (endpointPoly M).coeff (expOf ((topsOf D).map (· + 1)))
      = if topsOf D = topsOf M then (-1 : ℝ) ^ M.card else 0 := by
  obtain ⟨L, rfl⟩ : ∃ L : List Factor, (↑L : Multiset Factor) = M :=
    Quotient.exists_rep M
  have htop : topsOf (↑L : Multiset Factor) = (↑L : Multiset Factor).map Factor.a :=
    topsOf_of_all_pairs hM
  have hcard' : (topsOf D).card = L.length := by
    simpa using hcard
  have h := Interval.coeff_top (a := fun i : Fin L.length => (L.get i).a)
    (b := fun i : Fin L.length => (L.get i).b)
    (fun i => (L.get i).hb) (D := topsOf D) hcard'
    (by rwa [sum_get_eq, ← htop])
  rw [endpointPoly_coe_list]
  rw [univ_val_map_get, ← htop] at h
  -- The `if` conditions agree since `· + 1` is injective on multisets,
  -- and `M.card = L.length`.
  have hiff : ((topsOf D).map (· + 1) = (topsOf (↑L : Multiset Factor)).map (· + 1))
      ↔ topsOf D = topsOf (↑L : Multiset Factor) :=
    ⟨fun hh => Multiset.map_injective (fun x y hxy => by omega) hh,
     fun hh => by rw [hh]⟩
  rw [if_congr hiff rfl rfl] at h
  exact h

/-- **Extremal-weight coefficient lemma** (general form of Lemma 4.2,
for the mixed monomial of §5.2): for a pair multiset `M`, a weight
`w : ℕ → ℤ`, and a preferred endpoint `ch f ∈ {f.b, f.a + 1}` of
strictly smaller weight than the other endpoint, any monomial of weight
at most `∑_{f ∈ M} w (ch f)` has coefficient in `P_M` equal to the sign
`∏_{f ∈ M} (if ch f = f.b then 1 else -1)` if it is the preferred
monomial `δ^{ch(M)}`, and `0` otherwise. -/
theorem coeff_endpointPoly_extremal {M : Multiset Factor}
    (hM : ∀ f ∈ M, 1 ≤ f.b)
    {w : ℕ → ℤ} {ch : Factor → ℕ}
    (hch : ∀ f ∈ M, ch f = f.b ∨ ch f = f.a + 1)
    (hw : ∀ f ∈ M, w (ch f) < w (if ch f = f.b then f.a + 1 else f.b))
    {e : ℕ →₀ ℕ}
    (he : Interval.wt w e ≤ (M.map fun f => w (ch f)).sum) :
    (endpointPoly M).coeff e
      = if e = expOf (M.map ch)
        then (M.map fun f => if ch f = f.b then (1 : ℝ) else -1).prod
        else 0 := by
  obtain ⟨L, rfl⟩ : ∃ L : List Factor, (↑L : Multiset Factor) = M :=
    Quotient.exists_rep M
  have hmem : ∀ i : Fin L.length, L.get i ∈ (↑L : Multiset Factor) :=
    fun i => Multiset.mem_coe.mpr (List.get_mem L i)
  have h := Interval.coeff_extremal (a := fun i : Fin L.length => (L.get i).a)
    (b := fun i : Fin L.length => (L.get i).b)
    (fun i => (L.get i).hb) (w := w) (ch := fun i => ch (L.get i))
    (fun i => hch _ (hmem i)) (fun i => hw _ (hmem i)) (e := e)
    (by rw [sum_get_eq L (fun f => w (ch f))]; exact he)
  rw [endpointPoly_coe_list, h]
  congr 1
  · -- exponent of the preferred monomial
    rw [Interval.sum_single_eq_expOf_map, univ_val_map_get]
    rfl
  · rw [prod_get_eq L (fun f => if ch f = f.b then (1 : ℝ) else -1)]

/-! ## Lemma 4.3 in Factor encoding -/

/-- Nestedness transfers to the pair encoding: the pairs of a nested
multiset form a nested pair multiset (singletons are discarded). -/
theorem nestedPairs_pairsOf {A : Multiset Factor} (hA : Nested A) :
    Interval.nestedPairs (pairsOf A) := by
  intro p hp q hq hlt
  obtain ⟨f, hf, hfb, rfl⟩ := mem_pairsOf.mp hp
  obtain ⟨g, hg, hgb, rfl⟩ := mem_pairsOf.mp hq
  obtain ⟨h1, h2, h3⟩ := hlt
  have hne : f ≠ g := by
    rintro rfl
    omega
  have hsymm : Std.Symm (fun x y : Factor => ¬Interlace x y) :=
    ⟨fun {x y} h hi => h (interlace_symm.mp hi)⟩
  have hnot : ¬Interlace f g :=
    @Multiset.Pairwise.forall _ _ _ hsymm hA _ hf _ hg hne
  apply hnot
  unfold Interlace
  rw [ite_eq_right (by omega : ¬(f.b = 0 ∧ g.b = 0)),
    ite_eq_right (by omega : ¬f.b = 0), ite_eq_right (by omega : ¬g.b = 0)]
  exact Or.inl ⟨h1, h2, h3⟩

private lemma factor_pair_injective :
    Function.Injective (fun f : Factor => (f.a, f.b)) := by
  intro f g h
  cases f
  cases g
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- A multiset of pair factors is determined by its pairs. -/
lemma eq_of_pairsOf_eq_of_all_pairs {D M : Multiset Factor}
    (hD : ∀ f ∈ D, 1 ≤ f.b) (hM : ∀ f ∈ M, 1 ≤ f.b)
    (h : pairsOf D = pairsOf M) : D = M := by
  rw [pairsOf_of_all_pairs hD, pairsOf_of_all_pairs hM] at h
  exact Multiset.map_injective factor_pair_injective h

/-- **Anderson Lemma 4.3** (reconstruction), pair parts version: the
pairs of a nested multiset are determined by their tops and bottoms. -/
theorem pairsOf_eq_of_topsOf_bottomsOf_eq {A B : Multiset Factor}
    (hA : Nested A) (hB : Nested B)
    (htops : topsOf A = topsOf B)
    (hbottoms : bottomsOf A = bottomsOf B) :
    pairsOf A = pairsOf B :=
  Interval.nestedPairs_eq_of_tops_bottoms_eq
    (nestedPairs_pairsOf hA) (nestedPairs_pairsOf hB)
    (pairsOf_valid A) (pairsOf_valid B) htops hbottoms

/-- **Anderson Lemma 4.3** (reconstruction): a nested multiset of pair
factors is determined by its tops and its bottoms. -/
theorem nested_eq_of_topsOf_bottomsOf_eq {D M : Multiset Factor}
    (hD : Nested D) (hM : Nested M)
    (hDp : ∀ f ∈ D, 1 ≤ f.b) (hMp : ∀ f ∈ M, 1 ≤ f.b)
    (htops : topsOf D = topsOf M)
    (hbottoms : bottomsOf D = bottomsOf M) :
    D = M :=
  eq_of_pairsOf_eq_of_all_pairs hDp hMp
    (pairsOf_eq_of_topsOf_bottomsOf_eq hD hM htops hbottoms)

end SchurCone
