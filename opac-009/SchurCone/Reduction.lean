module

public import SchurCone.Necessity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

/-!
# OPAC-009: reduction to a nested decomposition

Maximal-decomposition reduction (replacing the manuscript's Lemma 2.2
cone-generation step): if `s_A` is a positive combination of products
`s_B` with `B ≠ A` of the same total degree, then it is already a positive
combination of such products with `B` *nested*.

Proof: the coefficient vectors `c` indexed by the finitely many multisets
`B ≠ A` of total degree `N` satisfying `c ≥ 0` and `∑ c_B s_B = s_A` form a
nonempty compact set (boundedness and pointedness come from the positive
functional `L` of `SchurCone.Necessity`).  Maximise the objective
`Q(c) = ∑ c_B · (sum of squares of parts of B)` over it.  If some `B` in the
support of a maximiser were not nested, the White replacement
`s_B = s_{B'} + s_{B''}` (with `partsSqSum B' = partsSqSum B` and
`partsSqSum B'' > partsSqSum B`) would let us move the coefficient of `B`
onto `B'` and `B''`, strictly increasing `Q` — after rescaling by
`(1 - c_B)⁻¹` in the case that one of `B', B''` equals `A`, where
`c_B < 1` is forced by positivity of `L`.  Contradiction; hence the support
of a maximiser is nested.

The core theorem takes the replacement property as the hypothesis `hrepl`;
the wrapper `exists_nested_decomposition` discharges it from
`exists_replacement_of_not_nested` in `SchurCone.Necessity`
(`partsSqSum B' = partsSqSum B` by congruence from
`partsMultiset B' = partsMultiset B`).
-/

namespace SchurCone

open Finset MvPolynomial

/-! ### Finiteness of multisets of bounded total degree -/

private theorem card_le_totalDegree (B : Multiset Factor) :
    B.card ≤ totalDegree B := by
  induction B using Multiset.induction with
  | empty => simp
  | cons f B ih =>
    rw [Multiset.card_cons, totalDegree_cons]
    have := Factor.degree_pos f
    omega

private theorem finite_factors_le (n : ℕ) :
    {f : Factor | f.a ≤ n ∧ f.b ≤ n}.Finite := by
  apply Set.Finite.of_finite_image (f := fun f : Factor => (f.a, f.b))
  · apply Set.Finite.subset (Finset.finite_toSet (Finset.range (n + 1) ×ˢ Finset.range (n + 1)))
    rintro ⟨x, y⟩ ⟨f, hf, hxy⟩
    obtain ⟨hf1, hf2⟩ := hf
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    omega
  · intro f _ g _ h
    obtain ⟨a, b, ha, hb⟩ := f
    obtain ⟨a', b', ha', hb'⟩ := g
    change (a, b) = (a', b') at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

private theorem finite_totalDegree_le (n : ℕ) :
    {B : Multiset Factor | totalDegree B ≤ n}.Finite := by
  induction n with
  | zero =>
    apply Set.Finite.subset (Set.finite_singleton 0)
    intro B hB
    simp only [Set.mem_ofPred_eq] at hB
    have hcard : B.card = 0 :=
      Nat.eq_zero_of_le_zero (le_trans (card_le_totalDegree B) hB)
    simp [Multiset.card_eq_zero.mp hcard]
  | succ n ih =>
    refine Set.Finite.subset
      (s := {0} ∪ ⋃ f ∈ {f : Factor | f.a ≤ n + 1 ∧ f.b ≤ n + 1},
        (fun B' => f ::ₘ B') '' {B' : Multiset Factor | totalDegree B' ≤ n}) ?_ ?_
    · exact (Set.finite_singleton 0).union
        ((finite_factors_le (n + 1)).biUnion fun f _ => ih.image _)
    · intro B hB
      simp only [Set.mem_ofPred_eq] at hB
      by_cases hB0 : B = 0
      · simp [hB0]
      · obtain ⟨f, hf⟩ := Multiset.exists_mem_of_ne_zero hB0
        obtain ⟨B', rfl⟩ := Multiset.exists_cons_of_mem hf
        rw [totalDegree_cons] at hB
        have hdeg := Factor.degree_pos f
        have ha : f.a ≤ n + 1 := by
          have h1 : f.a ≤ f.degree := Nat.le_add_right f.a f.b
          omega
        have hb : f.b ≤ n + 1 := le_trans f.hb ha
        apply Set.mem_union_right
        refine Set.mem_biUnion ⟨ha, hb⟩ ⟨B', ?_, rfl⟩
        simp only [Set.mem_ofPred_eq]
        omega

/-! ### Coefficient vectors, the objective, and the feasible set -/

/-- Index type for a decomposition of `s_A` in degree `N`: multisets
`B ≠ A` of total degree `N`.  This is a finite type. -/
private abbrev Idx (N : ℕ) (A : Multiset Factor) :=
  {B : Multiset Factor // totalDegree B = N ∧ B ≠ A}

private noncomputable instance (N : ℕ) (A : Multiset Factor) :
    Fintype (Idx N A) :=
  (Set.Finite.subset (finite_totalDegree_le N)
    (s := {B : Multiset Factor | totalDegree B ≤ N})
    (t := {B : Multiset Factor | totalDegree B = N ∧ B ≠ A})
    (fun _B hB => le_of_eq hB.1)).fintype

/-- The linear combination `∑ x, c x • p x`. -/
private noncomputable def linComb {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial ℕ ℝ) (c : ι → ℝ) : MvPolynomial ℕ ℝ :=
  ∑ x, c x • p x

private theorem linComb_add {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial ℕ ℝ) (c d : ι → ℝ) :
    linComb p (c + d) = linComb p c + linComb p d := by
  simp [linComb, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem linComb_sub {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial ℕ ℝ) (c d : ι → ℝ) :
    linComb p (c - d) = linComb p c - linComb p d := by
  simp [linComb, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private theorem linComb_smul {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial ℕ ℝ) (a : ℝ) (c : ι → ℝ) :
    linComb p (a • c) = a • linComb p c := by
  simp [linComb, Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum]

private theorem linComb_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → MvPolynomial ℕ ℝ) (y : ι) (t : ℝ) :
    linComb p (Pi.single y t) = t • p y := by
  unfold linComb
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

private theorem L_linComb {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial ℕ ℝ) (c : ι → ℝ) :
    L (linComb p c) = ∑ x, c x * L (p x) := by
  simp [linComb, map_sum, smul_eq_mul]

/-- The objective `Q(c) = ∑ x, c x * w x`. -/
private noncomputable def obj {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (c : ι → ℝ) : ℝ :=
  ∑ x, c x * w x

private theorem obj_add {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (c d : ι → ℝ) :
    obj w (c + d) = obj w c + obj w d := by
  simp [obj, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem obj_sub {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (c d : ι → ℝ) :
    obj w (c - d) = obj w c - obj w d := by
  simp [obj, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem obj_smul {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (a : ℝ) (c : ι → ℝ) :
    obj w (a • c) = a * obj w c := by
  unfold obj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [Pi.smul_apply, smul_eq_mul]
  ring

private theorem obj_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (y : ι) (t : ℝ) :
    obj w (Pi.single y t) = t * w y := by
  unfold obj
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

private theorem obj_nonneg {ι : Type*} [Fintype ι]
    {w c : ι → ℝ} (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x) :
    0 ≤ obj w c :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hc x) (hw x)

private theorem single_le_obj {ι : Type*} [Fintype ι]
    {w c : ι → ℝ} (hc : ∀ x, 0 ≤ c x) (hw : ∀ x, 0 ≤ w x) (y : ι) :
    c y * w y ≤ obj w c :=
  Finset.single_le_sum (fun x _ => mul_nonneg (hc x) (hw x)) (Finset.mem_univ y)

private theorem single_nonneg {ι : Type*} [DecidableEq ι]
    {t : ℝ} (ht : 0 ≤ t) (y x : ι) : 0 ≤ (Pi.single y t : ι → ℝ) x := by
  by_cases h : x = y
  · subst h; simp [ht]
  · simp [h]

private theorem single_le_of_nonneg {ι : Type*} [DecidableEq ι]
    {c : ι → ℝ} (hc : ∀ x, 0 ≤ c x) (y x : ι) :
    (Pi.single y (c y) : ι → ℝ) x ≤ c x := by
  by_cases h : x = y
  · subst h; simp
  · have h0 : (Pi.single y (c y) : ι → ℝ) x = 0 := by
      simp [h]
    rw [h0]; exact hc x

/-- The feasible set of coefficient vectors for a decomposition of `s_A`. -/
private def feasible (N : ℕ) (A : Multiset Factor) : Set (Idx N A → ℝ) :=
  {c | (∀ B, 0 ≤ c B) ∧ linComb (fun B => prodPoly B.1) c = prodPoly A}

private theorem partsSqSum_pos_of_not_nested {B : Multiset Factor}
    (hB : ¬ Nested B) : 0 < partsSqSum B := by
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact hB (Multiset.pairwise_zero _)
  obtain ⟨f, hf⟩ := Multiset.exists_mem_of_ne_zero hB0
  have ha : f.a ∈ partsMultiset B := by
    unfold partsMultiset
    rw [Multiset.mem_bind]
    refine ⟨f, hf, ?_⟩
    unfold Factor.parts
    by_cases hb : f.b = 0 <;> simp [hb]
  have hle : f.a ^ 2 ≤ partsSqSum B := by
    unfold partsSqSum
    apply Multiset.le_sum_of_mem
    exact Multiset.mem_map.mpr ⟨f.a, ha, rfl⟩
  have hpos : 0 < f.a ^ 2 := pow_pos f.ha 2
  omega

/-! ### The reduction -/

/-- **Maximal-decomposition reduction.**  If `s_A` is a positive combination
of products `s_B` with `B ≠ A` of total degree `N`, then it is a positive
combination of such products with `B` nested.  The White replacement
property is the hypothesis `hrepl` (see the module docstring). -/
theorem exists_nested_decomposition_of_decomposition
    {N : ℕ} {A : Multiset Factor} (_hA : Nested A) (_hdegA : totalDegree A = N)
    (hrepl : ∀ B : Multiset Factor, ¬ Nested B → ∃ B' B'',
      totalDegree B' = totalDegree B ∧ totalDegree B'' = totalDegree B ∧
      prodPoly B = prodPoly B' + prodPoly B'' ∧
      partsSqSum B' = partsSqSum B ∧ partsSqSum B < partsSqSum B'')
    {S : Finset (Multiset Factor)} {c : Multiset Factor → ℝ}
    (hS : ∀ B ∈ S, totalDegree B = N ∧ B ≠ A ∧ 0 < c B)
    (hdecomp : prodPoly A = ∑ B ∈ S, c B • prodPoly B) :
    ∃ (S' : Finset (Multiset Factor)) (c' : Multiset Factor → ℝ),
      (∀ B ∈ S', totalDegree B = N ∧ B ≠ A ∧ Nested B ∧ 0 < c' B) ∧
      prodPoly A = ∑ B ∈ S', c' B • prodPoly B := by
  -- Abbreviations for the polynomials and weights.
  set p : Idx N A → MvPolynomial ℕ ℝ := fun B => prodPoly B.1 with hp
  set w : Idx N A → ℝ := fun B => (partsSqSum B.1 : ℝ) with hw
  have hw0 : ∀ B, 0 ≤ w B := fun B => by positivity
  -- The feasible set is nonempty: the given decomposition.
  have hFne : (feasible N A).Nonempty := by
    refine ⟨fun B => if B.1 ∈ S then c B.1 else 0, fun B => ?_, ?_⟩
    · by_cases h : B.1 ∈ S
      · simp only [h, ite_true]
        exact (hS B.1 h).2.2.le
      · simp only [h, ite_false, le_refl]
    · show linComb p _ = prodPoly A
      rw [hdecomp]
      unfold linComb
      calc ∑ B : Idx N A, (if B.1 ∈ S then c B.1 else 0) • p B
          = ∑ B ∈ Finset.univ.filter (fun B : Idx N A => B.1 ∈ S),
              c B.1 • prodPoly B.1 := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro B _
            by_cases h : B.1 ∈ S <;> simp [hp, h]
        _ = ∑ B ∈ S, c B • prodPoly B := by
            apply Finset.sum_bij (fun B _ => B.1)
            · intro B hB
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
              exact hB
            · intro B₁ _ B₂ _ h
              exact Subtype.ext h
            · intro B hB
              exact ⟨⟨B, (hS B hB).1, (hS B hB).2.1⟩,
                by simp [hB], rfl⟩
            · intro B _
              rfl
  -- The feasible set is closed: nonnegativity plus coefficient-wise
  -- finitely many (in fact, all) linear equations.
  have hFclosed : IsClosed (feasible N A) := by
    have e : feasible N A
        = (⋂ B, {c : Idx N A → ℝ | 0 ≤ c B})
          ∩ ⋂ e : ℕ →₀ ℕ, {c : Idx N A → ℝ |
              ∑ B, c B * (prodPoly B.1).coeff e = (prodPoly A).coeff e} := by
      ext c
      simp only [feasible, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun e => ?_⟩
        have h3 := congrArg (fun q => q.coeff e) h2
        simpa [linComb, hp, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_eq_mul] using h3
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        apply MvPolynomial.ext
        intro e
        simpa [linComb, hp, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, smul_eq_mul] using h2 e
    rw [e]
    apply IsClosed.inter
    · exact isClosed_iInter fun B =>
        isClosed_le continuous_const (continuous_apply B)
    · exact isClosed_iInter fun e =>
        isClosed_eq
          (continuous_finsetSum _ fun B _ =>
            (continuous_apply B).mul continuous_const)
          continuous_const
  -- The feasible set is compact: it is closed and bounded, the bound coming
  -- from applying `L`.
  have hFcompact : IsCompact (feasible N A) := by
    refine IsCompact.of_isClosed_subset
      (s := Set.pi Set.univ
        (fun B => Set.Icc 0 (L (prodPoly A) / L (prodPoly B.1))))
      (isCompact_univ_pi fun B => isCompact_Icc) hFclosed ?_
    intro c hc
    obtain ⟨hc0, hceq⟩ := hc
    rw [Set.mem_pi]
    intro B _
    refine ⟨hc0 B, ?_⟩
    have hL : ∑ B', c B' * L (prodPoly B'.1) = L (prodPoly A) := by
      have h3 := congrArg L hceq
      simpa [hp, L_linComb] using h3
    have hterm : c B * L (prodPoly B.1) ≤ L (prodPoly A) := by
      rw [← hL]
      exact Finset.single_le_sum
        (fun B' _ => mul_nonneg (hc0 B') (L_prodPoly_pos _).le)
        (Finset.mem_univ B)
    rw [le_div_iff₀ (L_prodPoly_pos _)]
    exact hterm
  -- Maximise the objective over the feasible set.
  have hobjcont : Continuous (obj w) := by
    unfold obj
    exact continuous_finsetSum _ fun B _ =>
      (continuous_apply B).mul continuous_const
  obtain ⟨cstar, hcstarF, hcstarMax⟩ :=
    hFcompact.exists_isMaxOn hFne hobjcont.continuousOn
  obtain ⟨hc0, hceq⟩ := hcstarF
  -- A perturbation contradicting maximality: any nonnegative `d` with
  -- `linComb p d = α • prodPoly A`, `α > 0`, and `obj w cstar < α⁻¹ * obj w d`
  -- rescales to a feasible vector beating the maximiser.
  have contra : ∀ (d : Idx N A → ℝ) (α : ℝ), (∀ x, 0 ≤ d x) → 0 < α →
      linComb p d = α • prodPoly A → obj w cstar < α⁻¹ * obj w d → False := by
    intro d α hd0 hα hdeq hobj
    have hdF : α⁻¹ • d ∈ feasible N A := by
      refine ⟨fun x => ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hα.le) (hd0 x)
      · show linComb p (α⁻¹ • d) = prodPoly A
        rw [linComb_smul, hdeq, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    have hle := isMaxOn_iff.mp hcstarMax _ hdF
    rw [obj_smul] at hle
    linarith
  -- Every member of the support of the maximiser is nested.
  have hsupp : ∀ B : Idx N A, 0 < cstar B → Nested B.1 := by
    intro B hBpos
    by_contra hBnn
    obtain ⟨B', B'', hdeg', hdeg'', hprod, hsq', hsq''⟩ := hrepl B.1 hBnn
    have hsqBpos : (0 : ℝ) < partsSqSum B.1 := by
      exact_mod_cast partsSqSum_pos_of_not_nested hBnn
    have hQpos : 0 < obj w cstar :=
      lt_of_lt_of_le (mul_pos hBpos hsqBpos) (single_le_obj hc0 hw0 B)
    have hB'ne : B' ≠ B.1 := by
      intro h
      rw [h] at hprod
      have h3 := congrArg L hprod
      simp only [map_add] at h3
      have h4 := L_prodPoly_pos B''
      linarith
    have hB''ne : B'' ≠ B.1 := by
      intro h
      rw [h] at hsq''
      exact lt_irrefl _ hsq''
    by_cases hcase : B' = A ∨ B'' = A
    · -- One of `B', B''` equals `A`; call the other one `C`.  Move the
      -- coefficient of `B` onto `C`, then rescale by `(1 - cstar B)⁻¹`.
      obtain ⟨C, hCdeg, hCA, hCneB, hprodC, hsqC⟩ :
          ∃ C, totalDegree C = N ∧ C ≠ A ∧ C ≠ B.1 ∧
            prodPoly B.1 = prodPoly C + prodPoly A ∧
            partsSqSum B.1 ≤ partsSqSum C := by
        rcases hcase with h | h
        · refine ⟨B'', hdeg''.trans B.2.1, ?_, hB''ne, ?_, hsq''.le⟩
          · intro hB''A
            rw [h] at hsq'
            rw [hB''A] at hsq''
            omega
          · rw [h, add_comm] at hprod
            exact hprod
        · refine ⟨B', hdeg'.trans B.2.1, ?_, hB'ne, ?_, hsq'.ge⟩
          · intro hB'A
            rw [hB'A] at hsq'
            rw [h] at hsq''
            omega
          · rw [h] at hprod
            exact hprod
      set Cidx : Idx N A := ⟨C, hCdeg, hCA⟩ with hCidx
      set d : Idx N A → ℝ :=
        cstar - Pi.single B (cstar B) + Pi.single Cidx (cstar B) with hd
      have hd0 : ∀ x, 0 ≤ d x := by
        intro x
        simp only [hd, Pi.add_apply, Pi.sub_apply]
        have h1 := single_le_of_nonneg hc0 B x
        have h2 := single_nonneg hBpos.le Cidx x
        linarith
      have hdeq : linComb p d = (1 - cstar B) • prodPoly A := by
        simp only [hd, linComb_add, linComb_sub, linComb_single, hceq, hp]
        show prodPoly A - cstar B • prodPoly B.1 + cstar B • prodPoly C
            = (1 - cstar B) • prodPoly A
        rw [hprodC, smul_add, sub_smul, one_smul]
        abel
      have hdC : cstar B ≤ d Cidx := by
        have hne : Cidx ≠ B := fun h => hCneB (congrArg Subtype.val h)
        simp only [hd, Pi.add_apply, Pi.sub_apply]
        have h1 : (Pi.single B (cstar B) : Idx N A → ℝ) Cidx = 0 := by
          simp [hne]
        have h2 : (Pi.single Cidx (cstar B) : Idx N A → ℝ) Cidx = cstar B := by simp
        rw [h1, h2]
        have := hc0 Cidx
        linarith
      have hα : 0 < 1 - cstar B := by
        have hLge : d Cidx * L (prodPoly C) ≤ L (linComb p d) := by
          rw [L_linComb]
          refine le_trans (Finset.single_le_sum
            (f := fun x => d x * L (p x))
            (fun x _ => mul_nonneg (hd0 x) (L_prodPoly_pos _).le)
            (Finset.mem_univ Cidx)) ?_
          rfl
        have h1 : cstar B * L (prodPoly C) ≤ L (linComb p d) :=
          le_trans (mul_le_mul_of_nonneg_right hdC (L_prodPoly_pos C).le) hLge
        rw [hdeq] at h1
        simp only [map_smul, smul_eq_mul] at h1
        have h2 : 0 < cstar B * L (prodPoly C) :=
          mul_pos hBpos (L_prodPoly_pos C)
        exact pos_of_mul_pos_left (lt_of_lt_of_le h2 h1) (L_prodPoly_pos A).le
      have hobjd : obj w cstar ≤ obj w d := by
        simp only [hd, obj_add, obj_sub, obj_single, hw]
        have hsqC' : (partsSqSum B.1 : ℝ) ≤ partsSqSum C := by
          exact_mod_cast hsqC
        nlinarith [mul_nonneg hBpos.le (sub_nonneg.mpr hsqC')]
      have hinv : 1 < (1 - cstar B)⁻¹ :=
        (one_lt_inv₀ hα).mpr (by linarith)
      have hobj : obj w cstar < (1 - cstar B)⁻¹ * obj w d :=
        lt_of_le_of_lt hobjd (by
          calc obj w d = 1 * obj w d := (one_mul _).symm
            _ < (1 - cstar B)⁻¹ * obj w d :=
                mul_lt_mul_of_pos_right hinv (lt_of_lt_of_le hQpos hobjd))
      exact contra d (1 - cstar B) hd0 hα hdeq hobj
    · -- Neither `B'` nor `B''` equals `A`: move the coefficient of `B` onto
      -- both, strictly increasing the objective.
      push Not at hcase
      obtain ⟨hB'A, hB''A⟩ := hcase
      set B'idx : Idx N A := ⟨B', hdeg'.trans B.2.1, hB'A⟩ with hB'idx
      set B''idx : Idx N A := ⟨B'', hdeg''.trans B.2.1, hB''A⟩ with hB''idx
      set d : Idx N A → ℝ := cstar - Pi.single B (cstar B)
        + Pi.single B'idx (cstar B) + Pi.single B''idx (cstar B) with hd
      have hd0 : ∀ x, 0 ≤ d x := by
        intro x
        simp only [hd, Pi.add_apply, Pi.sub_apply]
        have h1 := single_le_of_nonneg hc0 B x
        have h2 := single_nonneg hBpos.le B'idx x
        have h3 := single_nonneg hBpos.le B''idx x
        linarith
      have hdeq : linComb p d = (1 : ℝ) • prodPoly A := by
        simp only [hd, linComb_add, linComb_sub, linComb_single, hceq, hp]
        show prodPoly A - cstar B • prodPoly B.1 + cstar B • prodPoly B'
            + cstar B • prodPoly B'' = (1 : ℝ) • prodPoly A
        rw [hprod, smul_add, one_smul]
        abel
      have hobj : obj w cstar < (1 : ℝ)⁻¹ * obj w d := by
        simp only [hd, obj_add, obj_sub, obj_single, hw, inv_one, one_mul]
        have h1 : (partsSqSum B' : ℝ) = partsSqSum B.1 := by
          exact_mod_cast hsq'
        have h2 : (partsSqSum B.1 : ℝ) < partsSqSum B'' := by
          exact_mod_cast hsq''
        nlinarith [mul_pos hBpos (sub_pos.mpr h2)]
      exact contra d 1 hd0 one_pos hdeq hobj
  -- Restrict to the support of the maximiser.
  set S' : Finset (Multiset Factor) :=
    (Finset.univ.filter (fun B : Idx N A => 0 < cstar B)).image Subtype.val with hS'
  set c' : Multiset Factor → ℝ :=
    fun B => if h : totalDegree B = N ∧ B ≠ A then cstar ⟨B, h⟩ else 0 with hc'
  refine ⟨S', c', ?_, ?_⟩
  · intro B hB
    rw [hS'] at hB
    obtain ⟨Bidx, hBidx, rfl⟩ := Finset.mem_image.mp hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hBidx
    refine ⟨Bidx.2.1, Bidx.2.2, hsupp Bidx hBidx, ?_⟩
    show 0 < c' Bidx.1
    rw [hc']
    simp only [dite_eq_left Bidx.2]
    exact hBidx
  · have hsum : ∑ B ∈ Finset.univ.filter (fun B : Idx N A => 0 < cstar B),
          cstar B • prodPoly B.1
        = ∑ B, cstar B • prodPoly B.1 := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro B _ hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hB
      have h0 : cstar B = 0 := le_antisymm hB (hc0 B)
      simp [h0]
    calc prodPoly A = linComb p cstar := hceq.symm
      _ = ∑ B, cstar B • prodPoly B.1 := rfl
      _ = ∑ B ∈ Finset.univ.filter (fun B : Idx N A => 0 < cstar B),
            cstar B • prodPoly B.1 := hsum.symm
      _ = ∑ B ∈ S', c' B • prodPoly B := by
          rw [hS', Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro Bidx _
            congr 1
            show cstar Bidx = c' Bidx.1
            rw [hc']
            simp only [dite_eq_left Bidx.2]
          · intro x _ y _ h
            exact Subtype.ext h

/-- The reduction with the replacement hypothesis discharged by
`exists_replacement_of_not_nested` from `SchurCone.Necessity`
(`partsSqSum B' = partsSqSum B` by congruence from
`partsMultiset B' = partsMultiset B`). -/
theorem exists_nested_decomposition
    {N : ℕ} {A : Multiset Factor} (hA : Nested A) (hdegA : totalDegree A = N)
    {S : Finset (Multiset Factor)} {c : Multiset Factor → ℝ}
    (hS : ∀ B ∈ S, totalDegree B = N ∧ B ≠ A ∧ 0 < c B)
    (hdecomp : prodPoly A = ∑ B ∈ S, c B • prodPoly B) :
    ∃ (S' : Finset (Multiset Factor)) (c' : Multiset Factor → ℝ),
      (∀ B ∈ S', totalDegree B = N ∧ B ≠ A ∧ Nested B ∧ 0 < c' B) ∧
      prodPoly A = ∑ B ∈ S', c' B • prodPoly B := by
  refine exists_nested_decomposition_of_decomposition hA hdegA ?_ hS hdecomp
  intro B hB
  obtain ⟨B', B'', h1, h2, h3, h4, h5, -, -⟩ :=
    exists_replacement_of_not_nested hB
  exact ⟨B', B'', h1, h2, h3, by simp only [partsSqSum, h4], h5⟩

end SchurCone
