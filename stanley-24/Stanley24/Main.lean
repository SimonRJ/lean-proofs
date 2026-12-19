module

public import Stanley24.Ferrers
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-!
# Stanley Problem 24: the monotone column permanent

For a real matrix `A` with weakly monotone columns, `per(zⱼ + aᵢⱼ)` is real
stable (Brändén–Haglund–Visontai–Wagner), and in particular
`per(xJ + A)` has only real zeros (Stanley, *Positivity Problems and
Conjectures in Algebraic Combinatorics*, Problem 24).

Proof structure: the Ferrers case (`Stanley24.Ferrers`) gives stability for
monotone `{0,1}`-columns after specialising row variables at `1` and
inverting `yⱼ = 1 + zⱼ⁻¹`; then columns are replaced one at a time by the
columns of `A`, using that admissible columns form a convex cone pointwise
(the derivative-ratio argument), with threshold columns and `-1` as
generators and Abel summation for a decreasing column.
-/

namespace Stanley24

open Finset MvPolynomial

/-- The multivariate column permanent `per(zⱼ + aᵢⱼ)`. -/
noncomputable def columnPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  Matrix.permanent (fun i j ↦ MvPolynomial.X j + MvPolynomial.C (A i j))

theorem aeval_columnPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℂ) :
    MvPolynomial.aeval z (columnPoly A) =
      Matrix.permanent (fun i j ↦ z j + A i j) := by
  rw [columnPoly, aeval_permanent (M := fun i j ↦ MvPolynomial.X j + MvPolynomial.C (A i j))]
  congr 1
  funext i j
  simp

/-- The column permanent is affine in each variable. -/
theorem affineIn_columnPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    AffineIn j (columnPoly A) := by
  apply affineIn_permanent_column' j
  · intro i
    exact affineIn_add (affineIn_X j j) (affineIn_C j _)
  · intro r c hc
    exact independentIn_add (independentIn_X_of_ne hc) (independentIn_C j _)
  · intro r c hc
    simp [MvPolynomial.pderiv_X, hc]

/-- Ferrers case of the multivariate theorem: if `A` is Ferrers, then
`per(zⱼ + aᵢⱼ)` is real stable.  Specialise the row variables of `per B(A)`
at `1`, then substitute `yⱼ = 1 + zⱼ⁻¹`. -/
theorem stableOn_columnPoly_of_isFerrers {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsFerrers A) : StableOn Set.univ (columnPoly A) := by
  -- The specialised polynomial `C(y) = per(aᵢⱼ yⱼ + 1 - aᵢⱼ)`.
  set Cpoly : MvPolynomial (Fin n) ℝ :=
    Matrix.permanent (fun i j ↦ if A i j = 1 then MvPolynomial.X j else 1) with hCpoly
  have hC_stable : StableOn Set.univ Cpoly := by
    -- Specialise row variables of `ferrersPoly A` at `1`.
    set T : Finset (Fin n ⊕ Fin n) := Finset.univ.image Sum.inl with hT
    set g : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
      MvPolynomial.aeval (fun w ↦ if w ∈ T then MvPolynomial.C (1 : ℝ)
        else MvPolynomial.X w) (ferrersPoly A) with hg
    have hg0 : g ≠ 0 := by
      intro hzero
      have heval : MvPolynomial.aeval (fun _ ↦ (1 : ℂ)) g = (n.factorial : ℂ) := by
        rw [hg, aeval_aeval]
        have hfun : (fun w ↦ MvPolynomial.aeval (fun _ ↦ (1 : ℂ))
            (if w ∈ T then MvPolynomial.C (1 : ℝ) else MvPolynomial.X w)) =
            fun _ ↦ (1 : ℂ) := by
          funext w
          by_cases hw : w ∈ T <;> simp [hw]
        rw [hfun, ferrersPoly, aeval_permanent]
        have hmat : (fun i j ↦ MvPolynomial.aeval (fun _ ↦ (1 : ℂ))
            (ferrersMatrix A i j)) = fun _ _ ↦ (1 : ℂ) := by
          funext i j
          by_cases h : A i j = 1 <;> simp [ferrersMatrix_apply, h]
        rw [hmat, permanent_ones]
      rw [hzero] at heval
      simp only [map_zero] at heval
      exact (by exact_mod_cast Nat.factorial_ne_zero n : (n.factorial : ℂ) ≠ 0) heval.symm
    obtain ⟨hg_stable, -⟩ := stableOn_specialize_finset (stableOn_ferrersPoly A hA)
      (T := T) (fun i _ ↦ Set.mem_univ i)
      (fun i _ ↦ affineIn_ferrersPoly A i) (a := fun _ ↦ 1) hg0
    intro y hy
    -- Evaluate `g` at `(1, y)` to get `C(y)`.
    have heval : MvPolynomial.aeval y Cpoly =
        MvPolynomial.aeval (Sum.elim (fun _ ↦ 1) y) g := by
      rw [hg, aeval_aeval]
      have hfun : (fun w ↦ MvPolynomial.aeval (Sum.elim (fun _ ↦ (1 : ℂ)) y)
          (if w ∈ T then MvPolynomial.C (1 : ℝ) else MvPolynomial.X w)) =
          Sum.elim (fun _ ↦ (1 : ℂ)) y := by
        funext w
        cases w with
        | inl i => simp [hT]
        | inr j => simp [hT]
      rw [hfun, ferrersPoly, aeval_permanent, hCpoly,
        aeval_permanent (M := fun i j ↦ if A i j = 1 then MvPolynomial.X j else 1)]
      congr 1
      funext i j
      by_cases h : A i j = 1 <;> simp [ferrersMatrix_apply, h]
    rw [heval]
    apply hg_stable
    intro w hw
    obtain ⟨-, hwT⟩ := hw
    cases w with
    | inl i =>
      exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hwT
    | inr j => exact hy j (Set.mem_univ j)
  -- Inversion `yⱼ = 1 + zⱼ⁻¹`.
  intro z hz
  set y : Fin n → ℂ := fun j ↦ 1 + (z j)⁻¹ with hy
  have hz0 : ∀ j, z j ≠ 0 := fun j h ↦ by
    have him := hz j (Set.mem_univ j)
    rw [h] at him
    simp at him
  have hC_ne : MvPolynomial.aeval y Cpoly ≠ 0 := by
    intro hzero
    have hconj := hC_stable (fun j ↦ starRingEnd ℂ (y j)) (fun j _ ↦ by
      have him : (y j).im < 0 := by
        rw [hy]
        simp only [Complex.add_im, Complex.one_im, Complex.inv_im, zero_add]
        have h1 := hz j (Set.mem_univ j)
        have h2 : (0 : ℝ) < Complex.normSq (z j) := Complex.normSq_pos.mpr (hz0 j)
        exact div_neg_of_neg_of_pos (by linarith) h2
      simp [Complex.conj_im, him])
    rw [aeval_conj, hzero] at hconj
    simp at hconj
  have heval : MvPolynomial.aeval z (columnPoly A) =
      (∏ j, z j) * MvPolynomial.aeval y Cpoly := by
    rw [aeval_columnPoly, hCpoly,
      aeval_permanent (M := fun i j ↦ if A i j = 1 then MvPolynomial.X j else 1),
      ← permanent_col_mul z
        (fun i j ↦ MvPolynomial.aeval y (if A i j = 1 then MvPolynomial.X j else 1))]
    congr 1
    funext i j
    rcases hA.1 i j with h | h
    · simp [h, hy]
    · simp only [h, ite_true, MvPolynomial.aeval_X, hy]
      field_simp [hz0 j]
      simp
  rw [heval]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hz0 j) hC_ne


/-- Monotone `{0,1}`-columns: sorting columns by their number of ones gives
a Ferrers matrix, so the column permanent is stable. -/
theorem stableOn_columnPoly_of_monotone01 {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (h01 : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hdec : ∀ j i k, i ≤ k → B k j ≤ B i j) :
    StableOn Set.univ (columnPoly B) := by
  set c : Fin n → ℕ := fun j ↦ (Finset.univ.filter (fun i ↦ B i j = 1)).card with hc
  set π := Tuple.sort c with hπ
  have hB' : IsFerrers (B.submatrix id π) := by
    refine ⟨fun i j ↦ h01 i (π j), fun j i k hik ↦ hdec (π j) i k hik,
      fun i j k hjk ↦ ?_⟩
    -- If `B i (π j) = 1` and `B i (π k) = 0`, then `c (π j) > c (π k)`,
    -- contradicting sortedness.
    rcases h01 i (π j) with h | h
    · rcases h01 i (π k) with h' | h' <;> simp [Matrix.submatrix, h, h']
    · rcases h01 i (π k) with h' | h'
      · exfalso
        have hge : i.val + 1 ≤ c (π j) := by
          rw [hc]
          have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun r ↦ B r (π j) = 1) := by
            intro r hr
            rw [Finset.mem_Iic] at hr
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
            rcases h01 r (π j) with h0 | h1
            · have hle := hdec (π j) r i hr
              rw [h, h0] at hle
              norm_num at hle
            · exact h1
          calc i.val + 1 = (Finset.Iic i).card := (Fin.card_Iic i).symm
            _ ≤ _ := Finset.card_le_card hsub
        have hle : c (π k) ≤ i.val := by
          rw [hc]
          have hsub : Finset.univ.filter (fun r ↦ B r (π k) = 1) ⊆ Finset.Iio i := by
            intro r hr
            rw [Finset.mem_filter] at hr
            rw [Finset.mem_Iio]
            by_contra hri
            push Not at hri
            have hle := hdec (π k) i r hri
            rw [h', hr.2] at hle
            norm_num at hle
          calc _ ≤ (Finset.Iio i).card := Finset.card_le_card hsub
            _ = i.val := Fin.card_Iio i
        have hmono := Tuple.monotone_sort c hjk
        rw [← hπ] at hmono
        simp only [Function.comp_apply] at hmono
        omega
      · simp [Matrix.submatrix, h, h']
  have hstable := stableOn_columnPoly_of_isFerrers (B.submatrix id π) hB'
  intro z hz
  have h := hstable (z ∘ π) (fun j _ ↦ hz _ (Set.mem_univ _))
  simp only [aeval_columnPoly] at h ⊢
  have hmat : (fun i j ↦ (z ∘ π) j + (B.submatrix id π) i j) =
      Matrix.submatrix (fun i j ↦ z j + B i j) id π := rfl
  rw [hmat, Matrix.permanent_permute_rows π (fun i j ↦ z j + B i j)] at h
  exact h


/-- **Column replacement.** If replacing column `j` by any monotone
`{0,1}`-column gives a stable column permanent, and column `j` of `B` is
weakly decreasing, then `columnPoly B` is stable.  Pointwise, admissible
columns form a convex cone: threshold columns and `-1` are generators, and
a decreasing column is a nonnegative combination of thresholds up to a
multiple of the all-ones column (Abel summation). -/
theorem stableOn_columnPoly_replace {m : ℕ} {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {j : Fin (m + 1)} (hdec : ∀ i k, i ≤ k → B k j ≤ B i j)
    (hgen : ∀ u : Fin (m + 1) → ℝ, (∀ i, u i = 0 ∨ u i = 1) →
      (∀ i k, i ≤ k → u k ≤ u i) →
      StableOn Set.univ (columnPoly (Matrix.updateCol B j u))) :
    StableOn Set.univ (columnPoly B) := by
  -- Minor polynomials deleting row `i` and column `j`.
  set minorPoly : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℝ := fun i ↦
    Matrix.permanent (fun r c ↦ MvPolynomial.X (j.succAbove c) +
      MvPolynomial.C (B (i.succAbove r) (j.succAbove c))) with hminorPoly
  set G : MvPolynomial (Fin (m + 1)) ℝ := ∑ i, minorPoly i with hG
  have heval : ∀ (u : Fin (m + 1) → ℝ) (z : Fin (m + 1) → ℂ),
      MvPolynomial.aeval z (columnPoly (Matrix.updateCol B j u)) =
        z j * MvPolynomial.aeval z G +
          ∑ i, (u i : ℂ) * MvPolynomial.aeval z (minorPoly i) := by
    intro u z
    have hpoly : columnPoly (Matrix.updateCol B j u) =
        ∑ i, (MvPolynomial.X j + MvPolynomial.C (u i)) * minorPoly i := by
      rw [columnPoly, permanent_expand_column (fun a b ↦ MvPolynomial.X b + MvPolynomial.C (Matrix.updateCol B j u a b)) j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hentry : MvPolynomial.X j +
            MvPolynomial.C (Matrix.updateCol B j u i j) =
          MvPolynomial.X j + MvPolynomial.C (u i) := by
        simp [Matrix.updateCol_apply]
      have hminor : Matrix.submatrix
            (fun a b ↦ MvPolynomial.X b +
              MvPolynomial.C (Matrix.updateCol B j u a b)) i.succAbove j.succAbove =
          fun r c ↦ MvPolynomial.X (j.succAbove c) +
            MvPolynomial.C (B (i.succAbove r) (j.succAbove c)) := by
        funext r c
        simp [Matrix.submatrix, Matrix.updateCol_apply, Fin.succAbove_ne j c]
      rw [hentry, hminor]
    rw [hpoly]
    simp only [map_sum, map_mul, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    rw [hG, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show algebraMap ℝ ℂ (u i) = ((u i : ℝ) : ℂ) from rfl]
    ring
  have hindep_minor : ∀ (i : Fin (m + 1)) (z : Fin (m + 1) → ℂ) (t : ℂ),
      MvPolynomial.aeval (Function.update z j t) (minorPoly i) =
        MvPolynomial.aeval z (minorPoly i) := by
    intro i z t
    rw [hminorPoly]
    simp only []
    rw [aeval_permanent (M := fun r c ↦ MvPolynomial.X (j.succAbove c) +
        MvPolynomial.C (B (i.succAbove r) (j.succAbove c))),
      aeval_permanent (M := fun r c ↦ MvPolynomial.X (j.succAbove c) +
        MvPolynomial.C (B (i.succAbove r) (j.succAbove c)))]
    congr 1
    funext r c
    simp [Function.update_of_ne (Fin.succAbove_ne j c)]
  intro z hz
  have hzS : ∀ i, 0 < (z i).im := fun i ↦ hz i (Set.mem_univ i)
  have hzj : z j ≠ 0 := fun h ↦ by
    have him := hzS j
    rw [h] at him
    simp at him
  have hG_ne : MvPolynomial.aeval z G ≠ 0 := by
    have h0 := hgen (fun _ ↦ 0) (by simp) (by simp) z hz
    rw [heval] at h0
    simp at h0
    exact h0.2
  -- Generator columns give a sign condition.
  have hgen_im : ∀ u : Fin (m + 1) → ℝ,
      StableOn Set.univ (columnPoly (Matrix.updateCol B j u)) →
      0 ≤ ((∑ i, (u i : ℂ) * MvPolynomial.aeval z (minorPoly i)) /
        MvPolynomial.aeval z G).im := by
    intro u hu
    by_contra hneg
    push Not at hneg
    set w : ℂ := -((∑ i, (u i : ℂ) * MvPolynomial.aeval z (minorPoly i)) /
      MvPolynomial.aeval z G) with hw
    have hroot : MvPolynomial.aeval (Function.update z j w)
        (columnPoly (Matrix.updateCol B j u)) = 0 := by
      rw [heval]
      have hG' : MvPolynomial.aeval (Function.update z j w) G =
          MvPolynomial.aeval z G := by
        rw [hG, map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hindep_minor i z w
      have hH' : (∑ i, (u i : ℂ) *
            MvPolynomial.aeval (Function.update z j w) (minorPoly i)) =
          ∑ i, (u i : ℂ) * MvPolynomial.aeval z (minorPoly i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hindep_minor i z w]
      rw [hG', hH', Function.update_self, hw]
      field_simp
      simp
    exact hu (Function.update z j w) (fun i _ ↦ by
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self]
        simp [hw, hneg]
      · rw [Function.update_of_ne hij]
        exact hzS i) hroot
  -- Normalised cofactors.
  set c : Fin (m + 1) → ℂ := fun i ↦
    MvPolynomial.aeval z (minorPoly i) / MvPolynomial.aeval z G with hc
  have hgen_im' : ∀ u : Fin (m + 1) → ℝ,
      StableOn Set.univ (columnPoly (Matrix.updateCol B j u)) →
      0 ≤ (∑ i, (u i : ℂ) * c i).im := by
    intro u hu
    have h := hgen_im u hu
    have heq : (∑ i, (u i : ℂ) * MvPolynomial.aeval z (minorPoly i)) /
          MvPolynomial.aeval z G = ∑ i, (u i : ℂ) * c i := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hc]; ring
    rwa [heq] at h
  -- Threshold generators.
  have hthreshold : ∀ t : ℕ, t < m + 1 →
      0 ≤ (∑ s ∈ Finset.range (t + 1),
        (if h : s < m + 1 then c ⟨s, h⟩ else 0)).im := by
    intro t ht
    have h := hgen_im' (fun i ↦ if i.val ≤ t then 1 else 0)
      (hgen _ (fun i ↦ by by_cases hi : i.val ≤ t <;> simp [hi])
        (fun i k hik ↦ by
          by_cases hk : k.val ≤ t
          · have hi : i.val ≤ t := le_trans (by exact_mod_cast hik) hk
            simp [hi, hk]
          · simp only [hk, ite_false]
            split_ifs <;> norm_num))
    have heq : (∑ i : Fin (m + 1),
          (if i.val ≤ t then (1 : ℂ) else 0) * c i) =
        ∑ s ∈ Finset.range (t + 1), (if h : s < m + 1 then c ⟨s, h⟩ else 0) := by
      rw [Finset.sum_fin_eq_sum_range]
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt ht))
        (fun s hs hsnot ↦ by
          rw [Finset.mem_range] at hs hsnot
          push Not at hsnot
          simp [show ¬ s ≤ t by omega])]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      simp [show s ≤ t by omega, show s < m + 1 by omega]
    simp only [apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one, Complex.ofReal_zero] at h
    rwa [heq] at h
  -- The all-ones and `-1` generators give `Im (∑ c) = 0`.
  have hneg_stable : StableOn Set.univ
      (columnPoly (Matrix.updateCol B j (fun _ ↦ -1))) := by
    intro z' hz'
    have h0 := hgen (fun _ ↦ 0) (by simp) (by simp)
      (Function.update z' j (z' j - 1)) (fun i _ ↦ by
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          simp [hz' i (Set.mem_univ i)]
        · rw [Function.update_of_ne hij]
          exact hz' i (Set.mem_univ i))
    have heq : MvPolynomial.aeval z' (columnPoly (Matrix.updateCol B j (fun _ ↦ -1))) =
        MvPolynomial.aeval (Function.update z' j (z' j - 1))
          (columnPoly (Matrix.updateCol B j (fun _ ↦ 0))) := by
      rw [aeval_columnPoly, aeval_columnPoly]
      congr 1
      funext i k
      by_cases hk : k = j
      · subst hk
        simp only [Matrix.updateCol_apply, if_true, Function.update_self,
          Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, add_zero]
        ring
      · simp [Matrix.updateCol_apply, hk, Function.update_of_ne hk]
    rwa [heq]
  have htotal_im : (∑ i, c i).im = 0 := by
    have h1 : 0 ≤ (∑ i, c i).im := by
      have h := hthreshold m (by omega)
      have heq : (∑ s ∈ Finset.range (m + 1),
            (if h : s < m + 1 then c ⟨s, h⟩ else 0)) = ∑ i, c i :=
        (Finset.sum_fin_eq_sum_range c).symm
      rwa [heq] at h
    have h2 := hgen_im' (fun _ ↦ -1) hneg_stable
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul,
      Finset.sum_neg_distrib, Complex.neg_im] at h2
    linarith
  -- Abel summation for the decreasing column `v i = B i j`.
  set v : Fin (m + 1) → ℝ := fun i ↦ B i j with hv
  have hv_im : 0 ≤ (∑ i, (v i : ℂ) * c i).im := by
    set V : ℕ → ℝ := fun s ↦ if h : s < m + 1 then v ⟨s, h⟩ else 0 with hV
    set c' : ℕ → ℂ := fun s ↦ if h : s < m + 1 then c ⟨s, h⟩ else 0 with hc'
    have habel : (∑ i, (v i : ℂ) * c i) =
        V m • (∑ s ∈ Finset.range (m + 1), c' s) -
          ∑ t ∈ Finset.range m, (V (t + 1) - V t) •
            (∑ s ∈ Finset.range (t + 1), c' s) := by
      have h := Finset.sum_range_by_parts V c' (m + 1)
      simp only [Nat.add_sub_cancel] at h
      rw [← h]
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_range] at hs
      simp [hV, hc', show s ≤ m by omega, smul_eq_mul]
    rw [habel]
    have hfirst : (V m • (∑ s ∈ Finset.range (m + 1), c' s)).im = 0 := by
      have heq : (∑ s ∈ Finset.range (m + 1), c' s) = ∑ i, c i := by
        rw [hc']
        exact (Finset.sum_fin_eq_sum_range c).symm
      rw [heq]
      simp [smul_eq_mul, Complex.mul_im, htotal_im]
    rw [Complex.sub_im, hfirst, Complex.im_sum]
    simp only [zero_sub, neg_nonneg]
    apply Finset.sum_nonpos
    intro t ht
    rw [Finset.mem_range] at ht
    have hcoef : V (t + 1) - V t ≤ 0 := by
      have h1 : V (t + 1) = v ⟨t + 1, by omega⟩ := by
        rw [hV]
        exact dif_pos (by omega)
      have h2 : V t = v ⟨t, by omega⟩ := by
        rw [hV]
        exact dif_pos (by omega)
      rw [h1, h2, hv]
      have hle := hdec ⟨t, by omega⟩ ⟨t + 1, by omega⟩ (by simp)
      show B ⟨t + 1, by omega⟩ j - B ⟨t, by omega⟩ j ≤ 0
      linarith [hle]
    have hprefix := hthreshold t (by omega)
    have him : ((V (t + 1) - V t) • (∑ s ∈ Finset.range (t + 1), c' s)).im =
        (V (t + 1) - V t) * (∑ s ∈ Finset.range (t + 1), c' s).im := by
      simp [smul_eq_mul, Complex.mul_im]
    rw [him]
    exact mul_nonpos_of_nonpos_of_nonneg hcoef (by
      have heq : (∑ s ∈ Finset.range (t + 1), c' s) =
          ∑ s ∈ Finset.range (t + 1), (if h : s < m + 1 then c ⟨s, h⟩ else 0) := rfl
      rwa [heq])
  -- Conclusion: `F(z) = G(z) • (z j + H_v / G(z))` with positive imaginary part.
  have hB_eq : B = Matrix.updateCol B j v := by
    ext i k
    by_cases hk : k = j
    · subst hk
      simp [Matrix.updateCol_apply, hv]
    · simp [Matrix.updateCol_apply, hk]
  rw [hB_eq, heval]
  have hfactor : z j * MvPolynomial.aeval z G +
        ∑ i, (v i : ℂ) * MvPolynomial.aeval z (minorPoly i) =
      MvPolynomial.aeval z G * (z j + ∑ i, (v i : ℂ) * c i) := by
    rw [mul_add, Finset.mul_sum]
    have hterm : ∀ i : Fin (m + 1),
        MvPolynomial.aeval z G * ((v i : ℂ) * c i) =
          (v i : ℂ) * MvPolynomial.aeval z (minorPoly i) := by
      intro i
      rw [hc]
      field_simp
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i)]
    ring
  rw [hfactor]
  apply mul_ne_zero hG_ne
  intro hzero
  have him : (z j + ∑ i, (v i : ℂ) * c i).im > 0 := by
    rw [Complex.add_im]
    have := hzS j
    linarith [hv_im]
  rw [hzero] at him
  simp at him


/-- **Multivariate Stanley-24, decreasing form** (Brändén–Haglund–Visontai–Wagner):
if every column of `A` is weakly decreasing, then `per(zⱼ + aᵢⱼ)` is real
stable: it has no zero with all coordinates in the open upper half-plane. -/
theorem stableOn_columnPoly_of_decreasing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdec : ∀ j i k, i ≤ k → A k j ≤ A i j) :
    StableOn Set.univ (columnPoly A) := by
  suffices claim : ∀ S : Finset (Fin n), ∀ B : Matrix (Fin n) (Fin n) ℝ,
      (∀ j ∈ S, ∀ i, B i j = A i j) →
      (∀ j ∉ S, (∀ i, B i j = 0 ∨ B i j = 1) ∧ ∀ i k, i ≤ k → B k j ≤ B i j) →
      StableOn Set.univ (columnPoly B) by
    exact claim Finset.univ A (fun j _ i ↦ rfl) (fun j hj ↦ absurd (Finset.mem_univ j) hj)
  intro S
  induction S using Finset.induction with
  | empty =>
    intro B _ hB
    exact stableOn_columnPoly_of_monotone01 B
      (fun i j ↦ (hB j (by simp)).1 i)
      (fun j i k hik ↦ (hB j (by simp)).2 i k hik)
  | insert j S hjS ih =>
    intro B hS hB
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (fun h ↦ by subst h; exact Fin.elim0 j)
    refine stableOn_columnPoly_replace (B := B) (j := j) ?_ ?_
    · intro i k hik
      rw [hS j (Finset.mem_insert_self j S) k, hS j (Finset.mem_insert_self j S) i]
      exact hdec j i k hik
    · intro u hu01 hudec
      refine ih (Matrix.updateCol B j u) ?_ ?_
      · intro l hl i
        have hlj : l ≠ j := fun h ↦ hjS (h ▸ hl)
        simp only [Matrix.updateCol_apply, if_neg hlj]
        exact hS l (Finset.mem_insert_of_mem hl) i
      · intro l hl
        by_cases hlj : l = j
        · subst hlj
          constructor
          · intro i
            simp only [Matrix.updateCol_apply, if_true]
            exact hu01 i
          · intro i k hik
            simp only [Matrix.updateCol_apply, if_true]
            exact hudec i k hik
        · have hlS : l ∉ S := hl
          obtain ⟨h01, hdec'⟩ := hB l (by
            simp only [Finset.mem_insert, not_or]
            exact ⟨hlj, hlS⟩)
          constructor
          · intro i
            simp only [Matrix.updateCol_apply, if_neg hlj]
            exact h01 i
          · intro i k hik
            simp only [Matrix.updateCol_apply, if_neg hlj]
            exact hdec' i k hik

/-- **Multivariate Stanley-24, increasing form**: if every column of `A` is
weakly increasing, then `per(zⱼ + aᵢⱼ)` is real stable.  This is the
decreasing form applied to the row-reversed matrix; the permanent is
unchanged by permuting rows. -/
theorem stableOn_columnPoly_of_increasing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hinc : ∀ j i k, i ≤ k → A i j ≤ A k j) :
    StableOn Set.univ (columnPoly A) := by
  intro z hz
  have h := stableOn_columnPoly_of_decreasing (fun i j ↦ A (Fin.rev i) j)
    (fun j i k hik ↦ hinc j (Fin.rev k) (Fin.rev i) (Fin.rev_le_rev.mpr hik)) z hz
  simp only [aeval_columnPoly] at h ⊢
  have hmat : (fun i j ↦ z j + A i j) =
      Matrix.submatrix (fun i j ↦ z j + A (Fin.rev i) j) Fin.rev id := by
    funext i j
    simp [Matrix.submatrix]
  rw [hmat, permanent_submatrix_row_eq_of_range_eq (fun i j ↦ z j + A (Fin.rev i) j) Fin.rev_injective
    Function.injective_id (by simp [Set.range_eq_univ.mpr Fin.rev_surjective]) id]
  rwa [aeval_columnPoly (fun i j ↦ A (Fin.rev i) j) z] at h

/-- The univariate permanent `per(xJ + A)`, where `J` is the all-ones matrix:
the `(i, j)` entry is `x + aᵢⱼ`. -/
noncomputable def diagonalPermanent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Polynomial ℝ :=
  Matrix.permanent (fun i j ↦ Polynomial.X + Polynomial.C (A i j))

/-- The coefficient of `xⁿ` in `per(xJ + A)` is `n!`. -/
theorem coeff_diagonalPermanent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (diagonalPermanent A).coeff n = n.factorial := by
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      (∏ i, (Polynomial.X + Polynomial.C (A (σ i) i))).coeff n = 1 := by
    intro σ
    have hmonic : (∏ i, (Polynomial.X + Polynomial.C (A (σ i) i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_add_C _)
    have hdeg : (∏ i, (Polynomial.X + Polynomial.C (A (σ i) i))).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic Finset.univ _
        (fun i _ ↦ Polynomial.monic_X_add_C _)]
      simp
    have h := hmonic.coeff_natDegree
    rwa [hdeg] at h
  show (∑ σ : Equiv.Perm (Fin n),
      ∏ i, (Polynomial.X + Polynomial.C (A (σ i) i))).coeff n = (n.factorial : ℝ)
  have hcoeff : (∑ σ : Equiv.Perm (Fin n),
        ∏ i, (Polynomial.X + Polynomial.C (A (σ i) i))).coeff n =
      ∑ σ : Equiv.Perm (Fin n),
        (∏ i, (Polynomial.X + Polynomial.C (A (σ i) i))).coeff n := by
    have h := map_sum (Polynomial.lcoeff ℝ n)
      (fun σ : Equiv.Perm (Fin n) ↦ ∏ i, (Polynomial.X + Polynomial.C (A (σ i) i)))
      Finset.univ
    simpa [Polynomial.lcoeff_apply] using h
  rw [hcoeff]
  simp [hprod, Fintype.card_perm]

/-- Evaluating `per(xJ + A)` at a complex number is evaluating the
multivariate column permanent on the diagonal. -/
theorem aeval_diagonalPermanent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : ℂ) :
    Polynomial.aeval x (diagonalPermanent A) =
      MvPolynomial.aeval (fun _ ↦ x) (columnPoly A) := by
  simp [diagonalPermanent, Matrix.permanent, aeval_columnPoly]

/-- **Stanley Problem 24.** Let `A` be a real `n × n` matrix whose columns are
weakly increasing.  Then `per(xJ + A)` is a nonzero polynomial all of whose
zeros are real (`Polynomial.Splits` over `ℝ`), with leading coefficient `n!`. -/
theorem stanley24 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ j i k, i ≤ k → A i j ≤ A k j) :
    diagonalPermanent A ≠ 0 ∧ (diagonalPermanent A).Splits ∧
      (diagonalPermanent A).coeff n = n.factorial := by
  have hcoeff := coeff_diagonalPermanent A
  have hne : diagonalPermanent A ≠ 0 := by
    intro h
    rw [h] at hcoeff
    simp only [Polynomial.coeff_zero] at hcoeff
    exact Nat.factorial_ne_zero n (by exact_mod_cast hcoeff.symm)
  refine ⟨hne, ?_, hcoeff⟩
  refine Polynomial.Splits.of_splits_algebraMap
    (IsAlgClosed.splits ((diagonalPermanent A).map (algebraMap ℝ ℂ))) ?_
  intro x hx
  rw [Polynomial.mem_rootSet] at hx
  obtain ⟨_, hroot⟩ := hx
  have hstable := stableOn_columnPoly_of_increasing A hA
  have him : x.im = 0 := by
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hneg | hpos
    · -- Conjugate root has positive imaginary part.
      have hconj : MvPolynomial.aeval (fun _ ↦ (starRingEnd ℂ) x) (columnPoly A) = 0 := by
        have h := aeval_conj (fun _ ↦ x) (columnPoly A)
        rw [h, ← aeval_diagonalPermanent, hroot]
        simp
      exact hstable (fun _ ↦ (starRingEnd ℂ) x)
        (fun i _ ↦ by simp [hneg]) hconj
    · exact hstable (fun _ ↦ x) (fun i _ ↦ hpos) (by
        rw [← aeval_diagonalPermanent]
        exact hroot)
  exact ⟨x.re, by
    show algebraMap ℝ ℂ x.re = x
    rw [show algebraMap ℝ ℂ x.re = ((x.re : ℝ) : ℂ) from rfl]
    exact Complex.ext rfl (by simp [him])⟩


end Stanley24
