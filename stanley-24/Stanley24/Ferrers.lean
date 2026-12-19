module

public import Stanley24.Stability

@[expose] public section

/-!
# The Ferrers case

A Ferrers matrix here is a `{0,1}`-matrix weakly decreasing down columns and
weakly increasing across rows (ones in the top-right).  For such `A`, with
row variables `xᵢ` and column variables `yⱼ`, the permanent of
`B(A)ᵢⱼ = yⱼ if aᵢⱼ = 1 else xᵢ` is real stable.  The proof is induction on
`n` via the Brändén–Haglund–Visontai–Wagner recurrence (their Lemma 3.3),
with the operator step from `Stanley24.Stability` replacing their use of
the Borcea–Brändén symbol criterion, and duality `A ↦ J - Aᵀ` to reduce to
`aₙₙ = 0`.
-/

namespace Stanley24

open Finset MvPolynomial

/-- Ferrers matrix: `{0,1}` entries, weakly decreasing down columns, weakly
increasing across rows. -/
def IsFerrers {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    (∀ j i k, i ≤ k → A k j ≤ A i j) ∧
    (∀ i j k, j ≤ k → A i j ≤ A i k)

/-- The matrix `B(A)`: entry `yⱼ` if `aᵢⱼ = 1`, else `xᵢ`, where `xᵢ` is
variable `Sum.inl i` and `yⱼ` is variable `Sum.inr j`. -/
noncomputable def ferrersMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℝ) :=
  fun i j ↦ if A i j = 1 then MvPolynomial.X (Sum.inr j) else MvPolynomial.X (Sum.inl i)

/-- The permanent of `B(A)`. -/
noncomputable def ferrersPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  (ferrersMatrix A).permanent

theorem ferrersMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ferrersMatrix A i j =
      if A i j = 1 then MvPolynomial.X (Sum.inr j) else MvPolynomial.X (Sum.inl i) :=
  rfl

/-- Deleting the last row and column of a Ferrers matrix. -/
theorem IsFerrers.submatrix_castSucc {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsFerrers A) :
    IsFerrers (A.submatrix Fin.castSucc Fin.castSucc) := by
  obtain ⟨h01, hcol, hrow⟩ := hA
  refine ⟨fun i j ↦ h01 _ _, fun j i k hik ↦ hcol _ _ _ ?_,
    fun i j k hjk ↦ hrow _ _ _ ?_⟩ <;>
    · exact Fin.castSucc_le_castSucc_iff.mpr (by assumption)

/-- If the last entry of row `i` is `0`, the whole row is `0`
(rows are weakly increasing and entries are `0`/`1`). -/
theorem IsFerrers.row_eq_zero_of_last_eq_zero {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : IsFerrers A)
    {i : Fin (n + 1)} (hi : A i (Fin.last n) = 0) (j : Fin (n + 1)) : A i j = 0 := by
  rcases hA.1 i j with h | h
  · exact h
  · have hle := hA.2.2 i j (Fin.last n) (Fin.le_last j)
    rw [hi, h] at hle
    norm_num at hle

/-- The Ferrers permanent is affine in each variable. -/
theorem affineIn_ferrersPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n ⊕ Fin n) : AffineIn w (ferrersPoly A) := by
  cases w with
  | inl i =>
    apply affineIn_permanent_row' i
    · intro j
      rw [ferrersMatrix_apply]
      split <;> exact affineIn_X _ _
    · intro r c hr
      rw [ferrersMatrix_apply]
      split
      · exact independentIn_X_of_ne (by simp)
      · exact independentIn_X_of_ne (by simp [hr])
    · intro r c hr
      rw [ferrersMatrix_apply]
      split <;> simp [MvPolynomial.pderiv_X, hr]
  | inr j =>
    apply affineIn_permanent_column' j
    · intro i
      rw [ferrersMatrix_apply]
      split <;> exact affineIn_X _ _
    · intro r c hc
      rw [ferrersMatrix_apply]
      split
      · exact independentIn_X_of_ne (by simp [hc])
      · exact independentIn_X_of_ne (by simp)
    · intro r c hc
      rw [ferrersMatrix_apply]
      split <;> simp [MvPolynomial.pderiv_X, hc]

/-- The dual Ferrers matrix `Aᐁᵢⱼ = 1 - aⱼᵢ`. -/
def ferrersDual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ 1 - A j i

theorem isFerrers_ferrersDual {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsFerrers A) : IsFerrers (ferrersDual A) := by
  obtain ⟨h01, hcol, hrow⟩ := hA
  refine ⟨fun i j ↦ ?_, fun j i k hik ↦ ?_, fun i j k hjk ↦ ?_⟩
  · rcases h01 j i with h | h <;> simp [ferrersDual, h]
  · have := hrow j i k hik
    simp only [ferrersDual]
    linarith
  · have := hcol i j k hjk
    simp only [ferrersDual]
    linarith

/-- Duality swaps the row and column variables. -/
theorem ferrersPoly_ferrersDual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsFerrers A) :
    ferrersPoly (ferrersDual A) =
      MvPolynomial.rename Sum.swap (ferrersPoly A) := by
  have hmat : ferrersMatrix (ferrersDual A) =
      fun i j ↦ MvPolynomial.rename Sum.swap (ferrersMatrix A j i) := by
    funext i j
    rcases hA.1 j i with h | h <;>
      simp [ferrersMatrix_apply, ferrersDual, h, MvPolynomial.rename_X]
  rw [ferrersPoly, hmat]
  have h1 : Matrix.permanent (fun i j ↦ MvPolynomial.rename Sum.swap (ferrersMatrix A j i)) =
      Matrix.permanent (fun i j ↦ MvPolynomial.rename Sum.swap (ferrersMatrix A i j)) := by
    exact Matrix.permanent_transpose _
  rw [h1]
  show Matrix.permanent (fun i j ↦ MvPolynomial.rename Sum.swap (ferrersMatrix A i j)) =
    MvPolynomial.rename Sum.swap (ferrersMatrix A).permanent
  exact permanent_map (MvPolynomial.rename Sum.swap).toRingHom (ferrersMatrix A)

/-- Range of `i.succAbove ∘ r.succAbove` when `i.succAbove r = L`. -/
theorem range_succAbove_comp_succAbove {m : ℕ} {i L : Fin (m + 2)} {r : Fin (m + 1)}
    (hr : i.succAbove r = L) :
    Set.range (i.succAbove ∘ r.succAbove) = {i, L}ᶜ := by
  ext x
  simp only [Set.mem_range, Function.comp_apply, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨Fin.succAbove_ne i _, fun h ↦ ?_⟩
    rw [← hr] at h
    have := Fin.succAbove_right_injective (p := i) h
    exact Fin.succAbove_ne r y this
  · rintro ⟨hxi, hxL⟩
    obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hxi
    have hyr : y ≠ r := fun h ↦ hxL (by rw [← hy, h, hr])
    obtain ⟨w, hw⟩ := Fin.exists_succAbove_eq hyr
    exact ⟨w, by rw [hw, hy]⟩

/-- Range of `castSucc ∘ (castPred i).succAbove`. -/
theorem range_castSucc_comp_succAbove {m : ℕ} {i : Fin (m + 2)}
    (hi : i ≠ Fin.last (m + 1)) :
    Set.range (Fin.castSucc ∘ (i.castPred hi).succAbove) = {i, Fin.last (m + 1)}ᶜ := by
  ext x
  simp only [Set.mem_range, Function.comp_apply, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨fun h ↦ ?_, Fin.castSucc_ne_last _⟩
    have h2 : Fin.castSucc ((i.castPred hi).succAbove y) = Fin.castSucc (i.castPred hi) := by
      rw [h, Fin.castSucc_castPred]
    have := Fin.castSucc_injective (m + 1) h2
    exact Fin.succAbove_ne (i.castPred hi) y this
  · rintro ⟨hxi, hxL⟩
    obtain ⟨y, hy⟩ := Fin.exists_castSucc_eq.mpr hxL
    have hyi : y ≠ i.castPred hi := fun h ↦ hxi (by rw [← hy, h, Fin.castSucc_castPred])
    obtain ⟨w, hw⟩ := Fin.exists_succAbove_eq hyi
    exact ⟨w, by rw [hw, hy]⟩

/-- Renaming the Ferrers permanent of the deleted submatrix embeds it as the
permanent of the corresponding submatrix of `B(A)`. -/
theorem ferrersPoly_rename_castSucc {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
        (ferrersPoly (A.submatrix Fin.castSucc Fin.castSucc)) =
      ((ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc).permanent := by
  calc MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
        (ferrersPoly (A.submatrix Fin.castSucc Fin.castSucc))
      = Matrix.permanent (fun p q ↦ MvPolynomial.rename
          (Sum.map Fin.castSucc Fin.castSucc)
          (ferrersMatrix (A.submatrix Fin.castSucc Fin.castSucc) p q)) :=
        (permanent_map
          (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)).toRingHom _).symm
    _ = ((ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc).permanent := by
        congr 1
        funext p q
        by_cases h : A p.castSucc q.castSucc = 1 <;>
          simp [ferrersMatrix_apply, Matrix.submatrix, h, MvPolynomial.rename_X]

/-- Minor expansion: deleting row `i ≠ last` and the last column of `B(A)`
gives `x_last` times the sum of cofactors of row `i` in `B(A°)`, when
`a_last,last = 0` (so the last row is all zeros). -/
theorem ferrersMinor_eq {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hA : IsFerrers A) (hnn : A (Fin.last (m + 1)) (Fin.last (m + 1)) = 0)
    {i : Fin (m + 2)} (hi : i ≠ Fin.last (m + 1)) :
    ((ferrersMatrix A).submatrix i.succAbove Fin.castSucc).permanent =
      MvPolynomial.X (Sum.inl (Fin.last (m + 1))) *
        ∑ q : Fin (m + 1),
          (((ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc).submatrix
            (i.castPred hi).succAbove q.succAbove).permanent := by
  obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
  -- Expand the minor along the row corresponding to the last row of `A`.
  rw [permanent_expand_row ((ferrersMatrix A).submatrix i.succAbove Fin.castSucc) r,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hentry : (ferrersMatrix A).submatrix i.succAbove Fin.castSucc r q =
      MvPolynomial.X (Sum.inl (Fin.last (m + 1))) := by
    have h0 : A (Fin.last (m + 1)) q.castSucc = 0 :=
      hA.row_eq_zero_of_last_eq_zero hnn q.castSucc
    simp [Matrix.submatrix, hr, ferrersMatrix_apply, h0]
  rw [hentry]
  congr 1
  -- The double minors agree up to a row permutation.
  have hdouble : ((ferrersMatrix A).submatrix i.succAbove Fin.castSucc).submatrix
        r.succAbove q.succAbove =
      (ferrersMatrix A).submatrix (i.succAbove ∘ r.succAbove)
        (Fin.castSucc ∘ q.succAbove) := rfl
  have hcof : ((ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc).submatrix
        (i.castPred hi).succAbove q.succAbove =
      (ferrersMatrix A).submatrix (Fin.castSucc ∘ (i.castPred hi).succAbove)
        (Fin.castSucc ∘ q.succAbove) := rfl
  rw [hdouble, hcof]
  exact permanent_submatrix_row_eq_of_range_eq (ferrersMatrix A)
    (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective)
    ((Fin.castSucc_injective (m + 1)).comp Fin.succAbove_right_injective)
    (by rw [range_succAbove_comp_succAbove hr, range_castSucc_comp_succAbove hi]) _


/-- The set of variables differentiated in the Ferrers recurrence: row
variables of rows with a `1` in the last column, and all column variables
except the last. -/
noncomputable def ferrersT {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    Finset (Fin (m + 2) ⊕ Fin (m + 2)) :=
  (Finset.univ.filter (fun p : Fin (m + 1) ↦ A p.castSucc (Fin.last (m + 1)) = 1)).image
      (fun p ↦ Sum.inl p.castSucc) ∪
    Finset.univ.image (fun q : Fin (m + 1) ↦ Sum.inr q.castSucc)

/-- Derivative identity: the sum of partial derivatives of `B(A°)` over
`ferrersT A` is the sum of cofactors of the rows with a `1` in the last
column. -/
theorem ferrers_derivative_sum {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hA : IsFerrers A) :
    ∑ w ∈ ferrersT A, MvPolynomial.pderiv w
        (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
          (ferrersPoly (A.submatrix Fin.castSucc Fin.castSucc))) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) ↦
          A p.castSucc (Fin.last (m + 1)) = 1),
        ∑ q : Fin (m + 1),
          (((ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc).submatrix
            p.succAbove q.succAbove).permanent := by
  rw [ferrersPoly_rename_castSucc]
  -- Partial derivatives in row and column variables.
  have hrow : ∀ p : Fin (m + 1),
      MvPolynomial.pderiv (Sum.inl p.castSucc)
          ((ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc).permanent =
        ∑ q : Fin (m + 1), (if A p.castSucc q.castSucc = 1 then 0 else 1) *
          (((ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc).submatrix
            p.succAbove q.succAbove).permanent := by
    intro p
    rw [pderiv_permanent_row p (fun r c hr ↦ by
      by_cases h : A r.castSucc c.castSucc = 1 <;>
        simp [Matrix.submatrix, ferrersMatrix_apply, h, MvPolynomial.pderiv_X, hr])]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases h : A p.castSucc q.castSucc = 1 <;>
      simp [Matrix.submatrix, ferrersMatrix_apply, h, MvPolynomial.pderiv_X]
  have hcol : ∀ q : Fin (m + 1),
      MvPolynomial.pderiv (Sum.inr q.castSucc)
          ((ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc).permanent =
        ∑ p : Fin (m + 1), (if A p.castSucc q.castSucc = 1 then 1 else 0) *
          (((ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc).submatrix
            p.succAbove q.succAbove).permanent := by
    intro q
    rw [pderiv_permanent_column q (fun r c hc ↦ by
      by_cases h : A r.castSucc c.castSucc = 1 <;>
        simp [Matrix.submatrix, ferrersMatrix_apply, h, MvPolynomial.pderiv_X, hc])]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : A p.castSucc q.castSucc = 1 <;>
      simp [Matrix.submatrix, ferrersMatrix_apply, h, MvPolynomial.pderiv_X]
  -- Split the sum over `ferrersT A`.
  have hdisj : Disjoint
      ((Finset.univ.filter (fun p : Fin (m + 1) ↦
        A p.castSucc (Fin.last (m + 1)) = 1)).image (fun p ↦ Sum.inl p.castSucc))
      (Finset.univ.image (fun q : Fin (m + 1) ↦ Sum.inr q.castSucc)) := by
    rw [Finset.disjoint_left]
    rintro w hw1 hw2
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hw2
    simp at hq
  rw [ferrersT, Finset.sum_union hdisj,
    Finset.sum_image (fun p _ q _ h ↦ by
      have := Sum.inl.inj h
      exact Fin.castSucc_injective (m + 1) this),
    Finset.sum_image (fun p _ q _ h ↦ by
      have := Sum.inr.inj h
      exact Fin.castSucc_injective (m + 1) this)]
  simp only [hrow, hcol]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (q p : Fin (m + 1)) ↦ (if A p.castSucc q.castSucc = 1 then (1 : MvPolynomial _ ℝ) else 0) *
      (((ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc).submatrix
        p.succAbove q.succAbove).permanent)]
  -- Extend the filtered sums to all rows and combine.
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : A p.castSucc (Fin.last (m + 1)) = 1
  · rw [if_pos hp, if_pos hp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases h : A p.castSucc q.castSucc = 1 <;> simp [h]
  · have hp0 : A p.castSucc (Fin.last (m + 1)) = 0 := by
      rcases hA.1 p.castSucc (Fin.last (m + 1)) with h | h
      · exact h
      · exact absurd h hp
    rw [if_neg hp, if_neg hp]
    simp only [Finset.sum_const_zero, zero_add]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have h0 : A p.castSucc q.castSucc = 0 :=
      hA.row_eq_zero_of_last_eq_zero hp0 q.castSucc
    simp [h0]

/-- **Ferrers recurrence** (Brändén–Haglund–Visontai–Wagner, Lemma 3.3):
if `a_last,last = 0` and `k ≥ 1` is the number of zeros in the last column,
then `per B(A) = x_last • (k • per B(A°) + y_last • ∂ per B(A°))` where `∂`
sums the partial derivatives over `ferrersT A`. -/
theorem ferrersPoly_recurrence {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hA : IsFerrers A) (hnn : A (Fin.last (m + 1)) (Fin.last (m + 1)) = 0) :
    ferrersPoly A =
      MvPolynomial.X (Sum.inl (Fin.last (m + 1))) *
        (MvPolynomial.C ((Finset.univ.filter
            (fun i : Fin (m + 2) ↦ A i (Fin.last (m + 1)) = 0)).card : ℝ) *
          MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
            (ferrersPoly (A.submatrix Fin.castSucc Fin.castSucc)) +
        MvPolynomial.X (Sum.inr (Fin.last (m + 1))) *
          ∑ w ∈ ferrersT A, MvPolynomial.pderiv w
            (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
              (ferrersPoly (A.submatrix Fin.castSucc Fin.castSucc)))) := by
  rw [ferrers_derivative_sum hA, ferrersPoly_rename_castSucc]
  set L := Fin.last (m + 1) with hL
  set F := ((ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc).permanent with hF
  -- Expansion along the last column.
  have hexp : ferrersPoly A =
      ∑ i : Fin (m + 2), ferrersMatrix A i L *
        ((ferrersMatrix A).submatrix i.succAbove Fin.castSucc).permanent := by
    rw [ferrersPoly, permanent_expand_column (ferrersMatrix A) L,
      Fin.succAbove_last]
  -- Terms from rows with a zero in the last column.
  have hzero : ∀ i : Fin (m + 2), A i L = 0 →
      ferrersMatrix A i L *
          ((ferrersMatrix A).submatrix i.succAbove Fin.castSucc).permanent =
        MvPolynomial.X (Sum.inl L) * F := by
    intro i hi
    have hentry : ferrersMatrix A i L = MvPolynomial.X (Sum.inl i) := by
      simp [ferrersMatrix_apply, hi]
    rw [hentry]
    by_cases hiL : i = L
    · subst hiL
      rw [Fin.succAbove_last]
    · rw [ferrersMinor_eq hA hnn hiL]
      -- `F = xᵢ • ∑ cofactors of row i`, since row `i` is all zeros.
      have hFexp : F = MvPolynomial.X (Sum.inl i) *
          ∑ q : Fin (m + 1),
            (((ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc).submatrix
              (i.castPred hiL).succAbove q.succAbove).permanent := by
        rw [hF, permanent_expand_row _ (i.castPred hiL), Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have h0 : A i q.castSucc = 0 := hA.row_eq_zero_of_last_eq_zero hi q.castSucc
        have hentry2 : (ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc
            (i.castPred hiL) q = MvPolynomial.X (Sum.inl i) := by
          simp [Matrix.submatrix, ferrersMatrix_apply, h0, Fin.castSucc_castPred]
        rw [hentry2]
      rw [hFexp]
      ring
  -- Terms from rows with a one in the last column.
  have hone : ∀ p : Fin (m + 1), A p.castSucc L = 1 →
      ferrersMatrix A p.castSucc L *
          ((ferrersMatrix A).submatrix p.castSucc.succAbove Fin.castSucc).permanent =
        MvPolynomial.X (Sum.inl L) * (MvPolynomial.X (Sum.inr L) *
          ∑ q : Fin (m + 1),
            (((ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc).submatrix
              p.succAbove q.succAbove).permanent) := by
    intro p hp
    have hentry : ferrersMatrix A p.castSucc L = MvPolynomial.X (Sum.inr L) := by
      simp [ferrersMatrix_apply, hp]
    have hne : p.castSucc ≠ L := Fin.castSucc_ne_last p
    rw [hentry, ferrersMinor_eq hA hnn hne]
    have hcast : p.castSucc.castPred hne = p := by
      apply Fin.castSucc_injective (m + 1)
      rw [Fin.castSucc_castPred]
    rw [hcast]
    ring
  -- Assemble: split the expansion by zeros and ones in the last column.
  rw [hexp, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (m + 2) ↦ A i L = 0)
    (fun i ↦ ferrersMatrix A i L *
      ((ferrersMatrix A).submatrix i.succAbove Fin.castSucc).permanent)]
  have hzerosum : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) ↦ A i L = 0),
        ferrersMatrix A i L *
          ((ferrersMatrix A).submatrix i.succAbove Fin.castSucc).permanent =
      MvPolynomial.X (Sum.inl L) *
        (MvPolynomial.C ((Finset.univ.filter
          (fun i : Fin (m + 2) ↦ A i L = 0)).card : ℝ) * F) := by
    rw [Finset.sum_congr rfl (fun i hi ↦ hzero i (Finset.mem_filter.mp hi).2),
      Finset.sum_const, nsmul_eq_mul, MvPolynomial.C_eq_natCast]
    ring
  have honesum : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) ↦ ¬ A i L = 0),
        ferrersMatrix A i L *
          ((ferrersMatrix A).submatrix i.succAbove Fin.castSucc).permanent =
      MvPolynomial.X (Sum.inl L) * (MvPolynomial.X (Sum.inr L) *
        ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) ↦ A p.castSucc L = 1),
          ∑ q : Fin (m + 1),
            (((ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc).submatrix
              p.succAbove q.succAbove).permanent) := by
    have himage : Finset.univ.filter (fun i : Fin (m + 2) ↦ ¬ A i L = 0) =
        (Finset.univ.filter (fun p : Fin (m + 1) ↦ A p.castSucc L = 1)).image
          Fin.castSucc := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        have hi1 : A i L = 1 := by
          rcases hA.1 i L with h | h
          · exact absurd h hi
          · exact h
        have hiL : i ≠ L := fun h ↦ by rw [h, hnn] at hi1; norm_num at hi1
        exact ⟨i.castPred hiL, by rwa [Fin.castSucc_castPred], Fin.castSucc_castPred i hiL⟩
      · rintro ⟨p, hp, rfl⟩
        rw [hp]
        norm_num
    rw [himage, Finset.sum_image (fun p _ q _ h ↦ Fin.castSucc_injective (m + 1) h)]
    calc ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) ↦ A p.castSucc L = 1),
            ferrersMatrix A p.castSucc L *
              ((ferrersMatrix A).submatrix p.castSucc.succAbove Fin.castSucc).permanent
        = ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) ↦ A p.castSucc L = 1),
            MvPolynomial.X (Sum.inl L) * (MvPolynomial.X (Sum.inr L) *
              ∑ q : Fin (m + 1),
                (((ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc).submatrix
                  p.succAbove q.succAbove).permanent) :=
          Finset.sum_congr rfl fun p hp ↦ hone p (Finset.mem_filter.mp hp).2
      _ = MvPolynomial.X (Sum.inl L) * (MvPolynomial.X (Sum.inr L) *
            ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) ↦ A p.castSucc L = 1),
              ∑ q : Fin (m + 1),
                (((ferrersMatrix A).submatrix Fin.castSucc Fin.castSucc).submatrix
                  p.succAbove q.succAbove).permanent) := by
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [hzerosum, honesum]
  ring


/-- Stability of the Ferrers permanent when `a_last,last = 0`, assuming it
for the deleted submatrix. -/
theorem stableOn_ferrersPoly_of_last_eq_zero {m : ℕ}
    (ih : ∀ B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, IsFerrers B →
      StableOn Set.univ (ferrersPoly B))
    {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (hA : IsFerrers A)
    (hnn : A (Fin.last (m + 1)) (Fin.last (m + 1)) = 0) :
    StableOn Set.univ (ferrersPoly A) := by
  have he_inj : Function.Injective (Sum.map Fin.castSucc Fin.castSucc :
      Fin (m + 1) ⊕ Fin (m + 1) → Fin (m + 2) ⊕ Fin (m + 2)) :=
    Sum.map_injective.mpr ⟨Fin.castSucc_injective (m + 1), Fin.castSucc_injective (m + 1)⟩
  have hF_stable : StableOn (Set.range (Sum.map Fin.castSucc Fin.castSucc))
      (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
        (ferrersPoly (A.submatrix Fin.castSucc Fin.castSucc))) := by
    have h := stableOn_rename_image
      (e := Sum.map Fin.castSucc Fin.castSucc) (ih _ hA.submatrix_castSucc)
    rwa [Set.image_univ] at h
  have hT : ∀ w ∈ ferrersT A, w ∈ Set.range (Sum.map Fin.castSucc Fin.castSucc) := by
    intro w hw
    rw [ferrersT, Finset.mem_union] at hw
    rcases hw with hw | hw
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨Sum.inl p, rfl⟩
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨Sum.inr q, rfl⟩
  have haff : ∀ w ∈ ferrersT A, AffineIn w
      (MvPolynomial.rename (Sum.map Fin.castSucc Fin.castSucc)
        (ferrersPoly (A.submatrix Fin.castSucc Fin.castSucc))) := by
    intro w hw
    rw [ferrersT, Finset.mem_union] at hw
    rcases hw with hw | hw
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hw
      have h := affineIn_rename he_inj
        (affineIn_ferrersPoly (A.submatrix Fin.castSucc Fin.castSucc) (Sum.inl p))
      rwa [Sum.map_inl] at h
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hw
      have h := affineIn_rename he_inj
        (affineIn_ferrersPoly (A.submatrix Fin.castSucc Fin.castSucc) (Sum.inr q))
      rwa [Sum.map_inr] at h
  have hν : (Sum.inr (Fin.last (m + 1)) : Fin (m + 2) ⊕ Fin (m + 2)) ∉
      Set.range (Sum.map Fin.castSucc Fin.castSucc) := by
    rintro ⟨w, hw⟩
    cases w with
    | inl p => simp at hw
    | inr q =>
      simp only [Sum.map_inr, Sum.inr.injEq] at hw
      exact Fin.castSucc_ne_last q hw
  have hk : (0 : ℝ) < ((Finset.univ.filter
      (fun i : Fin (m + 2) ↦ A i (Fin.last (m + 1)) = 0)).card : ℝ) := by
    have hcard : 0 < (Finset.univ.filter
        (fun i : Fin (m + 2) ↦ A i (Fin.last (m + 1)) = 0)).card :=
      Finset.card_pos.mpr ⟨Fin.last (m + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnn⟩⟩
    exact_mod_cast hcard
  have hbracket := stableOn_operator hν hF_stable hT haff hk
  intro z hz
  rw [ferrersPoly_recurrence hA hnn]
  simp only [map_mul, MvPolynomial.aeval_X]
  apply mul_ne_zero
  · intro hzero
    have him := hz (Sum.inl (Fin.last (m + 1))) (Set.mem_univ _)
    rw [hzero] at him
    simp at him
  · exact hbracket z (fun j _ ↦ hz j (Set.mem_univ j))

/-- **Ferrers case:** `per B(A)` is real stable for Ferrers `A`. -/
theorem stableOn_ferrersPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsFerrers A) : StableOn Set.univ (ferrersPoly A) := by
  induction n with
  | zero =>
    intro z _
    simp [ferrersPoly, Matrix.permanent_isEmpty]
  | succ n ih =>
    cases n with
    | zero =>
      -- `1 × 1` case: the permanent is a single variable.
      intro z hz
      have hper : ferrersPoly A = ferrersMatrix A 0 0 :=
        Matrix.permanent_eq_elem_of_card_eq_one (by simp) 0
      rcases hA.1 0 0 with h | h
      · rw [hper]
        simp [ferrersMatrix_apply, h]
        intro hzero
        have him := hz (Sum.inl 0) (Set.mem_univ _)
        rw [hzero] at him
        simp at him
      · rw [hper]
        simp [ferrersMatrix_apply, h]
        intro hzero
        have him := hz (Sum.inr 0) (Set.mem_univ _)
        rw [hzero] at him
        simp at him
    | succ m =>
      by_cases hnn : A (Fin.last (m + 1)) (Fin.last (m + 1)) = 0
      · exact stableOn_ferrersPoly_of_last_eq_zero ih hA hnn
      · -- Dualise to reduce to `a_last,last = 0`.
        have h1 : A (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 := by
          rcases hA.1 _ _ with h | h
          · exact absurd h hnn
          · exact h
        have hdual := stableOn_ferrersPoly_of_last_eq_zero ih
          (isFerrers_ferrersDual hA) (by
            show (1 : ℝ) - A (Fin.last (m + 1)) (Fin.last (m + 1)) = 0
            rw [h1]
            norm_num)
        rw [ferrersPoly_ferrersDual A hA] at hdual
        intro z hz
        have h := hdual (z ∘ Sum.swap) (fun j _ ↦ hz _ (Set.mem_univ _))
        rw [MvPolynomial.aeval_rename] at h
        have hcomp : (z ∘ Sum.swap) ∘ Sum.swap = z := by
          funext j
          cases j <;> rfl
        rwa [hcomp] at h


end Stanley24
