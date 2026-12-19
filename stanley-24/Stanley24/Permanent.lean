module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

@[expose] public section

/-!
# Permanent API

Cofactor expansion of the permanent along a row or column, behaviour under
ring homomorphisms and partial derivatives.  Mathlib's permanent API is very
thin; these are the pieces needed for the monotone column permanent theorem.
-/

namespace Stanley24

open Finset Matrix MvPolynomial

/-- The permutation of `Fin (n+1)` sending `j` to `i` and `j.succAbove c` to
`i.succAbove (σ c)`.  This is the bijection underlying cofactor expansion
along column `j`. -/
noncomputable def permInsert {n : ℕ} (j i : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (Fin.insertNth j i (i.succAbove ∘ σ)) (by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun a b h ↦ ?_, rfl⟩
    by_cases ha : a = j
    · by_cases hb : b = j
      · rw [ha, hb]
      · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hb
        rw [ha] at h
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
          Function.comp_apply] at h
        exact absurd h.symm (Fin.succAbove_ne i (σ c))
    · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq ha
      by_cases hb : b = j
      · rw [hb] at h
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
          Function.comp_apply] at h
        exact absurd h (Fin.succAbove_ne i (σ c))
      · obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hb
        simp only [Fin.insertNth_apply_succAbove, Function.comp_apply] at h
        rw [σ.injective (Fin.succAbove_right_injective (p := i) h)])

@[simp]
theorem permInsert_apply_same {n : ℕ} (j i : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    permInsert j i σ j = i := by
  simp [permInsert]

@[simp]
theorem permInsert_apply_succAbove {n : ℕ} (j i : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (c : Fin n) : permInsert j i σ (j.succAbove c) = i.succAbove (σ c) := by
  simp [permInsert]

/-- Permutations of `Fin (n+1)`, decomposed by the image of `j` and the
induced permutation of the remaining indices. -/
noncomputable def permEquiv {n : ℕ} (j : Fin (n + 1)) :
    Equiv.Perm (Fin (n + 1)) ≃ Fin (n + 1) × Equiv.Perm (Fin n) :=
  (Equiv.ofBijective (fun p : Fin (n + 1) × Equiv.Perm (Fin n) ↦ permInsert j p.1 p.2) (by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun ⟨i, σ⟩ ⟨i', σ'⟩ h ↦ ?_, ?_⟩
    · change permInsert j i σ = permInsert j i' σ' at h
      have hi : i = i' := by
        have hj : permInsert j i σ j = permInsert j i' σ' j := by rw [h]
        simpa using hj
      subst hi
      congr 1
      ext c
      have hc : permInsert j i σ (j.succAbove c) =
          permInsert j i σ' (j.succAbove c) := by rw [h]
      simp only [permInsert_apply_succAbove] at hc
      exact congrArg Fin.val (Fin.succAbove_right_injective (p := i) hc)
    · simp [Fintype.card_perm, Nat.factorial_succ, mul_comm])).symm

@[simp]
theorem permEquiv_symm_apply {n : ℕ} (j i : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    (permEquiv j).symm (i, σ) = permInsert j i σ := rfl

/-- Cofactor expansion of the permanent along column `j`. -/
theorem permanent_expand_column {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) :
    M.permanent = ∑ i, M i j * (M.submatrix i.succAbove j.succAbove).permanent := by
  unfold Matrix.permanent
  rw [← Equiv.sum_comp (permEquiv j).symm (fun σ ↦ ∏ c, M (σ c) c),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [permEquiv_symm_apply]
  rw [Fin.prod_univ_succAbove (fun c ↦ M (permInsert j i σ c) c) j]
  simp [Matrix.submatrix]

/-- Cofactor expansion of the permanent along row `i`. -/
theorem permanent_expand_row {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin (n + 1)) :
    M.permanent = ∑ j, M i j * (M.submatrix i.succAbove j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose M, permanent_expand_column Mᵀ i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, ← Matrix.permanent_transpose (M.submatrix i.succAbove j.succAbove),
    Matrix.transpose_submatrix]

/-- The permanent commutes with ring homomorphisms. -/
theorem permanent_map {m : Type*} [DecidableEq m] [Fintype m] {R S : Type*}
    [CommSemiring R] [CommSemiring S] (φ : R →+* S) (M : Matrix m m R) :
    (M.map φ).permanent = φ M.permanent := by
  simp [Matrix.permanent, Matrix.map_apply, map_sum, map_prod]

/-- Evaluating a permanent of multivariate polynomials. -/
theorem aeval_permanent {ι m : Type*} [DecidableEq m] [Fintype m]
    (z : ι → ℂ) (M : Matrix m m (MvPolynomial ι ℝ)) :
    MvPolynomial.aeval z M.permanent =
      Matrix.permanent (fun i j ↦ MvPolynomial.aeval z (M i j)) := by
  exact (permanent_map (MvPolynomial.aeval z).toRingHom M).symm

/-- Scaling each column `j` by `c j` scales the permanent by `∏ j, c j`. -/
theorem permanent_col_mul {m : Type*} [DecidableEq m] [Fintype m] {R : Type*}
    [CommSemiring R] (c : m → R) (M : Matrix m m R) :
    Matrix.permanent (fun i j ↦ c j * M i j) = (∏ j, c j) * M.permanent := by
  unfold Matrix.permanent
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.prod_mul_distrib]

/-- The permanent of the all-ones matrix is `n !`. -/
theorem permanent_ones {n : ℕ} {R : Type*} [CommSemiring R] :
    Matrix.permanent (fun _ _ : Fin n ↦ (1 : R)) = n.factorial := by
  simp [Matrix.permanent, Fintype.card_perm]

/-- Two injective index maps with the same range differ by a permutation. -/
theorem exists_perm_comp_eq_of_injective_range_eq {α β : Type*} [Finite α]
    {f g : α → β} (hf : Function.Injective f) (hg : Function.Injective g)
    (h : Set.range f = Set.range g) : ∃ e : Equiv.Perm α, g = f ∘ e := by
  classical
  let e : α ≃ α := (Equiv.ofInjective g hg).trans
    ((Set.equivOfEq h.symm).trans (Equiv.ofInjective f hf).symm)
  refine ⟨e, funext fun a ↦ ?_⟩
  simp only [Function.comp_apply]
  have key : Equiv.ofInjective f hf (e a) = ⟨g a, h.symm ▸ ⟨a, rfl⟩⟩ := by
    simp [e]
  have := congrArg Subtype.val key
  simpa using this.symm

/-- Permanents of submatrices whose row index maps are injective with the
same range are equal (the rows differ by a permutation). -/
theorem permanent_submatrix_row_eq_of_range_eq {m n : Type*} [DecidableEq m] [Fintype m]
    [Finite m] {R : Type*} [CommSemiring R] (M : Matrix n n R)
    {f g : m → n} (hf : Function.Injective f) (hg : Function.Injective g)
    (h : Set.range f = Set.range g) (cols : m → n) :
    (M.submatrix f cols).permanent = (M.submatrix g cols).permanent := by
  obtain ⟨e, rfl⟩ := exists_perm_comp_eq_of_injective_range_eq hf hg h
  have : M.submatrix (f ∘ e) cols = (M.submatrix f cols).submatrix e id := rfl
  rw [this, Matrix.permanent_permute_cols]

/-- If every entry has zero partial derivative in direction `w`, so does
the permanent. -/
theorem pderiv_permanent_eq_zero {ι m : Type*} [DecidableEq m] [Fintype m]
    {w : ι} {M : Matrix m m (MvPolynomial ι ℝ)}
    (h : ∀ i j, MvPolynomial.pderiv w (M i j) = 0) :
    MvPolynomial.pderiv w M.permanent = 0 := by
  unfold Matrix.permanent
  rw [map_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have key : ∀ s : Finset m, MvPolynomial.pderiv w (∏ c ∈ s, M (σ c) c) = 0 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has, MvPolynomial.pderiv_mul, h, ih]
      simp
  simpa using key Finset.univ

/-- Partial derivative of a permanent when only row `i` depends on `w`. -/
theorem pderiv_permanent_row {n : ℕ} {ι : Type*} {w : ι}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial ι ℝ)} (i : Fin (n + 1))
    (h : ∀ r c, r ≠ i → MvPolynomial.pderiv w (M r c) = 0) :
    MvPolynomial.pderiv w M.permanent =
      ∑ j, MvPolynomial.pderiv w (M i j) *
        (M.submatrix i.succAbove j.succAbove).permanent := by
  rw [permanent_expand_row M i, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hminor : MvPolynomial.pderiv w
      (M.submatrix i.succAbove j.succAbove).permanent = 0 :=
    pderiv_permanent_eq_zero (fun r c ↦ h (i.succAbove r) (j.succAbove c)
      (Fin.succAbove_ne i r))
  rw [MvPolynomial.pderiv_mul, hminor]
  simp

/-- Partial derivative of a permanent when only column `j` depends on `w`. -/
theorem pderiv_permanent_column {n : ℕ} {ι : Type*} {w : ι}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial ι ℝ)} (j : Fin (n + 1))
    (h : ∀ r c, c ≠ j → MvPolynomial.pderiv w (M r c) = 0) :
    MvPolynomial.pderiv w M.permanent =
      ∑ i, MvPolynomial.pderiv w (M i j) *
        (M.submatrix i.succAbove j.succAbove).permanent := by
  rw [permanent_expand_column M j, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hminor : MvPolynomial.pderiv w
      (M.submatrix i.succAbove j.succAbove).permanent = 0 :=
    pderiv_permanent_eq_zero (fun r c ↦ h (i.succAbove r) (j.succAbove c)
      (Fin.succAbove_ne j c))
  rw [MvPolynomial.pderiv_mul, hminor]
  simp

end Stanley24
