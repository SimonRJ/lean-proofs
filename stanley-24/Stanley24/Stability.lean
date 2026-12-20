module

public import Stanley24.Permanent
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-!
# Real stability, elementary-ised

For a real multivariate polynomial `f` and a set `S` of "active" variables,
`StableOn S f` says `f` has no zero with all `S`-coordinates in the open
upper half-plane.  The two workhorses are:

* the derivative-ratio lemma: for `f` stable and affine in `i ∈ S`,
  `Im (∂ᵢf / f) ≤ 0` at upper points (this replaces proper-position /
  convex-cone theory);
* the operator step: `k • f + X ν • ∑_{w ∈ T} ∂_w f` is stable for `k > 0`
  and a new variable `ν` (this replaces the Borcea–Brändén symbol criterion
  for this specific operator);

plus the real-specialisation lemma (specialising an active variable at a
real value preserves stability), proved via the maximum modulus principle.
This is the Brändén–Haglund–Visontai–Wagner proof strategy with its deep
inputs replaced by elementary imaginary-part arguments.
-/

namespace Stanley24

open Finset MvPolynomial

/-- `f` has no zero with all `S`-coordinates in the open upper half-plane. -/
def StableOn {ι : Type*} (S : Set ι) (f : MvPolynomial ι ℝ) : Prop :=
  ∀ z : ι → ℂ, (∀ i ∈ S, 0 < (z i).im) → MvPolynomial.aeval z f ≠ 0

/-- `f` is affine in variable `i`, in evaluation form:
`f(z with i ↦ t) = f(z) + (t - z i) • ∂ᵢf(z)`. -/
def AffineIn {ι : Type*} [DecidableEq ι] (i : ι) (f : MvPolynomial ι ℝ) : Prop :=
  ∀ (z : ι → ℂ) (t : ℂ),
    MvPolynomial.aeval (Function.update z i t) f =
      MvPolynomial.aeval z f + (t - z i) * MvPolynomial.aeval z (MvPolynomial.pderiv i f)

/-- `f` does not depend on variable `i`, in evaluation form. -/
def IndependentIn {ι : Type*} [DecidableEq ι] (i : ι) (f : MvPolynomial ι ℝ) : Prop :=
  ∀ (z : ι → ℂ) (t : ℂ),
    MvPolynomial.aeval (Function.update z i t) f = MvPolynomial.aeval z f

theorem affineIn_C {ι : Type*} [DecidableEq ι] (i : ι) (c : ℝ) :
    AffineIn i (MvPolynomial.C c) := by
  intro z t
  simp

theorem affineIn_X {ι : Type*} [DecidableEq ι] (i j : ι) :
    AffineIn i (MvPolynomial.X j) := by
  intro z t
  by_cases h : j = i
  · subst h
    simp [Function.update_self]
  · simp [Function.update_of_ne h, MvPolynomial.pderiv_X, h]

theorem affineIn_add {ι : Type*} [DecidableEq ι] {i : ι} {f g : MvPolynomial ι ℝ}
    (hf : AffineIn i f) (hg : AffineIn i g) : AffineIn i (f + g) := by
  intro z t
  simp only [map_add, hf z t, hg z t]
  ring

theorem affineIn_sum {ι α : Type*} [DecidableEq ι] [DecidableEq α] {i : ι} (s : Finset α)
    {f : α → MvPolynomial ι ℝ} (hf : ∀ a ∈ s, AffineIn i (f a)) :
    AffineIn i (∑ a ∈ s, f a) := by
  induction s using Finset.induction with
  | empty => simpa using affineIn_C i 0
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact affineIn_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

theorem independentIn_C {ι : Type*} [DecidableEq ι] (i : ι) (c : ℝ) :
    IndependentIn i (MvPolynomial.C c) := by
  intro z t
  simp

theorem independentIn_X_of_ne {ι : Type*} [DecidableEq ι] {i j : ι} (h : j ≠ i) :
    IndependentIn i (MvPolynomial.X j) := by
  intro z t
  simp [Function.update_of_ne h]

theorem independentIn_add {ι : Type*} [DecidableEq ι] {i : ι} {f g : MvPolynomial ι ℝ}
    (hf : IndependentIn i f) (hg : IndependentIn i g) : IndependentIn i (f + g) := by
  intro z t
  simp [hf z t, hg z t]

theorem independentIn_mul {ι : Type*} [DecidableEq ι] {i : ι} {f g : MvPolynomial ι ℝ}
    (hf : IndependentIn i f) (hg : IndependentIn i g) : IndependentIn i (f * g) := by
  intro z t
  simp [hf z t, hg z t]

/-- The derivative of an affine-in-`i` polynomial does not depend on `i`. -/
theorem aeval_update_pderiv_of_affineIn {ι : Type*} [DecidableEq ι] {i : ι}
    {f : MvPolynomial ι ℝ} (hf : AffineIn i f) (z : ι → ℂ) (t : ℂ) :
    MvPolynomial.aeval (Function.update z i t) (MvPolynomial.pderiv i f) =
      MvPolynomial.aeval z (MvPolynomial.pderiv i f) := by
  have h1 := hf (Function.update z i t) (t + 1)
  have h2 := hf z (t + 1)
  have h3 := hf z t
  simp only [Function.update_self] at h1
  have hupd : Function.update (Function.update z i t) i (t + 1) =
      Function.update z i (t + 1) := by
    funext x
    by_cases hx : x = i <;> simp [Function.update, hx]
  rw [hupd] at h1
  linear_combination h2 - h3 - h1

/-- Renaming variables preserves affineness in the renamed variable. -/
theorem affineIn_rename {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {e : ι → κ} (he : Function.Injective e) {w : ι} {f : MvPolynomial ι ℝ}
    (hf : AffineIn w f) : AffineIn (e w) (MvPolynomial.rename e f) := by
  intro z t
  have hcomp : Function.update z (e w) t ∘ e = Function.update (z ∘ e) w t := by
    funext x
    by_cases hx : x = w
    · subst hx
      simp [Function.update_self]
    · simp [Function.update_of_ne hx, Function.update_of_ne (fun h ↦ hx (he h))]
  rw [MvPolynomial.aeval_rename, hcomp, hf, MvPolynomial.aeval_rename,
    MvPolynomial.pderiv_rename he, MvPolynomial.aeval_rename]
  simp

/-- Renaming variables preserves stability on the image of the active set. -/
theorem stableOn_rename_image {ι κ : Type*} {e : ι → κ} {S : Set ι}
    {f : MvPolynomial ι ℝ} (hf : StableOn S f) :
    StableOn (e '' S) (MvPolynomial.rename e f) := by
  intro z hz
  rw [MvPolynomial.aeval_rename]
  exact hf (z ∘ e) fun i hi ↦ hz (e i) ⟨i, hi, rfl⟩

/-- A permanent whose entries are all independent of `w` is independent of `w`. -/
theorem independentIn_permanent {ι m : Type*} [DecidableEq ι] [DecidableEq m] [Fintype m]
    {w : ι} {M : Matrix m m (MvPolynomial ι ℝ)}
    (h : ∀ i j, IndependentIn w (M i j)) : IndependentIn w M.permanent := by
  intro z t
  rw [aeval_permanent, aeval_permanent]
  congr 1
  ext i j
  exact h i j z t

/-- A permanent is affine in `w` if only column `j` depends on `w`, affinely. -/
theorem affineIn_permanent_column {ι : Type*} [DecidableEq ι] {n : ℕ} {w : ι}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial ι ℝ)} (j : Fin (n + 1))
    (haff : ∀ i, AffineIn w (M i j))
    (hindep : ∀ r c, c ≠ j → IndependentIn w (M r c))
    (hpderiv : ∀ r c, c ≠ j → MvPolynomial.pderiv w (M r c) = 0) :
    AffineIn w M.permanent := by
  intro z t
  have hminor : ∀ i : Fin (n + 1), MvPolynomial.aeval (Function.update z w t)
      (M.submatrix i.succAbove j.succAbove).permanent =
      MvPolynomial.aeval z (M.submatrix i.succAbove j.succAbove).permanent := by
    intro i
    exact independentIn_permanent
      (fun r c ↦ hindep (i.succAbove r) (j.succAbove c) (Fin.succAbove_ne j c)) z t
  have h1 : MvPolynomial.aeval z M.permanent =
      ∑ i, MvPolynomial.aeval z (M i j) *
        MvPolynomial.aeval z (M.submatrix i.succAbove j.succAbove).permanent := by
    rw [permanent_expand_column M j]
    simp [map_sum, map_mul]
  have h2 : MvPolynomial.aeval z (MvPolynomial.pderiv w M.permanent) =
      ∑ i, MvPolynomial.aeval z (MvPolynomial.pderiv w (M i j)) *
        MvPolynomial.aeval z (M.submatrix i.succAbove j.succAbove).permanent := by
    rw [pderiv_permanent_column j hpderiv]
    simp [map_sum, map_mul]
  calc MvPolynomial.aeval (Function.update z w t) M.permanent
      = ∑ i, MvPolynomial.aeval (Function.update z w t) (M i j) *
          MvPolynomial.aeval z (M.submatrix i.succAbove j.succAbove).permanent := by
        rw [permanent_expand_column M j]
        simp [map_sum, map_mul, hminor]
    _ = ∑ i, (MvPolynomial.aeval z (M i j) +
          (t - z w) * MvPolynomial.aeval z (MvPolynomial.pderiv w (M i j))) *
          MvPolynomial.aeval z (M.submatrix i.succAbove j.succAbove).permanent :=
        Finset.sum_congr rfl fun i _ ↦ by rw [haff i z t]
    _ = MvPolynomial.aeval z M.permanent +
          (t - z w) * MvPolynomial.aeval z (MvPolynomial.pderiv w M.permanent) := by
        rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- A permanent is affine in `w` if only row `i` depends on `w`, affinely. -/
theorem affineIn_permanent_row {ι : Type*} [DecidableEq ι] {n : ℕ} {w : ι}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial ι ℝ)} (i : Fin (n + 1))
    (haff : ∀ j, AffineIn w (M i j))
    (hindep : ∀ r c, r ≠ i → IndependentIn w (M r c))
    (hpderiv : ∀ r c, r ≠ i → MvPolynomial.pderiv w (M r c) = 0) :
    AffineIn w M.permanent := by
  intro z t
  have hminor : ∀ j : Fin (n + 1), MvPolynomial.aeval (Function.update z w t)
      (M.submatrix i.succAbove j.succAbove).permanent =
      MvPolynomial.aeval z (M.submatrix i.succAbove j.succAbove).permanent := by
    intro j
    exact independentIn_permanent
      (fun r c ↦ hindep (i.succAbove r) (j.succAbove c) (Fin.succAbove_ne i r)) z t
  have h1 : MvPolynomial.aeval z M.permanent =
      ∑ j, MvPolynomial.aeval z (M i j) *
        MvPolynomial.aeval z (M.submatrix i.succAbove j.succAbove).permanent := by
    rw [permanent_expand_row M i]
    simp [map_sum, map_mul]
  have h2 : MvPolynomial.aeval z (MvPolynomial.pderiv w M.permanent) =
      ∑ j, MvPolynomial.aeval z (MvPolynomial.pderiv w (M i j)) *
        MvPolynomial.aeval z (M.submatrix i.succAbove j.succAbove).permanent := by
    rw [pderiv_permanent_row i hpderiv]
    simp [map_sum, map_mul]
  calc MvPolynomial.aeval (Function.update z w t) M.permanent
      = ∑ j, MvPolynomial.aeval (Function.update z w t) (M i j) *
          MvPolynomial.aeval z (M.submatrix i.succAbove j.succAbove).permanent := by
        rw [permanent_expand_row M i]
        simp [map_sum, map_mul, hminor]
    _ = ∑ j, (MvPolynomial.aeval z (M i j) +
          (t - z w) * MvPolynomial.aeval z (MvPolynomial.pderiv w (M i j))) *
          MvPolynomial.aeval z (M.submatrix i.succAbove j.succAbove).permanent :=
        Finset.sum_congr rfl fun j _ ↦ by rw [haff j z t]
    _ = MvPolynomial.aeval z M.permanent +
          (t - z w) * MvPolynomial.aeval z (MvPolynomial.pderiv w M.permanent) := by
        rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring


/-- A permanent is affine in `w` if only column `j` depends on `w`, affinely
(`Fin n` version). -/
theorem affineIn_permanent_column' {ι : Type*} [DecidableEq ι] {n : ℕ} {w : ι}
    {M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℝ)} (j : Fin n)
    (haff : ∀ i, AffineIn w (M i j))
    (hindep : ∀ r c, c ≠ j → IndependentIn w (M r c))
    (hpderiv : ∀ r c, c ≠ j → MvPolynomial.pderiv w (M r c) = 0) :
    AffineIn w M.permanent := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n => exact affineIn_permanent_column j haff hindep hpderiv

/-- A permanent is affine in `w` if only row `i` depends on `w`, affinely
(`Fin n` version). -/
theorem affineIn_permanent_row' {ι : Type*} [DecidableEq ι] {n : ℕ} {w : ι}
    {M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℝ)} (i : Fin n)
    (haff : ∀ j, AffineIn w (M i j))
    (hindep : ∀ r c, r ≠ i → IndependentIn w (M r c))
    (hpderiv : ∀ r c, r ≠ i → MvPolynomial.pderiv w (M r c) = 0) :
    AffineIn w M.permanent := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact affineIn_permanent_row i haff hindep hpderiv

/-- Derivative-ratio lemma: at an upper point, `Im (∂ᵢf / f) ≤ 0` for stable
`f` affine in the active variable `i`. -/
theorem im_div_pderiv_le_zero {ι : Type*} [DecidableEq ι] {S : Set ι}
    {f : MvPolynomial ι ℝ} {i : ι} (hi : i ∈ S) (hf : StableOn S f)
    (haff : AffineIn i f) {z : ι → ℂ} (hz : ∀ j ∈ S, 0 < (z j).im) :
    (MvPolynomial.aeval z (MvPolynomial.pderiv i f) /
      MvPolynomial.aeval z f).im ≤ 0 := by
  set B := MvPolynomial.aeval z (MvPolynomial.pderiv i f) with hB
  set A := MvPolynomial.aeval z f with hA
  have hA0 : A ≠ 0 := hf z hz
  by_cases hB0 : B = 0
  · simp [hB0]
  · -- The root of `t ↦ f(z with i ↦ t)` is `t₀ = z i - A / B`; stability
    -- forces `Im t₀ ≤ 0`.
    set t₀ := z i - A / B with ht₀
    have hroot : MvPolynomial.aeval (Function.update z i t₀) f = 0 := by
      rw [haff z t₀]
      change A + (t₀ - z i) * B = 0
      simp [ht₀, div_mul_cancel₀ _ hB0]
    have ht₀im : t₀.im ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact hf (Function.update z i t₀) (fun j hj ↦ by
        by_cases hji : j = i
        · subst hji
          simpa using hpos
        · simpa [Function.update_of_ne hji] using hz j hj) hroot
    have hBA : B / A = (z i - t₀)⁻¹ := by
      rw [ht₀]
      field_simp
      rw [show B * z i - (B * z i - A) = A by ring, div_self hA0]
    rw [hBA, Complex.inv_im]
    apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
    simp only [Complex.sub_im, neg_nonpos]
    have := hz i hi
    linarith

/-- Operator step: `C k * f + X ν * ∑_{w ∈ T} ∂_w f` is stable on
`insert ν S` for `k > 0`, `ν ∉ S`, `T ⊆ S`, when `f` is stable on `S` and
affine in each `w ∈ T`. -/
theorem stableOn_operator {ι : Type*} [DecidableEq ι] {S : Set ι}
    {f : MvPolynomial ι ℝ} {ν : ι} (hν : ν ∉ S) (hf : StableOn S f)
    {T : Finset ι} (hT : ∀ w ∈ T, w ∈ S) (haff : ∀ w ∈ T, AffineIn w f)
    {k : ℝ} (hk : 0 < k) :
    StableOn (insert ν S)
      (MvPolynomial.C k * f + MvPolynomial.X ν * ∑ w ∈ T, MvPolynomial.pderiv w f) := by
  intro z hz heq
  have hzS : ∀ j ∈ S, 0 < (z j).im := fun j hj ↦ hz j (Set.mem_insert_of_mem ν hj)
  have hzν : 0 < (z ν).im := hz ν (Set.mem_insert ν S)
  have hF : MvPolynomial.aeval z f ≠ 0 := hf z hzS
  have hzν0 : z ν ≠ 0 := fun h ↦ by rw [h] at hzν; simp at hzν
  simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_sum] at heq
  -- Divide by `f(z)`: `∑_{w ∈ T} ∂_w f(z) / f(z) = -k / z ν`.
  have hsum : (∑ w ∈ T, MvPolynomial.aeval z (MvPolynomial.pderiv w f)) /
        MvPolynomial.aeval z f = -(k : ℂ) / z ν := by
    field_simp
    linear_combination heq
  have him_le : ((∑ w ∈ T, MvPolynomial.aeval z (MvPolynomial.pderiv w f)) /
      MvPolynomial.aeval z f).im ≤ 0 := by
    rw [Finset.sum_div]
    simp only [Complex.im_sum]
    exact Finset.sum_nonpos fun w hw ↦
      im_div_pderiv_le_zero (hT w hw) hf (haff w hw) hzS
  have him_pos : 0 < (-(k : ℂ) / z ν).im := by
    have he : (-(k : ℂ) / z ν).im = k * (z ν).im / Complex.normSq (z ν) := by
      simp only [Complex.div_im, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im]
      ring
    rw [he]
    exact div_pos (mul_pos hk hzν) (Complex.normSq_pos.mpr hzν0)
  rw [hsum] at him_le
  linarith

/-- Evaluating after specialising variable `i` at the real value `a`. -/
theorem aeval_specialize {ι : Type*} [DecidableEq ι] (z : ι → ℂ) (i : ι) (a : ℝ)
    (f : MvPolynomial ι ℝ) :
    MvPolynomial.aeval z (MvPolynomial.aeval (Function.update MvPolynomial.X i
        (MvPolynomial.C a)) f) =
      MvPolynomial.aeval (Function.update z i a) f := by
  have h := MvPolynomial.comp_aeval (Function.update MvPolynomial.X i (MvPolynomial.C a))
    (MvPolynomial.aeval z)
  rw [← AlgHom.comp_apply, h]
  have hext : (MvPolynomial.aeval (fun i_1 ↦ MvPolynomial.aeval z
        (Function.update MvPolynomial.X i (MvPolynomial.C a) i_1)) :
        MvPolynomial ι ℝ →ₐ[ℝ] ℂ) =
      MvPolynomial.aeval (Function.update z i a) := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j = i
    · subst hj
      simp [Function.update_self]
    · simp [Function.update_of_ne hj]
  rw [hext]

/-- A multivariate polynomial evaluated along a complex line is differentiable. -/
theorem differentiable_aeval_line {ι : Type*} (z u : ι → ℂ) (p : MvPolynomial ι ℝ) :
    Differentiable ℂ fun t : ℂ ↦ MvPolynomial.aeval (z + t • u) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using differentiable_const _
  | add p q hp hq =>
    have heq : (fun t : ℂ ↦ MvPolynomial.aeval (z + t • u) (p + q)) =
        fun t : ℂ ↦ MvPolynomial.aeval (z + t • u) p +
          MvPolynomial.aeval (z + t • u) q :=
      funext fun t ↦ map_add _ _ _
    rw [heq]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine hp.mul ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop

/-- Evaluating a real polynomial at a real point, coerced to `ℂ`. -/
theorem aeval_ofReal {ι : Type*} (x : ι → ℝ) (p : MvPolynomial ι ℝ) :
    MvPolynomial.aeval (fun j ↦ (x j : ℂ)) p = (MvPolynomial.eval x p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp => simp [map_mul, hp]

/-- **Real specialisation.** Specialising an active variable at a real value
preserves stability (unless the result is the zero polynomial).

Proof: if the specialised polynomial vanished at an upper point `z`, then
along any complex line through `z` the explicit root branch
`s(t) = -g(z + tu) / ∂ᵢf(z + tu)` would satisfy `Im s(t) ≤ 0` near `0`
with `s(0) = 0`; the maximum modulus principle applied to `exp (-i s(t))`
forces `s ≡ 0` near `0`, hence `g` vanishes on the whole line, hence
everywhere, contradiction. -/
theorem stableOn_specialize {ι : Type*} [DecidableEq ι] [Fintype ι] {S : Set ι}
    {f : MvPolynomial ι ℝ} {i : ι} (hi : i ∈ S) (hf : StableOn S f)
    (haff : AffineIn i f) {a : ℝ}
    (hg0 : MvPolynomial.aeval (Function.update MvPolynomial.X i (MvPolynomial.C a)) f ≠ 0) :
    StableOn (S \ {i})
      (MvPolynomial.aeval (Function.update MvPolynomial.X i (MvPolynomial.C a)) f) := by
  set g := MvPolynomial.aeval (Function.update MvPolynomial.X i (MvPolynomial.C a)) f with hg
  intro z hz hgz
  -- Key identity: `f(p with i ↦ t) = g(p) + (t - a) • ∂ᵢf(p)`.
  have key : ∀ (p : ι → ℂ) (t : ℂ),
      MvPolynomial.aeval (Function.update p i t) f =
        MvPolynomial.aeval p g + (t - a) * MvPolynomial.aeval p (MvPolynomial.pderiv i f) := by
    intro p t
    have h1 := haff (Function.update p i a) t
    have hupd : Function.update (Function.update p i a) i t = Function.update p i t := by
      funext x
      by_cases hx : x = i <;> simp [Function.update, hx]
    rw [hupd, aeval_update_pderiv_of_affineIn haff p a] at h1
    have hgp : MvPolynomial.aeval (Function.update p i a) f =
        MvPolynomial.aeval p g := by
      rw [hg]
      exact (aeval_specialize p i a f).symm
    rw [h1, hgp]
    simp [Function.update_self]
  have hzS : ∀ (p : ι → ℂ) (t : ℂ), (∀ j ∈ S \ {i}, 0 < (p j).im) → 0 < t.im →
      ∀ j ∈ S, 0 < (Function.update p i t j).im := by
    intro p t hp ht j hj
    by_cases hji : j = i
    · subst hji
      simpa using ht
    · simpa [Function.update_of_ne hji] using hp j ⟨hj, by simpa using hji⟩
  have hBz : MvPolynomial.aeval z (MvPolynomial.pderiv i f) ≠ 0 := by
    intro hB
    have hroot : MvPolynomial.aeval (Function.update z i (a + Complex.I)) f = 0 := by
      rw [key z (a + Complex.I), hgz, hB]
      simp
    exact hf _ (hzS z (a + Complex.I) hz (by simp)) hroot
  -- `g` vanishes at every point `z + u`.
  have hvanish : ∀ u : ι → ℂ, MvPolynomial.aeval (z + u) g = 0 := by
    intro u
    -- The root branch along the line.
    set s : ℂ → ℂ := fun t ↦
      -MvPolynomial.aeval (z + t • u) g /
        MvPolynomial.aeval (z + t • u) (MvPolynomial.pderiv i f) with hs
    have hs0 : s 0 = 0 := by simp [hs, hgz]
    -- A disc around `0` on which the line stays upper and `∂ᵢf ≠ 0`.
    have hopen : IsOpen {t : ℂ | (∀ j ∈ S \ {i}, 0 < ((z + t • u) j).im) ∧
        MvPolynomial.aeval (z + t • u) (MvPolynomial.pderiv i f) ≠ 0} := by
      have h1 : IsOpen (⋂ j ∈ S \ {i}, {t : ℂ | 0 < ((z + t • u) j).im}) := by
        apply Set.Finite.isOpen_biInter (Set.toFinite _)
        intro j _
        apply isOpen_lt continuous_const
        apply Complex.continuous_im.comp
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        fun_prop
      have h2 : IsOpen {t : ℂ |
          MvPolynomial.aeval (z + t • u) (MvPolynomial.pderiv i f) ≠ 0} :=
        isOpen_compl_singleton.preimage
          (differentiable_aeval_line z u _).continuous
      have heq : {t : ℂ | (∀ j ∈ S \ {i}, 0 < ((z + t • u) j).im) ∧
            MvPolynomial.aeval (z + t • u) (MvPolynomial.pderiv i f) ≠ 0} =
          (⋂ j ∈ S \ {i}, {t : ℂ | 0 < ((z + t • u) j).im}) ∩
            {t : ℂ | MvPolynomial.aeval (z + t • u) (MvPolynomial.pderiv i f) ≠ 0} := by
        ext t
        simp [Set.mem_iInter]
      rw [heq]
      exact h1.inter h2
    have h0mem : (0 : ℂ) ∈ {t : ℂ | (∀ j ∈ S \ {i}, 0 < ((z + t • u) j).im) ∧
        MvPolynomial.aeval (z + t • u) (MvPolynomial.pderiv i f) ≠ 0} := by
      refine ⟨?_, ?_⟩
      · simpa using hz
      · simpa using hBz
    obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
    have hdisc : ∀ t : ℂ, ‖t‖ < δ →
        (∀ j ∈ S \ {i}, 0 < ((z + t • u) j).im) ∧
          MvPolynomial.aeval (z + t • u) (MvPolynomial.pderiv i f) ≠ 0 := by
      intro t ht
      exact hδ (by simpa [Metric.mem_ball, dist_zero_right] using ht)
    -- On the disc, `Im (s t) ≤ 0`.
    have him : ∀ t : ℂ, ‖t‖ < δ → (s t).im ≤ 0 := by
      intro t ht
      by_contra hpos
      push Not at hpos
      obtain ⟨hup, hB⟩ := hdisc t ht
      have hroot : MvPolynomial.aeval
          (Function.update (z + t • u) i (a + s t)) f = 0 := by
        rw [key (z + t • u) (a + s t)]
        simp only [hs, add_sub_cancel_left]
        field_simp
        simp
      exact hf _ (hzS (z + t • u) (a + s t) hup (by simpa using hpos)) hroot
    -- Maximum modulus for `exp (-i s t)`.
    set h : ℂ → ℂ := fun t ↦ Complex.exp (-Complex.I * s t) with hh
    have hs_diff : DifferentiableOn ℂ s (Metric.ball 0 δ) := by
      apply DifferentiableOn.div
      · exact (differentiable_aeval_line z u g).differentiableOn.neg
      · exact (differentiable_aeval_line z u _).differentiableOn
      · intro t ht
        exact (hdisc t (by simpa [Metric.mem_ball, dist_zero_right] using ht)).2
    have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 δ) :=
      (hs_diff.const_mul (-Complex.I)).cexp
    have hh0 : h 0 = 1 := by simp [hh, hs0]
    have hmax : IsMaxOn (norm ∘ h) (Metric.ball 0 δ) 0 := by
      intro t ht
      have ht' : ‖t‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using ht
      show ‖h t‖ ≤ ‖h 0‖
      rw [hh0]
      simp only [norm_one, hh, Complex.norm_exp]
      have hre : (-Complex.I * s t).re = (s t).im := by simp
      rw [hre]
      exact Real.exp_le_one_iff.mpr (him t ht')
    have hconst : Set.EqOn h (Function.const ℂ (h 0)) (Metric.ball 0 δ) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) δ).isPreconnected
        Metric.isOpen_ball hh_diff (Metric.mem_ball_self hδpos) hmax
    -- Hence `deriv s = 0` on the disc, so `s ≡ 0` there.
    have hderiv : ∀ t ∈ Metric.ball (0 : ℂ) δ, deriv s t = 0 := by
      intro t ht
      have hderiv_h : deriv h t = 0 := by
        have hev : h =ᶠ[nhds t] Function.const ℂ (h 0) :=
          hconst.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds ht)
        rw [hev.deriv_eq]
        exact (hasDerivAt_const t (h 0)).deriv
      have hs_at : DifferentiableAt ℂ s t :=
        hs_diff.differentiableAt (Metric.isOpen_ball.mem_nhds ht)
      have hhas : HasDerivAt h
          (Complex.exp (-Complex.I * s t) * (-Complex.I * deriv s t)) t := by
        have := (Complex.hasDerivAt_exp (-Complex.I * s t)).comp t
          ((hasDerivAt_const t (-Complex.I)).mul hs_at.hasDerivAt)
        have hfun : (Complex.exp ∘ ((fun _ : ℂ ↦ -Complex.I) * s)) = h := by
          funext x
          simp [hh, Pi.mul_apply]
        rw [hfun] at this
        simpa [mul_neg, neg_mul] using this
      rw [hhas.deriv] at hderiv_h
      rcases mul_eq_zero.mp hderiv_h with hexp | hrest
      · exact absurd hexp (Complex.exp_ne_zero _)
      · rcases mul_eq_zero.mp hrest with hI | hds
        · simp at hI
        · exact hds
    have hs_eq_zero : ∀ t : ℂ, ‖t‖ < δ → s t = 0 := by
      intro t ht
      have htball : t ∈ Metric.ball (0 : ℂ) δ := by
        simpa [Metric.mem_ball, dist_zero_right] using ht
      have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) δ).isPreconnected
        hs_diff (fun t ht ↦ hderiv t ht) htball (Metric.mem_ball_self hδpos)
      rw [this, hs0]
    -- So `g` vanishes on the disc, hence the univariate polynomial along the
    -- line is zero, hence `g (z + u) = 0`.
    have hg_disc : ∀ t : ℂ, ‖t‖ < δ → MvPolynomial.aeval (z + t • u) g = 0 := by
      intro t ht
      have hB := (hdisc t ht).2
      have := hs_eq_zero t ht
      simp only [hs, div_eq_zero_iff, neg_eq_zero] at this
      rcases this with hG | hB'
      · exact hG
      · exact absurd hB' hB
    set P : Polynomial ℂ := MvPolynomial.aeval
      (fun j ↦ Polynomial.C (z j) + Polynomial.X * Polynomial.C (u j)) g with hP
    have hPeval : ∀ t : ℂ, Polynomial.eval t P = MvPolynomial.aeval (z + t • u) g := by
      intro t
      have hcomp := MvPolynomial.comp_aeval
        (fun j ↦ Polynomial.C (z j) + Polynomial.X * Polynomial.C (u j))
        ((Polynomial.aeval t).restrictScalars ℝ)
      have : Polynomial.eval t P =
          MvPolynomial.aeval (fun j ↦ Polynomial.eval t
            (Polynomial.C (z j) + Polynomial.X * Polynomial.C (u j))) g := by
        have heval : Polynomial.eval t P =
            ((Polynomial.aeval t).restrictScalars ℝ) P := by
          simp [Polynomial.aeval_def]
        rw [heval, hP, ← AlgHom.comp_apply, hcomp]
        rfl
      rw [this]
      have hfun : (fun j ↦ Polynomial.eval t
            (Polynomial.C (z j) + Polynomial.X * Polynomial.C (u j))) = z + t • u := by
        funext j
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hfun]
    have hP0 : P = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono (s := Metric.ball (0 : ℂ) δ) ?_ ?_
      · intro t ht
        have ht' : ‖t‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using ht
        rw [Set.mem_setOf_eq, Polynomial.IsRoot.def, hPeval]
        exact hg_disc t ht'
      · refine Set.Infinite.mono (s := Complex.ofReal '' Set.Ioo 0 δ) ?_ ?_
        · rintro _ ⟨r, hr, rfl⟩
          simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr.1]
          exact hr.2
        · exact (Set.Ioo_infinite hδpos).image (Complex.ofReal_injective.injOn)
    have := hPeval 1
    rw [hP0] at this
    simpa using this.symm
  -- Therefore `g = 0`, contradiction.
  apply hg0
  apply MvPolynomial.funext (p := g) (q := 0)
  intro x
  have h := hvanish ((fun j ↦ (x j : ℂ)) - z)
  rw [add_sub_cancel] at h
  rw [aeval_ofReal] at h
  have h0 : MvPolynomial.eval x g = 0 := by exact_mod_cast h
  simp [h0]

/-- Partial derivatives commute with real specialisation in another variable. -/
theorem pderiv_specialize {ι : Type*} [DecidableEq ι] {j i : ι} (h : j ≠ i) (a : ℝ)
    (f : MvPolynomial ι ℝ) :
    MvPolynomial.pderiv j (MvPolynomial.aeval
        (Function.update MvPolynomial.X i (MvPolynomial.C a)) f) =
      MvPolynomial.aeval (Function.update MvPolynomial.X i (MvPolynomial.C a))
        (MvPolynomial.pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul,
      map_mul, hp]
    by_cases hn : n = i
    · subst hn
      simp [Function.update_self, MvPolynomial.pderiv_X, h]
    · by_cases hnj : n = j
      · subst hnj
        simp [Function.update_of_ne hn]
      · simp [Function.update_of_ne hn, MvPolynomial.pderiv_X, hnj]

/-- Affineness in `j` is preserved by specialising another variable. -/
theorem affineIn_specialize {ι : Type*} [DecidableEq ι] {j i : ι} (h : j ≠ i) (a : ℝ)
    {f : MvPolynomial ι ℝ} (hf : AffineIn j f) :
    AffineIn j (MvPolynomial.aeval
      (Function.update MvPolynomial.X i (MvPolynomial.C a)) f) := by
  intro z t
  rw [aeval_specialize, aeval_specialize, pderiv_specialize h]
  have hupd : Function.update (Function.update z j t) i a =
      Function.update (Function.update z i a) j t := by
    funext x
    by_cases hxj : x = j
    · subst hxj
      simp [Function.update_self, Function.update_of_ne h]
    · by_cases hxi : x = i
      · subst hxi
        simp [Function.update_self, Function.update_of_ne (Ne.symm h)]
      · simp [Function.update_of_ne hxj, Function.update_of_ne hxi]
  rw [hupd, hf (Function.update z i a) t, aeval_specialize]
  simp [Function.update_of_ne h]

/-- Iterated real specialisation at a finset of active variables. -/
theorem stableOn_specialize_finset {ι : Type*} [DecidableEq ι] [Fintype ι]
    {S : Set ι} {f : MvPolynomial ι ℝ} (hf : StableOn S f) {T : Finset ι}
    (hT : ∀ i ∈ T, i ∈ S) (haff : ∀ i ∈ T, AffineIn i f) {a : ι → ℝ}
    (hg0 : MvPolynomial.aeval (fun i ↦ if i ∈ T then MvPolynomial.C (a i)
      else MvPolynomial.X i) f ≠ 0) :
    StableOn (S \ T) (MvPolynomial.aeval (fun i ↦ if i ∈ T then MvPolynomial.C (a i)
        else MvPolynomial.X i) f) ∧
      ∀ j ∉ T, AffineIn j f → AffineIn j (MvPolynomial.aeval
        (fun i ↦ if i ∈ T then MvPolynomial.C (a i) else MvPolynomial.X i) f) := by
  induction T using Finset.induction generalizing f S with
  | empty =>
    simp only [Finset.notMem_empty, ite_false, Finset.coe_empty, Set.sdiff_empty]
    constructor
    · simpa [MvPolynomial.aeval_X_left] using hf
    · intro j _ hj
      simpa [MvPolynomial.aeval_X_left] using hj
  | insert i T hiT ih =>
    -- Specialising at `insert i T` is specialising at `T`, then at `i`.
    have hspec : MvPolynomial.aeval (fun j ↦ if j ∈ insert i T then MvPolynomial.C (a j)
          else MvPolynomial.X j) f =
        MvPolynomial.aeval (Function.update MvPolynomial.X i (MvPolynomial.C (a i)))
          (MvPolynomial.aeval (fun j ↦ if j ∈ T then MvPolynomial.C (a j)
            else MvPolynomial.X j) f) := by
      rw [← AlgHom.comp_apply,
        MvPolynomial.comp_aeval (fun j ↦ if j ∈ T then MvPolynomial.C (a j)
          else MvPolynomial.X j)
          (MvPolynomial.aeval (Function.update MvPolynomial.X i (MvPolynomial.C (a i))))]
      have hext : (MvPolynomial.aeval (fun j ↦ if j ∈ insert i T
            then MvPolynomial.C (a j) else MvPolynomial.X j) :
            MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι ℝ) =
          MvPolynomial.aeval (fun j ↦ MvPolynomial.aeval
            (Function.update MvPolynomial.X i (MvPolynomial.C (a i)))
            (if j ∈ T then MvPolynomial.C (a j) else MvPolynomial.X j)) := by
        apply MvPolynomial.algHom_ext
        intro j
        by_cases hji : j = i
        · subst hji
          simp [hiT, Function.update_self]
        · by_cases hjT : j ∈ T
          · simp [hjT]
          · simp [hjT, hji]
      rw [hext]
    have hg0T : MvPolynomial.aeval (fun j ↦ if j ∈ T then MvPolynomial.C (a j)
        else MvPolynomial.X j) f ≠ 0 := by
      intro hzero
      apply hg0
      rw [hspec, hzero, map_zero]
    obtain ⟨hstableT, haffineT⟩ := ih hf
      (fun k hk ↦ hT k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ haff k (Finset.mem_insert_of_mem hk)) hg0T
    constructor
    · have hset : S \ ↑(insert i T) = (S \ ↑T) \ {i} := by
        ext x
        simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff, Finset.mem_coe,
          Set.mem_singleton_iff]
        tauto
      rw [hset, hspec]
      exact stableOn_specialize (S := S \ ↑T)
        ⟨hT i (Finset.mem_insert_self i T), by simpa using hiT⟩
        hstableT
        (haffineT i hiT (haff i (Finset.mem_insert_self i T)))
        (by rw [← hspec]; exact hg0)
    · intro j hj hjf
      have hji : j ≠ i := fun h ↦ hj (h.symm ▸ Finset.mem_insert_self i T)
      have hjT : j ∉ T := fun h ↦ hj (Finset.mem_insert_of_mem h)
      rw [hspec]
      exact affineIn_specialize hji (a i) (haffineT j hjT hjf)

/-- Evaluating after substituting polynomials for the variables. -/
theorem aeval_aeval {ι κ : Type*} (z : κ → ℂ) (φ : ι → MvPolynomial κ ℝ)
    (f : MvPolynomial ι ℝ) :
    MvPolynomial.aeval z (MvPolynomial.aeval φ f) =
      MvPolynomial.aeval (fun w ↦ MvPolynomial.aeval z (φ w)) f := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

/-- Conjugation commutes with evaluating a real multivariate polynomial. -/
theorem aeval_conj {ι : Type*} (z : ι → ℂ) (f : MvPolynomial ι ℝ) :
    MvPolynomial.aeval (fun j ↦ starRingEnd ℂ (z j)) f =
      starRingEnd ℂ (MvPolynomial.aeval z f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp => simp [map_mul, hp]


end Stanley24
