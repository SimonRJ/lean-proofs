import CompactTilt
import Mathlib.Algebra.Polynomial.Roots

/-!
Specialization to the squared Vandermonde density on a compact interval.
A nonzero atomless finite base measure is enough for every positive rank.
There is no assumption on a pre-existing orthogonal basis.
-/
noncomputable section
open MeasureTheory Finset Matrix Real
namespace OPAC038.Compact.Powers
open ExpTilt Ensemble

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {D : ℝ} {n : ℕ}

def mon : Family := fun i x => x^i

omit [IsFiniteMeasure μ] in
theorem mon_free [NoAtoms μ] (p : μ ≠ 0) (i : ℕ) (g : ℝ → ℝ) (u : Span mon i g) :
    ¬(mon i =ᵐ[μ] g) := by
  intro h
  obtain ⟨c,e⟩ := u
  let P : Polynomial ℝ := Polynomial.X^i -
    ∑ j ∈ range i, Polynomial.C (c j) * Polynomial.X^j
  have coeff : P.coeff i = 1 := by
    simp [P,Polynomial.coeff_C_mul_X_pow]
  have pn : P ≠ 0 := by intro v; simp [v] at coeff
  have out := (Polynomial.finite_setOf_isRoot pn).countable.ae_not_mem μ
  haveI : (ae μ).NeBot := ae_neBot.mpr p
  obtain ⟨x,hx,hb⟩ := (h.and out).exists
  apply hb
  change P.eval x = 0
  rw [e] at hx
  simp only [P,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_finset_sum,
    Polynomial.eval_mul,Polynomial.eval_C]
  exact sub_eq_zero.mpr hx

/-- Build the frame and record both triangular span inclusions. -/
theorem mon_frame [NoAtoms μ] (p : μ ≠ 0) (d : 0 ≤ D)
    (hs : ∀ᵐ x ∂μ, |x| ≤ D) (n : ℕ) :
    ∃ B : Frame μ D n, (∀ i < n+1, Span B.P (n+1) (mon i)) ∧
      (∀ i < n+1, Span mon (n+1) (B.P i)) := by
  have cm (i : ℕ) : Continuous (mon i) := continuous_id'.pow _
  obtain ⟨Q,a⟩ := build_initial hs cm (k:=n+2) (fun i _ => mon_free p i)
  have step (i : ℕ) (hi : i ≤ n) :
      Span Q (i+2) (fun x => x * Q i x) := by
    have eq (j : ℕ) (hj : j < i+1) : Span mon (i+2) (fun x => x * mon j x) := by
      have b := Span.basis mon (show j+1 < i+2 by omega)
      rw [show (fun x => x * mon j x) = mon (j+1) by funext x; simp only [mon,pow_succ']]
      exact b
    have u := (a.forward i (by omega)).times (fun x => x)
    have v : Span mon (i+2) (fun x => x * Q i x) := u.transport eq
    exact v.transport (fun j hj => (a.reverse j (by omega)).weaken hj)
  exact ⟨⟨d,hs,Q,a.cont,fun i j hi hj => a.orth i j (by omega) (by omega),step⟩,
    fun i hi => (a.reverse i (by omega)).weaken hi,
    fun i hi => (a.forward i (by omega)).weaken hi⟩

def restrict (F : Family) (r : ℕ) : Table r := fun i => F i.val

theorem linear_det {F G : Family} {r : ℕ} (h : ∀ i < r, Span G r (F i)) :
    ∃ a : ℝ, ∀ x, alt (restrict F r) x = a * alt (restrict G r) x := by
  have z (i : Fin r) : Span G r (F i.val) := h i i.isLt
  choose c e using z
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of (fun i j => c i j.val)
  refine ⟨A.det,fun x => ?_⟩
  have m : eval (restrict F r) x = A * eval (restrict G r) x := by
    ext i j
    rw [Matrix.mul_apply]
    change F i.val (x j) = ∑ k : Fin r, c i k.val * G k.val (x j)
    rw [e i (x j),← Fin.sum_univ_eq_sum_range]
  rw [alt,alt,m,det_mul]

def delta {r : ℕ} (x : Fin r → ℝ) :=
  ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (x j - x i)

def powerMatrix {r : ℕ} (x : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => x i ^ j.val

/-- Subtract x₀ times the preceding column, then expand on the first row. -/
theorem power_det {r : ℕ} (x : Fin r → ℝ) : (powerMatrix x).det = delta x := by
  induction r with
  | zero => simp [delta]
  | succ r ih =>
    let A : Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
      Matrix.of fun i => Fin.cons (1:ℝ) (fun j : Fin r => (x i - x 0) * x i ^ j.val)
    have e : (powerMatrix x).det = A.det := by
      apply det_eq_of_forall_col_eq_smul_add_pred (fun _ => x 0)
      · intro i; simp [A,powerMatrix]
      · intro i j; simp [A,powerMatrix,pow_succ]; ring
    have m : A.submatrix Fin.succ Fin.succ =
        Matrix.of (fun i j => (x i.succ - x 0) * powerMatrix (x ∘ Fin.succ) i j) := by
      ext i j
      simp [A,powerMatrix]
    have d : A.det = (∏ i : Fin r, (x i.succ - x 0)) * delta (x ∘ Fin.succ) := by
      rw [det_succ_row_zero,Finset.sum_eq_single 0 _ (by simp)]
      · rw [Fin.succAbove_zero,m,Matrix.det_mul_column,ih]
        simp [A]
      · intro j _ hj
        obtain ⟨k,rfl⟩ := j.eq_succ_of_ne_zero hj
        simp [A]
    rw [e,d]
    simp [delta,Fin.prod_univ_succ]

theorem mon_det {r : ℕ} (x : Fin r → ℝ) :
    alt (restrict mon r) x = delta x := by
  rw [alt,← Matrix.det_transpose]
  exact power_det x

theorem density [NoAtoms μ] (p : μ ≠ 0) (d : 0 ≤ D)
    (hs : ∀ᵐ x ∂μ, |x| ≤ D) (n : ℕ) :
    ∃ (B : Frame μ D n) (a : ℝ), 0 < a ∧ ∀ x, delta x ^ 2 = a * (alt B.table x)^2 := by
  obtain ⟨B,h,k⟩ := mon_frame p d hs n
  obtain ⟨a,e⟩ := linear_det h
  obtain ⟨b,r⟩ := linear_det k
  have nz : a ≠ 0 := by
    intro z
    have eq (x : Point n) : (alt B.table x)^2 = 0 := by
      change (alt (restrict B.P (n+1)) x)^2 = 0
      rw [r,e,z]
      ring
    have t := B.normalization
    simp_rw [eq,integral_zero] at t
    have v : 0 < normFactor (n+1) := by
      unfold normFactor
      exact_mod_cast Fintype.card_pos (α:=Equiv.Perm (Fin (n+1)))
    exact v.ne t
  refine ⟨B,a^2,sq_pos_of_ne_zero nz,fun x => ?_⟩
  rw [← mon_det,e,mul_pow]
  rfl

end OPAC038.Compact.Powers

namespace OPAC038.Compact.Powers
open ExpTilt Ensemble

def Z (μ : Measure ℝ) (r : ℕ) := ∫ x, delta x ^ 2 ∂pm μ r

def S {r : ℕ} (f : ℝ → ℝ) (x : Fin r → ℝ) := ∑ i, f (x i)

def average (μ : Measure ℝ) (r : ℕ) (f : ℝ → ℝ) :=
  (∫ x, S f x * delta x ^ 2 ∂pm μ r) / Z μ r

variable {μ : Measure ℝ} [IsFiniteMeasure μ] [NoAtoms μ] {D : ℝ}
variable (p : μ ≠ 0) (d : 0 ≤ D) (hs : ∀ᵐ x ∂μ, |x| ≤ D)

include p d hs in
theorem mass_pos (n : ℕ) : 0 < Z μ (n+1) := by
  obtain ⟨B,a,v,e⟩ := density p d hs n
  unfold Z
  simp_rw [e,integral_const_mul,B.normalization]
  have b : 0 < normFactor (n+1) := by
    unfold normFactor
    exact_mod_cast Fintype.card_pos (α:=Equiv.Perm (Fin (n+1)))
  exact mul_pos v b

theorem delta_cont {r : ℕ} : Continuous (@delta r) :=
  continuous_finset_prod _ (fun i _ =>
    continuous_finset_prod _ (fun j _ => (continuous_apply j).sub (continuous_apply i)))

theorem obs_cont {r : ℕ} {f : ℝ → ℝ} (hf : Continuous f) : Continuous (@S r f) :=
  continuous_finset_sum _ (fun i _ => hf.comp (continuous_apply i))

include p d hs in
theorem identify {n : ℕ} (B : Frame μ D n) {f : ℝ → ℝ} (hf : Continuous f)
    {a : ℝ} (e : ∀ x, delta x ^ 2 = a * (alt B.table x)^2) :
    average μ (n+1) f = B.mean f := by
  have h : (∫ x, (S f x - B.mean f) * delta x ^ 2 ∂pm μ (n+1)) = 0 := by
    have w (x : Point n) : (S f x - B.mean f) * delta x ^ 2 =
        a * (B.centered f x * (alt B.table x)^2) := by
      rw [e,mul_left_comm]
      rfl
    simp_rw [w,integral_const_mul,B.mean_zero hf,mul_zero]
  simp_rw [sub_mul] at h
  rw [integral_sub (box_integrable B ((obs_cont hf).mul (delta_cont.pow 2)))
      (box_integrable B (continuous_const.mul (delta_cont.pow 2))),integral_const_mul] at h
  exact (div_eq_iff (mass_pos p d hs n).ne').mpr (sub_eq_zero.mp h)

include p d hs in
/-- For every nonempty rank, the linear statistic in the compact squared
Vandermonde ensemble has a subgaussian bound independent of the rank. -/
theorem subgaussian (n : ℕ) {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f)
    (hl : ∀ x y, |f x - f y| ≤ L*|x-y|) (t : ℝ) :
    (∫ x, delta x ^ 2 * exp (t * (S f x - average μ (n+1) f)) ∂pm μ (n+1)) /
      Z μ (n+1) ≤ exp (L^2 * D^2 * t^2 / 2) := by
  obtain ⟨B,a,v,e⟩ := density p d hs n
  rw [div_le_iff₀ (mass_pos p d hs n),identify p d hs B hf e]
  have mass : Z μ (n+1) = a * normFactor (n+1) := by
    unfold Z
    simp_rw [e,integral_const_mul,B.normalization]
  have b (x : Point n) : delta x ^ 2 * exp (t * (S f x - B.mean f)) =
      a * ((alt B.table x)^2 * exp (t * B.centered f x)) := by
    rw [e,mul_assoc]
    rfl
  simp_rw [b,integral_const_mul]
  rw [mass,mul_comm (exp _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (B.subgaussian hf hl t) v.le

end OPAC038.Compact.Powers
