import QuantSeriesJet
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact second differences of the principal logarithm. Both the
one-block Taylor remainder and the two-block rectangle are computed as
single integrals whose coefficients do not depend on point variables.
All affine segments stay in the right half-plane by endpoint tests. -/
noncomputable section
open MeasureTheory Set
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog

def line (S D : ℂ) (t : ℝ) : ℂ := S + (t:ℂ)*D
def diagCoeff (S D : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, - (1-(t:ℂ)) / line S D t ^ 2
def mixedCoeff (S D E : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, -(1:ℂ) / (line S D t * line (S+E) D t)

variable {S D E : ℂ} {r t : ℝ}

theorem line_re (a : r ≤ S.re) (b : r ≤ (S+D).re) (ht : t ∈ uIcc (0:ℝ) 1) :
    r ≤ (line S D t).re := by
  rw [uIcc_of_le zero_le_one] at ht
  have h := add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left b ht.1)
  simp only [line,Complex.add_re, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero] at h ⊢
  linarith only [h]

theorem line_ne (hr : 0 < r) (a : r ≤ S.re) (b : r ≤ (S+D).re)
    (ht : t ∈ uIcc (0:ℝ) 1) : line S D t ≠ 0 := by
  have h := hr.trans_le (line_re a b ht)
  intro e
  rw [e,Complex.zero_re] at h
  exact lt_irrefl _ h

theorem line_deriv (S D : ℂ) (t : ℝ) : HasDerivAt (line S D) D t := by
  simpa only [line,Complex.ofReal_one,one_mul]
    using (((hasDerivAt_id' t).ofReal_comp).mul_const D).const_add S

theorem line_log_deriv (hr : 0 < r) (a : r ≤ S.re) (b : r ≤ (S+D).re)
    (ht : t ∈ uIcc (0:ℝ) 1) :
    HasDerivAt (fun x => Complex.log (line S D x)) (D/line S D t) t :=
  (line_deriv S D t).clog_real (Or.inl (hr.trans_le (line_re a b ht)))

theorem log_diag (hr : 0 < r) (a : r ≤ S.re) (b : r ≤ (S+D).re) :
    Complex.log (S+D) - Complex.log S - D/S = diagCoeff S D * D * D := by
  let F := fun x : ℝ => Complex.log (line S D x) + (1-(x:ℂ)) * D/line S D x
  let g := fun x : ℝ => - (1-(x:ℂ)) / line S D x ^ 2 * D * D
  have deriv (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : HasDerivAt F (g x) x := by
    have e := line_ne hr a b hx
    have t1 := ((hasDerivAt_id' x).ofReal_comp.const_sub (1:ℂ)).mul_const D
    have q := (line_log_deriv hr a b hx).add (t1.div (line_deriv S D x) e)
    convert q using 1
    simp only [g,Complex.ofReal_one]
    field_simp
    ring
  have hc : ContinuousOn g (uIcc 0 1) := by
    intro x hx
    have h := line_ne hr a b hx
    unfold g
    have cl := (line_deriv S D x).continuousAt
    apply ContinuousAt.continuousWithinAt
    exact (((continuousAt_const.sub Complex.continuous_ofReal.continuousAt).neg.div
       (cl.pow 2) (pow_ne_zero _ h)).mul continuousAt_const).mul continuousAt_const
  have r0 := intervalIntegral.integral_eq_sub_of_hasDerivAt deriv hc.intervalIntegrable
  unfold diagCoeff
  rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_mul_const]
  change _ = ∫ t in (0:ℝ)..1, g t
  rw [r0]
  simp [F,line]
  ring

theorem log_mixed (hr : 0 < r) (a : r ≤ S.re) (b : r ≤ (S+D).re)
    (c : r ≤ (S+E).re) (d : r ≤ (S+E+D).re) :
    (Complex.log (S+E+D) - Complex.log (S+E)) -
       (Complex.log (S+D) - Complex.log S) = mixedCoeff S D E * D * E := by
  let F := fun x : ℝ => Complex.log (line (S+E) D x) - Complex.log (line S D x)
  let g := fun x : ℝ => -(1:ℂ) / (line S D x * line (S+E) D x) * D * E
  have deriv (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) : HasDerivAt F (g x) x := by
    have e := line_ne hr a b hx
    have f := line_ne hr c d hx
    have q := (line_log_deriv hr c d hx).sub (line_log_deriv hr a b hx)
    convert q using 1
    unfold g
    field_simp
    unfold line
    ring
  have hc : ContinuousOn g (uIcc 0 1) := by
    intro x hx
    have h := mul_ne_zero (line_ne hr a b hx) (line_ne hr c d hx)
    unfold g
    have cl := (line_deriv S D x).continuousAt.mul (line_deriv (S+E) D x).continuousAt
    apply ContinuousAt.continuousWithinAt
    exact ((continuousAt_const.div cl h).mul continuousAt_const).mul continuousAt_const
  have r0 := intervalIntegral.integral_eq_sub_of_hasDerivAt deriv hc.intervalIntegrable
  unfold mixedCoeff
  rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_mul_const]
  change _ = ∫ t in (0:ℝ)..1, g t
  rw [r0]
  simp [F,line]
  ring

theorem mixedCoeff_bound (hr : 0 < r) (a : r ≤ S.re) (b : r ≤ (S+D).re)
    (c : r ≤ (S+E).re) (d : r ≤ (S+E+D).re) :
    ‖mixedCoeff S D E‖ ≤ 1/r^2 := by
  unfold mixedCoeff
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1/r^2) ?_).trans_eq (by simp)
  intro x hx
  have h := uIoc_subset_uIcc hx
  rw [norm_div,norm_neg,norm_one,norm_mul]
  exact one_div_le_one_div_of_le (by positivity)
    ((sq r).trans_le (mul_le_mul ((line_re a b h).trans (Complex.re_le_norm _))
      ((line_re c d h).trans (Complex.re_le_norm _)) hr.le (norm_nonneg _)))

theorem diagCoeff_bound (hr : 0 < r) (a : r ≤ S.re) (b : r ≤ (S+D).re) :
    ‖diagCoeff S D‖ ≤ 1/r^2 := by
  unfold diagCoeff
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1/r^2) ?_).trans_eq (by simp)
  intro x hx
  have h := uIoc_subset_uIcc hx
  have h1 := h
  rw [uIcc_of_le zero_le_one] at h1
  rw [norm_div,norm_neg,norm_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1.2)]
  exact div_le_div₀ (by norm_num) (by linarith only [h1.1]) (by positivity)
    (pow_le_pow_left₀ hr.le ((line_re a b h).trans (Complex.re_le_norm _)) _)

#print axioms log_diag
#print axioms log_mixed
#print axioms diagCoeff_bound
#print axioms mixedCoeff_bound
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog

