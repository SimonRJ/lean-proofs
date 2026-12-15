import QuantLogScalar

/-! The diagonal coefficient is near −1/2 whenever the two trace
endpoints are near one. The line stays in the right half-plane,
and the estimate is uniform over the size of the increment. -/
noncomputable section
open MeasureTheory Set
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog

theorem weight_integral : (∫ t in (0:ℝ)..1, 1-(t:ℂ)) = 1/2 := by
  let h := fun t : ℝ => (t:ℂ) - ((t:ℂ)*(t:ℂ))/2
  have d (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt h (1-(t:ℂ)) t := by
    have e := (hasDerivAt_id' t).ofReal_comp
    convert e.sub ((e.mul e).div_const (2:ℂ)) using 1
    push_cast
    ring
  have c : Continuous (fun t : ℝ => 1-(t:ℂ)) := continuous_const.sub Complex.continuous_ofReal
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable _ _)]
  simp only [h,Complex.ofReal_one,Complex.ofReal_zero]
  ring

theorem line_distance {S D : ℂ} {ε t : ℝ}
    (u : ‖S-1‖ ≤ ε) (v : ‖S+D-1‖ ≤ ε) (ht : t ∈ uIcc (0:ℝ) 1) :
    ‖line S D t - 1‖ ≤ ε := by
  rw [uIcc_of_le zero_le_one] at ht
  rw [show line S D t - 1 = ((1-t:ℝ):ℂ)*(S-1)+(t:ℂ)*(S+D-1) by
    unfold line;push_cast;ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left v ht.1)).trans_eq (by ring)

theorem inverse_sq_error {z : ℂ} {ε : ℝ} (h : 99/100 ≤ z.re) (he : ‖z-1‖ ≤ ε) :
    ‖1-1/z^2‖ ≤ 10*ε := by
  have h₀ : 1/2 ≤ ‖z‖ := (by norm_num : (1:ℝ)/2 ≤ 99/100).trans (h.trans (Complex.re_le_norm _))
  have n : z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le h₀)
  rw [show 1-1/z^2 = (z-1)*(1/z+1/z^2) by field_simp;ring,norm_mul]
  have b : ‖1/z+1/z^2‖ ≤ 10 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div,norm_div,norm_one,norm_pow]
    exact (add_le_add (one_div_le_one_div_of_le (by norm_num) h₀)
      (one_div_le_one_div_of_le (by norm_num)
        (pow_le_pow_left₀ (by norm_num) h₀ 2))).trans (by norm_num)
  rw [mul_comm]
  exact mul_le_mul b he (norm_nonneg _) (by norm_num)

theorem diagCoeff_close {S D : ℂ} {ε : ℝ}
    (a : 99/100 ≤ S.re) (b : 99/100 ≤ (S+D).re)
    (u : ‖S-1‖ ≤ ε) (v : ‖S+D-1‖ ≤ ε) :
    ‖diagCoeff S D + 1/2‖ ≤ 10*ε := by
  have c : ContinuousOn (fun t : ℝ => -(1-(t:ℂ)) / line S D t ^ 2) (uIcc (0:ℝ) 1) := by
    intro x hx
    have h := line_ne (by norm_num : (0:ℝ) < 99/100) a b hx
    have cl := (line_deriv S D x).continuousAt
    exact ((continuousAt_const.sub Complex.continuous_ofReal.continuousAt).neg.div
      (cl.pow 2) (pow_ne_zero _ h)).continuousWithinAt
  have g : Continuous (fun t : ℝ => 1-(t:ℂ)) := continuous_const.sub Complex.continuous_ofReal
  rw [diagCoeff,← weight_integral,← intervalIntegral.integral_add c.intervalIntegrable
    (g.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=10*ε) ?_).trans_eq (by simp)
  intro t ht
  have h := uIoc_subset_uIcc ht
  have h' := h
  rw [uIcc_of_le zero_le_one] at h'
  rw [show -(1-(t:ℂ)) / line S D t ^ 2 + (1-(t:ℂ)) =
      (1-(t:ℂ))*(1-1/line S D t ^ 2) by ring,norm_mul]
  have l : ‖1-(t:ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h'.2)]
    exact sub_le_self _ h'.1
  exact (mul_le_of_le_one_left (norm_nonneg _) l).trans
    (inverse_sq_error (line_re a b h) (line_distance u v h))

#print axioms diagCoeff_close
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
