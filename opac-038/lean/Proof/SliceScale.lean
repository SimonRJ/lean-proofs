import WeylPayment

/-!
Finite calibration by geometric derivatives. For every frequency h,
the complete derivative series differs from L/h² by at most 1/(4L).
A telescoping remainder formula keeps the truncation proof finite.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Tilt.Sweep

/-- A trapezoid bound obtained by integrating the supporting-line inequality. -/
theorem trapezoid {x : ℝ} (p : 0 < x) :
    2*(1-exp (-x)) ≤ x*(1+exp (-x)) := by
  let F (t : ℝ) := (2+t)*exp (-t) + t
  let f (t : ℝ) := 1-(1+t)*exp (-t)
  have d (t : ℝ) : HasDerivAt F (f t) t := by
    apply ((((hasDerivAt_id' t).const_add 2).mul (hasDerivAt_id' t).neg.exp).add
      (hasDerivAt_id' t)).congr_deriv
    unfold f
    ring
  have c : Continuous f := by unfold f; fun_prop
  have a : 0 ≤ ∫ t in (0:ℝ)..x, f t := by
    apply intervalIntegral.integral_nonneg p.le
    intro t _
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_pos (-t)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at h
    unfold f
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (c.intervalIntegrable 0 x)] at a
  simp only [F,neg_zero,exp_zero] at a
  linarith only [a]

/-- The sharp global bound on the scalar geometric derivative. -/
theorem geometric_sharp {x : ℝ} (p : 0 < x) :
    1/x^2 - 1/4 ≤ exp (-x)/(1-exp (-x))^2 ∧
    exp (-x)/(1-exp (-x))^2 ≤ 1/x^2 := by
  have m : 0 < 1-exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  constructor
  · have b := pow_le_pow_left₀ (show 0 ≤ 2*(1-exp (-x)) by positivity) (trapezoid p) 2
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [b]
  · have a := pow_le_pow_left₀ (center_bounds p).1 (half_decay p) 2
    rw [center, div_pow,mul_pow,sq (exp (-(x/2))),← exp_add,
        show -(x/2) + -(x/2) = -x by ring,div_le_iff₀ (by positivity)] at a
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_mul_le_mul_left _ (exp_pos (-x))
    linarith only [a]

namespace ScaleSum

def wave (L h : ℝ) (k : ℕ) :=
  (((k:ℝ)+1)/L)*exp (-(h*(((k:ℝ)+1)/L)))

def full (L h : ℝ) := (exp (-(h/L))/(1-exp (-(h/L)))^2)/L

def rest (L h : ℝ) (T : ℕ) :=
  exp (-(h/L))^T * (full L h + (T:ℝ)/L * (exp (-(h/L))/(1-exp (-(h/L)))))

variable {L h : ℝ}

theorem full_bounds (p : 0 < L) (u : 0 < h) :
    L/h^2 - 1/(4*L) ≤ full L h ∧ full L h ≤ L/h^2 := by
  obtain ⟨a,b⟩ := geometric_sharp (div_pos u p)
  unfold full
  constructor
  · apply le_trans _ (div_le_div_of_nonneg_right a p.le)
    exact le_of_eq (by field_simp;ring)
  · apply (div_le_div_of_nonneg_right b p.le).trans
    exact le_of_eq (by field_simp;ring)

theorem ratio_bound (p : 0 < L) (u : 0 < h) :
    exp (-(h/L))/(1-exp (-(h/L))) ≤ L/h := by
  have a := (center_bounds (div_pos u p)).2
  rw [center,mul_div_assoc] at a
  have b := (le_div_iff₀' (div_pos u p)).mpr a
  simpa only [one_div_div] using b

theorem difference (p : 0 < L) (u : 0 < h) (k : ℕ) :
    rest L h k - rest L h (k+1) = wave L h k := by
  have m : 0 < 1-exp (-(h/L)) := sub_pos.mpr (exp_lt_one_iff.mpr (by
    exact neg_neg_of_pos (div_pos u p)))
  have e : exp (-(h*(((k:ℝ)+1)/L))) = exp (-(h/L))^k * exp (-(h/L)) := by
    rw [← Real.exp_nat_mul,← exp_add]
    congr 1
    ring
  rw [rest,rest,wave,e,pow_succ,Nat.cast_succ,full]
  generalize exp (-(h/L)) = q at m ⊢
  field_simp
  ring

theorem partial_sum (p : 0 < L) (u : 0 < h) (T : ℕ) :
    (∑ k ∈ range T, wave L h k) = full L h - rest L h T := by
  induction T with
  | zero => simp [rest]
  | succ T ih =>
    rw [sum_range_succ,ih,← difference p u T]
    ring

theorem upper (p : 0 < L) (u : 0 < h) (T : ℕ) :
    (∑ k ∈ range T, wave L h k) ≤ L/h^2 := by
  have m : 0 < 1-exp (-(h/L)) := sub_pos.mpr (exp_lt_one_iff.mpr
    (neg_neg_of_pos (div_pos u p)))
  have t : 0 ≤ rest L h T := by unfold rest full; positivity
  rw [partial_sum p u]
  exact (sub_le_self _ t).trans (full_bounds p u).2

end ScaleSum

theorem expand_center {x : ℝ} (p : 0 < x) (H : ℕ) :
    center x = (∑ i ∈ range H, x * exp (-(((i:ℝ)+1)*x))) +
      exp (-((H:ℝ)*x))*center x := by
  have m : 0 < 1-exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have a : center x = x * exp (-x) + exp (-x) * center x := by
    unfold center
    field_simp
    ring
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ,Nat.cast_succ,add_mul,one_mul,neg_add,exp_add]
    linarith only [ih,congrArg (fun z => exp (-((H:ℝ)*x))*z) a]

theorem scaled_geometric {a : ℝ} (p : 0 < a) (T : ℕ) :
    (∑ k ∈ range T, exp (-(a*((k:ℝ)+1)))) ≤ 1/a := by
  have m : 0 < 1-exp (-a) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have e (k : ℕ) : exp (-(a*((k:ℝ)+1))) = exp (-a)^k * exp (-a) := by
    rw [← exp_nat_mul,← exp_add];congr 1;ring
  simp_rw [e,← Finset.sum_mul]
  have b : (∑ k ∈ range T, exp (-a)^k) * exp (-a) ≤ exp (-a)/(1-exp (-a)) := by
    rw [le_div_iff₀ m,mul_right_comm,geom_sum_mul_neg]
    linarith only [mul_nonneg (pow_nonneg (exp_pos (-a)).le T) (exp_pos (-a)).le]
  exact b.trans (by simpa using ScaleSum.ratio_bound (by norm_num : (0:ℝ)<1) p)

end OPAC038.Tilt.Sweep
