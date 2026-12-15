import AllScaleTrim

/-! Uniform pointwise reduction of all six damped moments to the
first moment. The denominator uses at most half of the exponent. -/
noncomputable section
open Real
namespace OPAC038.Tilt.ExactDegree.Decay

variable {D k b a ξ R : ℝ} {h j : ℕ}

theorem denominator (r : 0 < R) {x : ℝ} (p : 0 ≤ x)
    (d : R*exp (-x) ≤ D) (hh : h ≤ 2) :
    R^h ≤ D^h * exp (2*x) := by
  have v : R ≤ D*exp x := by
    have e := mul_le_mul_of_nonneg_right d (exp_pos x).le
    rwa [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one] at e
  have es : 0 < D := lt_of_lt_of_le (by positivity) d
  have w := pow_le_pow_left₀ r.le v h
  rw [mul_pow,← exp_nat_mul] at w
  refine w.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) p

theorem frequency (z : 0 ≤ k) (p : 0 < a) (u : 0 < ξ)
    (jp : 1 ≤ j) (jl : j ≤ 2) :
    k^j*a^j ≤ (1+4/ξ)*exp (ξ*a/4*k)*(k*a) := by
  have t : 0 ≤ ξ*a/4*k := by positivity
  have e := Real.add_one_le_exp (ξ*a/4*k)
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · simp only [pow_one]
    exact le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (by simp only [le_add_iff_nonneg_right]; positivity)
        (by linarith only [t,e]))
  · calc
      _ = (4/ξ)*(ξ*a/4*k)*(k*a) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul
        (le_add_of_nonneg_left zero_le_one) (by linarith only [e]) t
        (by positivity)) (by positivity)

theorem term (z : 0 ≤ k) (f : 0 ≤ b) (p : 0 < a) (u : 0 < ξ) (r : 0 < R)
    (d : R*exp (-k*ξ*a/4) ≤ D) (jp : 1 ≤ j) (jl : j ≤ 2) (hh : h ≤ 2) :
    b * k^j * exp (-k*ξ*a) / D^h * (R^h*a^j) ≤
      ((1+4/ξ)*a) * (exp (-(ξ*a/4*k)) * (k*b)) := by
  let x := ξ*a/4*k
  have e : 0 < D := lt_of_lt_of_le (by positivity) d
  have g : R^h ≤ D^h * exp (2*x) := denominator r (by unfold x; positivity)
    (by rw [show -x = -k*ξ*a/4 by unfold x; ring]; exact d) hh
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ = b*exp (-k*ξ*a) * (k^j*a^j)*R^h := by ring
    _ ≤ b*exp (-k*ξ*a) * ((1+4/ξ)*exp x*(k*a)) * (D^h * exp (2*x)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (frequency z p u jp jl)
        (by positivity)) g (by positivity) (by positivity)
    _ = (1+4/ξ)*a * ((exp (-k*ξ*a)*exp x*exp (2*x)) * (k*b)) * D^h := by ring
    _ = _ := by rw [← exp_add,← exp_add,show -k*ξ*a+x+2*x = -(ξ*a/4*k) by unfold x; ring]

#print axioms term
end OPAC038.Tilt.ExactDegree.Decay

