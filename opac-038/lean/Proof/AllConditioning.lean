import AllEulerBound
import AllExactScaleBase

/-! Conditioning at the prescribed degree instead of averaging over a band. -/
noncomputable section
open Real Finset Filter Topology
namespace OPAC038.Tilt.ExactDegree
open Singletons
variable {N L n : ℕ}

theorem exponent_bound {n : ℕ} (hn : 0 < n) :
    -(Limit.alpha^2) ≤ 2*Limit.alpha*√(n:ℝ) -
      Limit.alpha^2*(lengthScale n:ℝ) - (n:ℝ)/lengthScale n := by
  have h := length_bounds n
  have hp := Limit.alpha_pos
  have a := (div_le_iff₀ hp).mp h.1
  have b : Limit.alpha^2*(lengthScale n:ℝ) ≤ Limit.alpha*√(n:ℝ)+Limit.alpha^2 := by
    have e := mul_le_mul_of_nonneg_left h.2.le (sq_nonneg Limit.alpha)
    refine e.trans_eq ?_
    rw [mul_add,mul_one,sq,mul_assoc Limit.alpha Limit.alpha (_ / _),mul_div_cancel₀ _ hp.ne']
  have c : (n:ℝ)/lengthScale n ≤ Limit.alpha*√(n:ℝ) := by
    rw [div_le_iff₀ (by exact_mod_cast length_positive hn : 0 < (lengthScale n:ℝ))]
    have d := mul_le_mul_of_nonneg_left a (sqrt_nonneg (n:ℝ))
    rw [Real.mul_self_sqrt (by positivity)] at d
    linarith only [d]
  linarith only [b,c]

theorem mass_lower {c : ℝ} (hc : 0 < c) (hn : 0 < n)
    (lb : c * exp (2*Limit.alpha*√(n:ℝ)) / ((n:ℝ)+1)^4096 ≤ (p n:ℝ)) :
    c * exp (-(Limit.alpha^2)) / ((n:ℝ)+1)^4096 ≤
      (p n:ℝ) * (Z (lengthScale n) N * exp (-((n:ℝ)/lengthScale n))) := by
  have u := Z_lower N (length_positive hn)
  have a := mul_le_mul lb (mul_le_mul_of_nonneg_right u (exp_pos (-((n:ℝ)/lengthScale n))).le)
    (by positivity) (Nat.cast_nonneg _)
  refine le_trans ?_ a
  rw [div_mul_eq_mul_div,mul_assoc c,← Real.exp_add,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [Real.exp_le_exp]
  linarith only [exponent_bound hn]

#print axioms mass_lower
end OPAC038.Tilt.ExactDegree
