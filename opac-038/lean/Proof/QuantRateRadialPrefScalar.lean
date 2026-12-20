import QuantRateRadialPrefBase

/-! Elementary real estimates for the aligned radial normalization. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth WindowLaw Spin
open Stage.ClippedProduct Stage.Volume Coupled
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace RadialPref

theorem close_factor {k t d v : ℝ} (hk : 0 ≤ k) (h : |t-d| ≤ v) :
    |exp (-k*t) - exp (-k*d)| ≤ exp (-k*d) * (3 * (exp (k*v) - 1)) := by
  have h₀ : |-(k*(t-d))| ≤ k*v := by
    rw [abs_neg,abs_mul,abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left h hk
  have h₁ : |exp (-(k*(t-d))) - 1| ≤ 3 * (exp (k*v) - 1) := by
    have a := Real.exp_le_exp.mpr (abs_le.mp h₀).2
    have b := Real.add_one_le_exp (-(k*(t-d)))
    have c := Real.add_one_le_exp (k*v)
    apply abs_le.mpr
    constructor <;> linarith only [a,b,c,abs_le.mp h₀]
  rw [show -k*t = -k*d + -(k*(t-d)) by ring,exp_add,← mul_sub_one,abs_mul,
    abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left h₁ (exp_pos _).le

theorem numeric {x y z e : ℝ}
    (hx : |x-1| ≤ e) (hy : |y-1| ≤ e) (hz : |z-1| ≤ e) (he : e ≤ 1/100) :
    |(x+y)/(2*z^2) - 1| ≤ 20 * e := by
  have ep := (abs_nonneg _).trans hz
  have p : 0 < z := by linarith only [abs_le.mp hz,he]
  have h : |z^2 - 1| ≤ 3*e := by
    rw [show z^2 - 1 = (z-1)*(z+1) by ring, abs_mul,abs_of_pos (by positivity : 0 < z+1)]
    rw [mul_comm (3:ℝ)]
    exact mul_le_mul hz (by linarith only [abs_le.mp hz,he]) (by positivity) ep
  have el : e ≤ 2*e*z^2 := by
    linarith only [mul_le_mul_of_nonneg_left (show 1/2 ≤ z^2 by linarith only [abs_le.mp h,he]) ep]
  rw [div_sub_one (by positivity : 2*z^2 ≠ 0),abs_div,
    abs_of_pos (by positivity : 0 < 2*z^2),div_le_iff₀ (by positivity : 0 < 2*z^2)]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hx,abs_le.mp hy,abs_le.mp h,ep,el]

theorem scaled {x y z d e : ℝ} (hd : 0 < d)
    (hx : |x/d - 1| ≤ e) (hy : |y/d - 1| ≤ e) (hz : |z/d - 1| ≤ e) (he : e ≤ 1/100) :
    |d*(x+y)/(2*z^2) - 1| ≤ 20*e := by
  have h := numeric hx hy hz he
  rw [show (x/d + y/d)/(2*(z/d)^2) = d*(x+y)/(2*z^2) by
    by_cases hz0 : z = 0
    · simp [hz0]
    field_simp
    <;> ring] at h
  exact h

#print axioms close_factor
#print axioms scaled
end RadialPref
end OPAC038.Torus.Iterated.Fitted.Outside
