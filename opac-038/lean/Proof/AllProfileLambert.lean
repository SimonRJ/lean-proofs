import AnalyticHeights
import AsymptoticDivisor
import SliceBasel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-! A geometric majorant and minorant with a bounded additive error. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.Tilt.AllProfile
open Singletons Limit

def geom (x : ℝ) := exp (-x)/(1-exp (-x))^2

theorem geom_sum {x : ℝ} (hx : 0 < x) :
    HasSum (fun d : ℕ => (d:ℝ)*exp (-x*d)) (geom x) := by
  have v : ‖exp (-x)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),Real.exp_lt_one_iff]
    linarith
  convert hasSum_coe_mul_geometric_of_norm_lt_one v using 1
  ext d
  rw [mul_comm (-x), Real.exp_nat_mul]

theorem geom_exact (x : ℝ) : geom x = 1/(2*sinh (x/2))^2 := by
  have e : (2*sinh (x/2)) * exp (-(x/2)) = 1-exp (-x) := by
    rw [Real.sinh_eq, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), sub_mul,
      ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      show -(x/2) + -(x/2) = -x by ring]
  rw [geom,← e,mul_pow,← Real.exp_nat_mul]
  simp only [Nat.cast_ofNat,show (2:ℝ)* -(x/2) = -x by ring]
  rw [mul_comm ((2*sinh (x/2))^2), ← div_div, div_self (exp_pos _).ne']

theorem sinh_upper {y : ℝ} (hy : 0 ≤ y) : sinh y ≤ y * cosh y := by
  have h := continuous_cosh.intervalIntegrable (μ:=MeasureTheory.volume) 0 y
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => Real.hasDerivAt_sinh a) h
  have a := intervalIntegral.integral_mono_on hy h (intervalIntegrable_const (c:=cosh y))
    (fun a ha => Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg ha.1,abs_of_nonneg hy];exact ha.2))
  rwa [e,Real.sinh_zero,sub_zero,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at a

theorem geom_bounds {x : ℝ} (hx : 0 < x) :
    1/x^2 - 1 ≤ geom x ∧ geom x ≤ 1/x^2 := by
  have hp : 0 < sinh (x/2) := Real.sinh_pos_iff.mpr (by positivity)
  rw [geom_exact]
  have k : 0 ≤ x/2 := by positivity
  constructor
  · have t := pow_le_pow_left₀ hp.le (sinh_upper k) 2
    rw [mul_pow,Real.cosh_sq] at t
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [t,mul_nonneg (sq_nonneg x) (sq_nonneg (sinh (x/2)))]
  · exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hx.le (by linarith only [Real.self_le_sinh_iff.mpr k]) 2)

#print axioms geom_sum
#print axioms geom_bounds
end OPAC038.Tilt.AllProfile
