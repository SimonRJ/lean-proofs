import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The exact scalar integral for later block widths

Euler's integral at 2 gives the mass of the comparison density
t exp(-t). The denominator of the width integral lies in [1,1+p]
on the entire positive half-line.
-/

noncomputable section
open MeasureTheory Real Set
namespace OPAC038.Torus.Iterated.Fitted.Outside

def widthJ (p : ℝ) :=
  ∫ t in Ioi (0:ℝ), t * (p * exp (-t) / (1 + p * exp (-t)))

private theorem widthBase_integrable (c : ℝ) :
    IntegrableOn (fun t : ℝ => c * (exp (-t) * t)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s:=1+1) (by norm_num)
  simp only [add_sub_cancel_right, Real.rpow_one] at h
  exact h.const_mul c

private theorem widthBase_integral (c : ℝ) :
    (∫ t in Ioi (0:ℝ), c * (exp (-t) * t)) = c := by
  have h := Real.Gamma_eq_integral (s:=1+1) (by norm_num)
  rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul] at h
  simp only [add_sub_cancel_right, Real.rpow_one] at h
  rw [integral_const_mul, ← h, mul_one]

private theorem widthJ_comparison {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    p/(1+p) * (exp (-t) * t) ≤ t * (p * exp (-t) / (1 + p * exp (-t))) ∧
    t * (p * exp (-t) / (1 + p * exp (-t))) ≤ p * (exp (-t) * t) := by
  have he : p * exp (-t) ≤ p :=
    mul_le_of_le_one_right hp.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))
  rw [← mul_div_assoc, show t * (p * exp (-t)) = p * (exp (-t) * t) by ring,
    div_mul_eq_mul_div]
  constructor
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add_left he _)
  · exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))

theorem widthJ_integrable {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ => t * (p * exp (-t) / (1 + p * exp (-t)))) (Ioi 0) := by
  have hm : Measurable (fun t : ℝ => t * (p * exp (-t) / (1 + p * exp (-t)))) := by
    fun_prop
  refine Integrable.mono' (widthBase_integrable p) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  have ht' : 0 < t := ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact (widthJ_comparison hp ht').2

theorem widthJ_bounds {p : ℝ} (hp : 0 < p) :
    p/(1+p) ≤ widthJ p ∧ widthJ p ≤ p := by
  constructor
  · exact (widthBase_integral _).symm.trans_le
      (setIntegral_mono_on (widthBase_integrable _) (widthJ_integrable hp)
        measurableSet_Ioi fun _ ht => (widthJ_comparison hp ht).1)
  · exact (setIntegral_mono_on (widthJ_integrable hp) (widthBase_integrable p)
        measurableSet_Ioi fun _ ht => (widthJ_comparison hp ht).2).trans_eq
      (widthBase_integral p)

#print axioms widthJ_integrable
#print axioms widthJ_bounds
end OPAC038.Torus.Iterated.Fitted.Outside

