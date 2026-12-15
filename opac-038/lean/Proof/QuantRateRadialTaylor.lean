import QuantRateExteriorDriftBase
import QuantRatePaddedPower
import QuantScalarDamp
import QuantMixedPower
import QuantRateRestoreBase
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

open Arc Comparison Chord
variable {R : ℝ}
namespace Radial

/-! Radial linearisation with the trace prefactor left variable. -/
theorem exp_increment {u h : ℝ} (hu : |u| ≤ h) :
    |exp u - 1 - u| ≤ h^2*exp h := by
  have hp := (abs_nonneg u).trans hu
  have z := Real.add_one_le_exp u
  have hi := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (exp_pos u).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hi
  have b : |exp u - 1| ≤ h * exp h := by
    have s := abs_le.mp hu
    apply abs_le.mpr
    constructor
    · have e := le_mul_of_one_le_right hp (Real.one_le_exp_iff.mpr hp)
      linarith only [z,s.1,e]
    · linarith only [hi,mul_le_mul_of_nonneg_right s.2 (exp_pos u).le,
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr s.2) hp]
  rw [abs_of_nonneg (by linarith only [z] : 0 ≤ exp u - 1 - u)]
  refine (show exp u - 1 - u ≤ u * (exp u - 1) by linarith only [hi]).trans
    ((le_abs_self _).trans ?_)
  rw [abs_mul,sq,mul_assoc]
  exact mul_le_mul hu b (abs_nonneg _) hp

theorem comparison {h q t A B : ℝ} (hA : |A| ≤ h) (hB : |B| ≤ h)
    (hq : |q-1| ≤ 20*t) (ht : t ≤ 1/100) :
    |(exp A-exp B)*q - (A-B)| ≤ 4*h^2*exp h + 40*h*t := by
  have h₀ := (abs_nonneg A).trans hA
  have hq₀ : |q| ≤ 2 := by
    have h := abs_le.mp hq
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h1 := (abs_sub (exp A-1-A) (exp B-1-B)).trans
      (add_le_add (exp_increment hA) (exp_increment hB))
  have h2 := (abs_sub A B).trans (add_le_add hA hB)
  rw [show (exp A-exp B)*q - (A-B) =
    ((exp A-1-A)-(exp B-1-B))*q + (A-B)*(q-1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h1 hq₀ (abs_nonneg _) (by positivity))
    (mul_le_mul h2 hq (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem damp {x w p t : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p)
    (hw : w ≤ p * exp (-x/2)) (hs : t ≤ 1/8) :
    w*((x*t)^2*exp (x*t)) ≤ 8*p*t^2 * (x * exp (-x/4)) := by
  have h : x ≤ 8 * exp (x/8) := by linarith only [add_one_le_exp (x/8)]
  have e := mul_le_mul_of_nonneg_right h (exp_pos (-x/2+x*t)).le
  rw [mul_assoc 8,← Real.exp_add] at e
  have r := Real.exp_le_exp.mpr (show x/8+(-x/2+x*t) ≤ -x/4 by
    linarith only [mul_le_mul_of_nonneg_left hs hx])
  have l := e.trans (mul_le_mul_of_nonneg_left r (by norm_num))
  rw [Real.exp_add] at l
  refine (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ (x*t)^2*exp (x*t))).trans ?_
  convert mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ p*t^2*x) using 1 <;> ring

#print axioms comparison
#print axioms damp
end Radial
end OPAC038.Torus.Iterated.Fitted.Outside

