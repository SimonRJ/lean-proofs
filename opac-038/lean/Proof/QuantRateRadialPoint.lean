import QuantRateRadialTaylor
import QuantRateRadialRow
import QuantRateRadialConvertBase

/-! Exact scalar error, before summing or restricting to the low band. -/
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

variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def Ratio (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a) :=
  ∀ k, |p.ratioPref U x k - 1| ≤ 20 * ∑ j, (fittedSource a f).traceCost R k j

theorem point (pref : Ratio p U x) (l : NameAt a) (k : ↥(powers a f)) :
    let s := fittedSource a f
    let h := (k.val:ℝ)*s.width l.1
    |p.radialTerm U x l k| * s.size l.1 ≤
      (s.multiplicity k:ℝ) * (s.realWeight k l.1 / s.aligned k) *
        (4*h^2*exp h + 40*h*(∑ j, s.traceCost R k j)) := by
  intro s h
  let d := s.depth l.1
  let A := -(k.val:ℝ)*(p.labelExponent U x l - d)
  let B := -(k.val:ℝ)*(p.savedExponent U x l - d)
  have wp : 0 < s.width l.1 := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le _)
  have ha : |A| ≤ h := by
    unfold A
    rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((p.exponent_bound U x l.1
      (Fin.cast (width_eq a l.1).symm l.2)).trans (by change s.width l.1/4 ≤ _;linarith)) (by positivity)
  have hb : |B| ≤ h := by
    unfold B
    rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((p.saved_depth_close U x l).trans
      (by change s.width l.1/4 ≤ _;linarith)) (by positivity)
  have q := comparison ha hb (pref k) (p.cost k)
  let c := (s.multiplicity k:ℝ) * exp (-(k.val:ℝ)*d) / s.aligned k
  have cp : 0 ≤ c := div_nonneg (by positivity) (physical_aligned_pos k).le
  have e : p.radialTerm U x l k = c*((exp A-exp B)*p.ratioPref U x k - (A-B)) := by
    have ea : exp (-(k.val:ℝ)*p.labelExponent U x l) = exp (-(k.val:ℝ)*d) * exp A := by
      rw [← Real.exp_add];congr 1;unfold A;ring
    have eb : exp (-(k.val:ℝ)*p.savedExponent U x l) = exp (-(k.val:ℝ)*d) * exp B := by
      rw [← Real.exp_add];congr 1;unfold B;ring
    change (s.multiplicity k:ℝ) * ((exp (-(k.val:ℝ)*p.labelExponent U x l) -
      exp (-(k.val:ℝ)*p.savedExponent U x l)) * p.ratioPref U x k +
        (k.val:ℝ) * p.radialShift U x l * exp (-(k.val:ℝ)*d)) / s.aligned k = _
    rw [ea,eb]
    unfold c A B PreparedColumn.radialShift
    ring
  rw [e,abs_mul,abs_of_nonneg cp]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q cp)
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [FiniteSource.realWeight,show s.frequency k = k.val from rfl]
  unfold c d
  ring

include p in
theorem trace_linear (k : ↥(powers a f)) (i : Index a) :
    let s := fittedSource a f
    s.realWeight k i / s.aligned k * ((k.val:ℝ)*s.width i) ≤ s.traceCost R k i := by
  intro s
  have wp : 0 < s.width i := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le i)
  rw [s.real_traceCost]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (s.weight_nonneg k i) (physical_aligned_pos k).le)
  rw [show s.frequency k = k.val from rfl,FiniteSource.amplitude,abs_of_pos wp]
  have e := le_mul_of_one_le_right wp.le (by linarith only [p.safe.widths.one] : 1 ≤ R+1)
  linarith only [Real.add_one_le_exp ((k.val:ℝ)*(s.width i*(R+1))),
    mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) k.val),mul_nonneg (Nat.cast_nonneg (α:=ℝ) k.val) wp.le]

#print axioms point
#print axioms trace_linear
end Radial
end OPAC038.Torus.Iterated.Fitted.Outside

