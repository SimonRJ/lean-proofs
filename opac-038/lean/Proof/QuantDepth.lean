import FittedAngles

/-! The physical and reference suffix nodes in the common frame
are measured relative to the selected top pivot. The high-frequency
depth inequalities include cells with no retained coordinates. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def physicalLater (i : Fin a.tail.length) (v : Fin (laterDim a i)) : ℂ :=
  Complex.exp (-((fittedSource a f).depth i.succ:ℂ) +
    ((2*π:ℝ):ℂ) * Complex.I *
      ((Clipped.rel (x i.succ v):ℂ) + p.shiftAt U x i.succ v))

def referenceLater (i : Fin a.tail.length) (v : Fin (laterDim a i)) : ℂ :=
  fittedNode f U i.succ ((p.safe.widths.geom U).savedEntry x i.succ (Fin.cast (suffix_size a i) v))

def laterA (k : Fin (tail a)) : ℂ :=
  p.physicalLater U x (byBlock a k).1 (byBlock a k).2

def laterB (k : Fin (tail a)) : ℂ :=
  p.referenceLater U x (byBlock a k).1 (byBlock a k).2

theorem physicalLater_norm (i : Fin a.tail.length) (v : Fin (laterDim a i)) :
    ‖p.physicalLater U x i v‖ = exp (-p.exponentAt U x i.succ v) := by
  rw [physicalLater,Complex.norm_exp,exponentAt]
  congr 1
  simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.add_im]
  ring

theorem referenceLater_norm (i : Fin a.tail.length) (v : Fin (laterDim a i)) :
    let y := (p.safe.widths.geom U).savedEntry x i.succ (Fin.cast (suffix_size a i) v)
    ‖p.referenceLater U x i v‖ =
      exp (-((fittedSource a f).depth i.succ +
        (fittedSource a f).width i.succ * (Coupled.ext (U.u i.succ) y).im)) := by
  intro y
  have hy : y.im = 0 := by
    unfold y Geometry.savedEntry
    split <;> simp
  rw [referenceLater,fittedNode,Complex.norm_exp]
  change exp ((-((fittedSource a f).depth i.succ:ℂ) +
    (((fittedSource a f).width i.succ:ℂ)*(y+Coupled.ext (U.u i.succ) y))*Complex.I).re) = _
  congr 1
  simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.add_im,hy]
  ring

include p in
theorem depth_lower (i : Fin a.tail.length) {y : ℝ}
    (e : |y - (fittedSource a f).depth i.succ| ≤ (fittedSource a f).width i.succ / 4) :
    3*(a.M:ℝ)^(-(2:ℝ)/3)/4 ≤ y := by
  have mo : 1 ≤ (a.M:ℝ) := by
    exact_mod_cast (show 1 ≤ a.M by have := big_M a.S.toSampling; omega)
  have low : (a.M:ℝ)^(-(2:ℝ)/3) ≤ laterDepth a i :=
    (Saddle.radii (L:=a.tail.length) (l:=i.val+1) mo (by omega) i.isLt).1
  have tiny := scale_tiny p i i.succ le_rfl
  rw [depth_later] at e
  linarith only [low,tiny,(abs_le.mp e).1,later_pos a i]

theorem depthA (k : Fin (tail a)) :
    ‖p.laterA U x k‖ ≤ exp (-(3*(a.M:ℝ)^(-(2:ℝ)/3)/4)) := by
  rw [laterA,physicalLater_norm,Real.exp_le_exp,neg_le_neg_iff]
  exact p.depth_lower _ (p.exponent_bound U x _ _)

theorem depthB (k : Fin (tail a)) :
    ‖p.laterB U x k‖ ≤ exp (-(3*(a.M:ℝ)^(-(2:ℝ)/3)/4)) := by
  rw [laterB,referenceLater_norm,Real.exp_le_exp,neg_le_neg_iff]
  let i := (byBlock a k).1
  apply p.depth_lower i
  have w := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le i.succ)
  rw [add_sub_cancel_left,abs_mul,abs_of_pos w]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
    ((Coupled.ext_norm _ _).trans ((norm_le_pi_norm U.u _).trans U.bound))) w.le).trans_eq ?_
  ring

#print axioms physicalLater_norm
#print axioms referenceLater_norm
#print axioms depthA
#print axioms depthB
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside

