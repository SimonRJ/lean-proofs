import QuantRateMask
import QuantRateFormulaAction
import QuantRateCurvatureCore

/-! Translation-invariant differences of the physical logarithms. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

namespace Formula
variable {R : ℝ}

def oneBody (f : ℕ → ℕ) (U : Fields a R) (i : Index a) (x : ℂ) : ℂ :=
  -((fittedSource a f).height i:ℂ) * (ExteriorProduct.angle f U i x * Complex.I) +
    (a.fittedPlan.ks.get i:ℂ) * x^2/2

def singleBase (f : ℕ → ℕ) (U : Fields a R) :=
  ∑ i, (a.fittedPlan.ks.get i:ℂ) * ∫ x, oneBody f U i x ∂laws a R i

theorem oneBody_cont (hr : 1 ≤ R) (f : ℕ → ℕ) (U : Fields a R) (i : Index a) :
    ContinuousOn (oneBody f U i) (closedBall 0 R) := by
  have h := (U.holo i).continuousOn_ball.mono (closedBall_subset_closedBall (by linarith : R ≤ 16*R))
  unfold oneBody ExteriorProduct.angle FiniteSource.node
  exact (continuousOn_const.mul ((continuousOn_const.mul (continuousOn_id.add h)).mul
    continuousOn_const)).add ((continuousOn_const.mul (continuousOn_id.pow 2)).div_const _)

variable (s : Solution a f R) (w : Widths a f R)
include w

theorem shift_node (i : Index a) {x : ℂ} (hx : ‖x‖ ≤ R) :
    ExteriorProduct.angle f s.U i x =
      ((fittedSource a f).width i:ℂ) * FiniteSource.node s.v i x -
      ((fittedSource a f).width (first a):ℂ)*Coupled.ext (s.v (first a)) 0 := by
  have pos : 0 < (fittedSource a f).width i := w.rad_pos.trans_le (w.rad_le i)
  unfold ExteriorProduct.angle FiniteSource.node
  rw [s.shift,mul_add,Reality.angular_translation (top:=first a) s.analytic i pos
    (by linarith only [hx,w.one])]
  ring

theorem shift_cross (i j : Index a) {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    (fittedSource a f).crossLog i j (FiniteSource.node s.U.u i x) (FiniteSource.node s.U.u j y) =
    (fittedSource a f).crossLog i j (FiniteSource.node s.v i x) (FiniteSource.node s.v j y) := by
  have hi := shift_node s w i hx
  have hj := shift_node s w j hy
  unfold ExteriorProduct.angle at hi hj
  unfold FiniteSource.crossLog
  rw [hi,hj,sub_sub_sub_cancel_right]

theorem shift_sine (i : Index a) {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    (fittedSource a f).sineLog i (FiniteSource.node s.U.u i x) (FiniteSource.node s.U.u i y) =
    (fittedSource a f).sineLog i (FiniteSource.node s.v i x) (FiniteSource.node s.v i y) := by
  have hi := shift_node s w i hx
  have hj := shift_node s w i hy
  unfold ExteriorProduct.angle at hi hj
  have eq := congrArg₂ (· - ·) hi hj
  dsimp only at eq
  rw [sub_sub_sub_cancel_right,← mul_sub,← mul_sub] at eq
  unfold FiniteSource.sineLog
  rw [eq]

theorem shift_interaction (i j : Index a) {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    rawInteraction f s.U i j (x,y) =
    (fittedSource a f).oriented i j (FiniteSource.node s.v i x) (FiniteSource.node s.v j y) := by
  unfold rawInteraction FiniteSource.oriented
  split
  · exact shift_cross s w i j hx hy
  · exact shift_cross s w j i hy hx

theorem shift_wall (i : Index a) {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    logDisk f s.U i (x,y) = Complex.log (1 + TransportFix.dd (Coupled.ext (s.v i)) x y) +
      (fittedSource a f).sineLog i (FiniteSource.node s.v i x) (FiniteSource.node s.v i y) := by
  rw [← shift_sine s w i hx hy,← s.dd_translation w.one i (by linarith [w.one] : ‖x‖ ≤ 4*R)
    (by linarith [w.one] : ‖y‖ ≤ 4*R)]
  rfl

#print axioms oneBody_cont
#print axioms shift_node
#print axioms shift_interaction
#print axioms shift_wall
end Formula
end OPAC038.Torus.Iterated.Fitted.Outside

