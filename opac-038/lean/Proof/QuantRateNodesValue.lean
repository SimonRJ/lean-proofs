import QuantRateNodesBase

/-! Exact physical values before reindexing to the compact grid. The
centre is zero and no common phase has been discarded. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Clipped
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem node_exp_of_turn (U : Fields a R) (i : Index a) (v : ℝ) :
    let t := turnsAt a f i
    Complex.exp (-((fittedSource a f).depth i:ℂ)) *
      Complex.exp (Deformation.turn * ((t:ℂ) * Coupled.ext (U.u i) v)) *
      fourier 1 ((t*v:ℝ):UnitAddCircle) = fittedNode f U i v := by
  intro t
  have h := PreparedColumn.node_turn ((fittedSource a f).depth i)
    ((t:ℂ) * Coupled.ext (U.u i) v) 0 (t*v)
  simp only [zero_add] at h
  have ht : (fittedSource a f).width i = 2*π*t := rfl
  rw [h, fittedNode,ht]
  simp only [fourier_apply,smul_zero,AddCircle.toCircle_zero,Circle.coe_one,one_mul]
  congr 1
  push_cast
  ring

namespace Widths
variable (w : Widths a f R) (U : Fields a R) (z : Product a)
    (hz : active (w.geom U).D R (topTurns a f) z)
include hz

theorem central_value_first (k : Fin (topDim a+1)) :
    let C := (w.geom U).D.contour (rank_eq a)
    let A := w.centralArg U z
    Damping.node (C.radius A) (C.angle A) (Spin.left (rank_eq a) k) =
      fittedNode f U (first a) (restorePair (0,z (first a)) k) := by
  intro C A
  have h := Spin.left_wave (w.geom U).D (rank_eq a) A.1 A.2 k
  dsimp only [Prod.mk.eta] at h
  rw [Damping.node,h,w.central_top U z hz]
  have e : A.1 k = ((topTurns a f * restorePair (0,z (first a)) k:ℝ):UnitAddCircle) := by
    simp only [A,centralArg_eq,Input.embed,AddCircle.coe_zero,add_zero,turns,centralX,restore_stretch]
  rw [e]
  exact node_exp_of_turn U (first a) _

theorem central_value_later (k : Fin (tail a)) :
    let C := (w.geom U).D.contour (rank_eq a)
    let A := w.centralArg U z
    Damping.node (C.radius A) (C.angle A) (Spin.right (rank_eq a) k) =
      fittedNode f U (byBlock a k).1.succ ((coords a (byBlock a) z).2 k) := by
  intro C A
  let i := (byBlock a k).1
  let y := (coords a (byBlock a) z).2 k
  have h := Spin.right_wave (w.geom U).D (rank_eq a) A.1 A.2 k
  dsimp only [Prod.mk.eta] at h
  rw [Damping.node,h,w.central_centre U z hz,add_zero,Input.later]
  have e : A.2 k = ((laterTurns a widthJ i * y:ℝ):UnitAddCircle) := rfl
  have l := w.later_inner U k (hx:=(hz.1 k).le)
  dsimp only at l
  rw [e,l]
  change ((w.contour U).laterBase k.val:ℂ) * _ * _ = _
  rw [BlockContour.laterBase_at]
  have q := node_exp_of_turn (f:=f) U i.succ y
  dsimp only at q
  rw [depth_later,turnsAt_later] at q
  exact q

#print axioms central_value_first
#print axioms central_value_later
end Widths
end OPAC038.Torus.Iterated.Fitted.Outside
