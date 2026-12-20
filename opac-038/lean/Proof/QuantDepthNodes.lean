import QuantFrameNodes
import QuantAngular

/-! The actual fitted nodes split into a single unit phase and the
two lists of the frame. Every retained suffix entry agrees exactly
with its modified reference, including its radial displacement. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Clipped
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}
namespace PreparedColumn

theorem node_turn (d : ℝ) (w : ℂ) (c : UnitAddCircle) (v : ℝ) :
    Complex.exp (-(d:ℂ)) * Complex.exp (Deformation.turn * w) *
      fourier 1 (c + (v:UnitAddCircle)) =
      fourier 1 c * Complex.exp (-(d:ℂ) + ((2*π:ℝ):ℂ) * Complex.I * ((v:ℂ)+w)) := by
  have e : fourier 1 (c + (v:UnitAddCircle)) =
      fourier 1 c * Complex.exp (Deformation.turn * (v:ℂ)) := by
    rw [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul,fourier_coe_apply']
    simp only [Deformation.turn,Complex.ofReal_one,Int.cast_one,div_one,mul_one,fourier_apply]
  rw [e,Complex.exp_add,mul_add,Complex.exp_add]
  simp only [Deformation.turn,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem physicalNode_left (k : Fin (topDim a+1)) :
    p.physicalNode U x (Spin.left (rank_eq a) k) =
      fourier 1 ((p.safe.widths.geom U).D.centre (x (first a))) *
        p.physicalTop U x (Fin.cast (dim_top a) k) := by
  let g := p.safe.widths.geom U
  let t := x (first a) k
  let c := g.D.centre (x (first a))
  let w := g.D.top k (x (first a))
  let v := rel (t-c)
  have h := node_turn 0 w c v
  have add : c + (v:UnitAddCircle) = t := by
    rw [show (v : UnitAddCircle) = t-c from cast_rel _]; abel
  rw [add,show -(↑(0:ℝ):ℂ) + ((2*π:ℝ):ℂ)*Complex.I*((v:ℂ)+w) = ((2*π:ℝ):ℂ)*Complex.I*((v:ℂ)+w) by simp] at h
  rw [physicalNode,physicalRadius,physicalAngle,Damping.node,pack_apply,Spin.left_wave]
  exact h

theorem physicalNode_right (k : Fin (tail a)) :
    p.physicalNode U x (Spin.right (rank_eq a) k) =
      fourier 1 ((p.safe.widths.geom U).D.centre (x (first a))) * p.laterA U x k := by
  rw [physicalNode,physicalRadius,physicalAngle,Damping.node,pack_apply,Spin.right_wave]
  let D := (p.safe.widths.geom U).D
  let i := (byBlock a k).1
  let v := (byBlock a k).2
  change ((p.safe.widths.contour U).laterBase k.val:ℂ) *
    Complex.exp (Deformation.turn * D.laterFn k (x i.succ v)) *
      fourier 1 (x i.succ v + D.centre (x (first a))) =
    fourier 1 (D.centre (x (first a))) * p.physicalLater U x i v
  rw [BlockContour.laterBase_at,physicalLater,depth_later,shiftAt,Fin.cons_succ]
  have ek : (byBlock a).symm ⟨i,v⟩ = k := (byBlock a).symm_apply_apply k
  rw [ek]
  have h := node_turn (laterDepth a i) (D.laterFn k (x i.succ v))
    (D.centre (x (first a))) (rel (x i.succ v))
  rw [cast_rel,add_comm (D.centre (x (first a)))] at h
  exact h

theorem later_retained (k : Fin (tail a)) (hk : lateKey a k ∉ (p.safe.widths.geom U).deleted x) :
    p.laterA U x k = p.laterB U x k := by
  let g := p.safe.widths.geom U
  let i := (byBlock a k).1
  let v := (byBlock a k).2
  let y := rel (x i.succ v) / laterTurns a widthJ i
  let j := Fin.cast (suffix_size a i) v
  have h : j ∉ deletedIn a (g.deleted x) i.succ := fun h => hk (mem_filter.mp h).2
  have ey : g.scaledEntry x i.succ j = y := by
    rw [Geometry.scaledEntry,Fin.cons_succ]
    rfl
  have hy : |y| ≤ R := by
    have z := (g.kept_bound x i.succ j h).le
    rw [ey] at z
    exact z
  have e : laterTurns a widthJ i * y = rel (x i.succ v) :=
    mul_div_cancel₀ _ (p.safe.widths.later i).2.1.ne'
  have sh : p.shiftAt U x i.succ v =
      (laterTurns a widthJ i:ℂ) * Coupled.ext (U.u i.succ) y := by
    rw [shiftAt,Fin.cons_succ]
    have ek : (byBlock a).symm ⟨i,v⟩ = k := (byBlock a).symm_apply_apply k
    rw [ek]
    have eq := p.safe.widths.later_inner U k hy
    change g.D.laterFn k ((laterTurns a widthJ i*y:ℝ):UnitAddCircle) = _ at eq
    rw [e,cast_rel] at eq
    exact eq
  have se : g.savedEntry x i.succ j = (y:ℂ) := by rw [Geometry.savedEntry,if_neg h,ey]
  have w : (fittedSource a f).width i.succ = 2*π * laterTurns a widthJ i := by
    change 2*π*turnsAt a f i.succ = _
    rw [turnsAt_later]
  change p.physicalLater U x i v = fittedNode f U i.succ (g.savedEntry x i.succ j)
  rw [physicalLater,sh,se,← e,fittedNode,w]
  push_cast
  congr 1
  ring

#print axioms physicalNode_left
#print axioms physicalNode_right
#print axioms later_retained
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside

