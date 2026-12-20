import FittedAngles
import WeightedChords

/-! Deleted cross pairs in the global order of the physical fitted row. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def physicalLabel (a : Sample) (k : Fin (WindowLaw.rank a.row)) : NameAt a :=
  if h : k.val < topDim a + 1 then topKey a ⟨k.val,h⟩
  else lateKey a ⟨k.val - (topDim a + 1),by have := rank_eq a; omega⟩

theorem physicalLabel_left (a : Sample) (k : Fin (topDim a+1)) :
    physicalLabel a (Spin.left (rank_eq a) k) = topKey a k := by
  simp [physicalLabel,Spin.left,k.isLt]

theorem physicalLabel_right (a : Sample) (k : Fin (tail a)) :
    physicalLabel a (Spin.right (rank_eq a) k) = lateKey a k := by
  simp [physicalLabel,Spin.right]

def physicalDeleted (a : Sample) (J : Deleted a) :=
  univ.filter fun k => physicalLabel a k ∈ J

def crossPairs (a : Sample) (J : Deleted a) :=
  univ.filter fun e : Pairs.Edge (WindowLaw.rank a.row) =>
    (physicalLabel a e.2).1 < (physicalLabel a e.1).1 ∧
      (physicalLabel a e.1 ∈ J ∨ physicalLabel a e.2 ∈ J)

theorem crossPairs_oriented (a : Sample) (J : Deleted a) :
    Disjoint (crossPairs a J) ((crossPairs a J).image Prod.swap) := by
  rw [Finset.disjoint_left]
  intro e he h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  exact lt_asymm (mem_filter.mp he).2.1 (mem_filter.mp hu).2.1

def earlierCount (a : Sample) : Index a → ℝ :=
  Fin.cons (α:=fun _ : Fin (a.tail.length+1) => ℝ) 0 (fun i => (laterBefore a i:ℝ))

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def physicalRadius := ((p.safe.widths.geom U).D.contour (rank_eq a)).radius (pack a x)
def physicalAngle := ((p.safe.widths.geom U).D.contour (rank_eq a)).angle (pack a x)
def physicalNode (k : Fin (WindowLaw.rank a.row)) :=
  Damping.node (p.physicalRadius U x) (p.physicalAngle U x) k
def labelExponent (q : NameAt a) :=
  p.exponentAt U x q.1 (Fin.cast (width_eq a q.1).symm q.2)

theorem shifted_norm (d : ℝ) (w : ℂ) (t : UnitAddCircle) :
    ‖Complex.exp (-(d:ℂ)) * Complex.exp (Deformation.turn * w) * fourier 1 t‖ =
      exp (-(d + 2*π*w.im)) := by
  rw [norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp,← Real.exp_add]
  simp only [fourier_apply,Circle.norm_coe,mul_one]
  congr 1
  simp [Deformation.turn,Complex.mul_re,Complex.mul_im]
  <;> ring

theorem physicalNode_norm_left (k : Fin (topDim a+1)) :
    ‖p.physicalNode U x (Spin.left (rank_eq a) k)‖ =
      exp (-(p.labelExponent U x (topKey a k))) := by
  rw [physicalNode,physicalRadius,physicalAngle,Damping.node,pack_apply,Spin.left_wave]
  exact shifted_norm 0 ((p.safe.widths.geom U).D.top k (x (first a))) (x (first a) k)

theorem physicalNode_norm_right (k : Fin (tail a)) :
    ‖p.physicalNode U x (Spin.right (rank_eq a) k)‖ =
      exp (-(p.labelExponent U x (lateKey a k))) := by
  rw [physicalNode,physicalRadius,physicalAngle,Damping.node,pack_apply,Spin.right_wave]
  let D := (p.safe.widths.geom U).D
  let i := (byBlock a k).1
  let v := (byBlock a k).2
  change ‖((p.safe.widths.contour U).laterBase k.val:ℂ) *
    Complex.exp (Deformation.turn * D.laterFn k (x i.succ v)) *
      fourier 1 (x i.succ v + D.centre (x (first a)))‖ =
      exp (-(p.exponentAt U x i.succ v))
  rw [BlockContour.laterBase_at,exponentAt,depth_later,shiftAt,Fin.cons_succ]
  have ek : (byBlock a).symm ⟨i,v⟩ = k := (byBlock a).symm_apply_apply k
  rw [ek]
  exact shifted_norm (laterDepth a i) (D.laterFn k (x i.succ v)) _

theorem physicalNode_norm (k : Fin (WindowLaw.rank a.row)) :
    ‖p.physicalNode U x k‖ = exp (-(p.labelExponent U x (physicalLabel a k))) := by
  by_cases h : k.val < topDim a + 1
  · let l : Fin (topDim a+1) := ⟨k.val,h⟩
    have hk : k = Spin.left (rank_eq a) l := rfl
    rw [hk,physicalLabel_left]
    exact p.physicalNode_norm_left U x l
  · let l : Fin (tail a) := ⟨k.val - (topDim a+1),by have := rank_eq a; omega⟩
    have hk : k = Spin.right (rank_eq a) l := Fin.ext (Nat.add_sub_of_le (le_of_not_gt h)).symm
    rw [hk,physicalLabel_right]
    exact p.physicalNode_norm_right U x l

#print axioms physicalNode_norm
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
