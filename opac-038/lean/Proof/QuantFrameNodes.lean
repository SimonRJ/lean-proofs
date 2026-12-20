import QuantFrameMake
import QuantDepth

/-! Actual top nodes and the modified top nodes in the same relative
coordinates. On the deleted labels the modified top node is exactly one.
No motion of the wide pivot is differentiated. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Clipped Outlier Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def physicalTop (i : Fin (N a)) : ℂ :=
  let g := p.safe.widths.geom U
  Complex.exp (((2*π:ℝ):ℂ) * Complex.I *
    (((g.frameX x i):ℂ) + p.topShift U x i))

def referenceTop (i : Fin (N a)) : ℂ :=
  fittedNode f U (first a) ((p.safe.widths.geom U).savedEntry x (first a) i)

theorem frame_node (i : Fin (N a)) :
    Shift.node ((p.safe.widths.geom U).frameX x) (p.frameRad U x) (p.frameArg U x) i =
      p.physicalTop U x i := by
  rw [physicalTop,Shift.node,frameRad,frameArg]
  congr 1
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring

theorem frame_retained (i : Fin (N a)) (hi : i ∈ (p.safe.widths.geom U).frameI x) :
    p.physicalTop U x i = p.referenceTop U x i := by
  let g := p.safe.widths.geom U
  let k := Fin.cast (dim_top a).symm i
  let y := g.frameX x i / g.t
  have hk : i ∉ deletedIn a (g.deleted x) (first a) := mem_compl.mp hi
  have hy : |y| ≤ R := (g.kept_bound x (first a) i hk).le
  have hn := ((g.frame_mem x i).mp hi).1
  have e : (topTurns a f * y:ℝ) = g.frameX x i :=
    mul_div_cancel₀ _ p.safe.widths.ht.ne'
  have eq : ((topTurns a f * y:ℝ):UnitAddCircle) =
      x (first a) k - g.D.centre (x (first a)) := by
    rw [e]
    exact cast_rel _
  have sh : p.topShift U x i = (topTurns a f:ℂ) * Coupled.ext (U.u (first a)) y := by
    change g.D.top k (x (first a)) = _
    rw [g.D.top_narrow hn,← eq]
    exact p.safe.widths.top_inner U k hy
  have se : g.savedEntry x (first a) i = (y:ℂ) := by
    rw [Geometry.savedEntry,if_neg hk]
    rfl
  have w : (fittedSource a f).width (first a) = 2*π * topTurns a f := rfl
  change Complex.exp (((2*π:ℝ):ℂ) * Complex.I *
    ((g.frameX x i:ℂ) + p.topShift U x i)) =
    fittedNode f U (first a) (g.savedEntry x (first a) i)
  rw [sh,se,← e,fittedNode,show (fittedSource a f).depth (first a) = 0 from rfl,w]
  push_cast
  congr 1
  ring

theorem referenceTop_gone (i : Fin (N a)) (hi : i ∉ (p.safe.widths.geom U).frameI x) :
    p.referenceTop U x i = 1 := by
  have hk : i ∈ deletedIn a ((p.safe.widths.geom U).deleted x) (first a) := by
    simpa only [Geometry.frameI,mem_compl,not_not] using hi
  rw [referenceTop,Geometry.savedEntry,if_pos hk,fittedNode,
      show (fittedSource a f).depth (first a) = 0 from rfl,U.anchor]
  simp

theorem frame_reference (i : Fin (N a)) :
    let g := p.safe.widths.geom U
    Shift.node (Outlier.replace (g.frameX x) (g.frameI x))
      (Outlier.replace (p.frameRad U x) (g.frameI x))
      (Outlier.replace (p.frameArg U x) (g.frameI x)) i = p.referenceTop U x i := by
  intro g
  by_cases hi : i ∈ g.frameI x
  · rw [← p.frame_retained U x i hi,← p.frame_node]
    simp only [Shift.node,Outlier.replace,if_pos hi]
    rfl
  · rw [p.referenceTop_gone U x i hi]
    simp [Shift.node,Outlier.replace,hi]

def actualFrame (hR : 10^15 ≤ R) (hf : Profile a.n f)
    (reg : Sweep.Regular (index a.u) a.M f) (hx : (p.safe.widths.geom U).FrameRegular x) :
    Frame a.M (topFactor a f * R) (tail a) :=
  p.frame U x hR hf reg hx (p.laterA U x) (p.laterB U x) (p.depthA U x) (p.depthB U x)

#print axioms frame_node
#print axioms frame_retained
#print axioms referenceTop_gone
#print axioms frame_reference
#print axioms actualFrame
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside

