import QuantDepthNodes
import ShiftTrace

/-! Recover the exact split of the physical contour from the common phase. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Clipped

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}
namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem physical_split :
    Shift.Split (p.physicalRadius U x) (p.physicalAngle U x)
      ((p.safe.widths.geom U).frameX x) (p.frameRad U x) (p.frameArg U x)
      (p.laterA U x) := by
  let e : Fin (N a) ⊕ Fin (tail a) ≃ Fin (WindowLaw.rank a.row) :=
    (Equiv.sumCongr (finCongr (dim_top a).symm) (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr (rank_eq a).symm))
  refine ⟨e,Shift.rotation ((p.safe.widths.geom U).D.centre (x (first a))),
    Shift.rotation_unit _,?_,?_⟩
  · intro i
    rw [p.frame_node]
    have k : e (.inl i) = Spin.left (rank_eq a) (Fin.cast (dim_top a).symm i) := Fin.ext rfl
    rw [k]
    exact p.physicalNode_left U x (Fin.cast (dim_top a).symm i)
  · intro j
    have k : e (.inr j) = Spin.right (rank_eq a) j := Fin.ext rfl
    rw [k]
    exact p.physicalNode_right U x j

#print axioms physical_split
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside

