import QuantRateFormulaWeight
import QuantFrameWall
import QuantRaw
import QuantAngularSparse

/-! Reindex the physical list by block and position and remove only
the common rotation. Exactly the retained entries agree with the
saved list by construction. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def originalList : NodeList a := fun i u =>
  p.physicalNode U x ((physicalEquiv a).symm ⟨i,u⟩) / p.commonPhase U x

def replacedList : NodeList a := fun i u =>
  fittedNode f U i ((p.safe.widths.geom U).savedEntry x i u)

theorem phase_unit : ‖p.commonPhase U x‖ = 1 := Shift.rotation_unit _

theorem phase_ne : p.commonPhase U x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [phase_unit];exact one_ne_zero)

theorem unrotate (k : Fin (WindowLaw.rank a.row)) :
    p.physicalNode U x k =
      p.commonPhase U x * p.originalList U x (physicalLabel a k).1 (physicalLabel a k).2 := by
  have e : (physicalEquiv a).symm (physicalLabel a k) = k :=
    (physicalEquiv a).symm_apply_apply _
  rw [originalList,Sigma.eta,e,mul_div_cancel₀ _ (p.phase_ne U x)]

theorem original_top : p.originalList U x (first a) = p.physicalTop U x := by
  funext i
  let k := Fin.cast (dim_top a).symm i
  have e := p.unrotate U x (Spin.left (rank_eq a) k)
  rw [p.physicalNode_left,physicalLabel_left] at e
  exact mul_left_cancel₀ (p.phase_ne U x) e.symm

theorem same_label (q : NameAt a) (hk : q ∉ (p.safe.widths.geom U).deleted x) :
    p.originalList U x q.1 q.2 = p.replacedList U x q.1 q.2 := by
  obtain ⟨k,rfl⟩ := (physicalEquiv a).surjective q
  have h : k ∉ p.deletedPositions U x := fun hm => hk (mem_filter.mp hm).2
  have t := p.physical_kept U x k h
  rw [p.saved_node,savedPhysicalNode] at t
  exact mul_left_cancel₀ (p.phase_ne U x) ((p.unrotate U x k).symm.trans t)

theorem same_position (i : Index a) (u : Fin (a.fittedPlan.ks.get i))
    (hk : u ∉ deletedIn a ((p.safe.widths.geom U).deleted x) i) :
    p.originalList U x i u = p.replacedList U x i u :=
  p.same_label U x ⟨i,u⟩ (fun h => hk (mem_filter.mpr ⟨mem_univ _,h⟩))

def rotatedList : NodeList a := fun i u => p.commonPhase U x * p.originalList U x i u

theorem actual_match :
    Formula.Matches (p.physicalRadius U x) (p.physicalAngle U x) (p.rotatedList U x) :=
  p.unrotate U x

theorem rotated_inner :
    Formula.inner (p.rotatedList U x) = Formula.inner (p.originalList U x) := by
  simp only [Formula.inner,rotatedList,mul_div_mul_left _ _ (p.phase_ne U x)]

theorem rotated_across :
    Formula.across (p.rotatedList U x) = Formula.across (p.originalList U x) := by
  simp only [Formula.across,rotatedList,mul_div_mul_left _ _ (p.phase_ne U x)]

theorem rotated_height :
    ‖Formula.monomial f (p.rotatedList U x)‖ = ‖Formula.monomial f (p.originalList U x)‖ := by
  simp only [Formula.monomial,rotatedList,norm_prod,norm_inv,norm_pow,norm_mul,p.phase_unit,one_mul]

def actualJac := ‖(chart a (p.safe.widths.geom U).D (rank_eq a)).jac (pack a x)‖

theorem outside_split :
    p.outside U x = ‖Formula.monomial f (p.originalList U x)‖ *
      (‖Formula.across (p.originalList U x)‖ * ‖Formula.inner (p.originalList U x)‖) *
        p.actualJac U x := by
  rw [outside,Bands.outsidePart,mul_assoc (‖mon _ _ _‖),← norm_mul,
    Formula.mon_eq _ _ _ f (p.actual_match U x),Formula.factors _ _ _ (p.actual_match U x),
    p.rotated_across,p.rotated_inner,norm_mul]
  exact congrArg (fun y => y *
    (‖Formula.across (p.originalList U x)‖ * ‖Formula.inner (p.originalList U x)‖) *
    p.actualJac U x) (p.rotated_height U x)

#print axioms original_top
#print axioms same_position
#print axioms outside_split
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
