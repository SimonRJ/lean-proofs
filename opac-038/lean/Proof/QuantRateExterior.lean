import QuantRateExteriorParts

/-! The exterior estimate reduced to the changed factors. This step is
division-free at every collision. The only positive quantity cancelled
in the inequality is the product of the retained scalar derivatives. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

open ExteriorProduct
namespace PreparedColumn
variable (p : PreparedColumn a f R) (s : Solution a f R) (x : Circles a)

def changedFactors :=
  exp (p.heightCost s.U x + (p.residualCost s.U x - p.gain s.U x)/2) *
    p.actualJac s.U x * p.lateEdges s.U x *
      ∏ e ∈ p.selected s.U x, p.radialFactor s.U x e

def commonFactors :=
  p.firstEdges s.U x * p.firstHeight s.U x *
    (∏ e ∈ p.selected s.U x, p.crossFactor s.U x e) *
    ‖heightTerm s p.safe.widths x‖ * ‖wallJac s p.safe.widths x‖ * p.commonCross s.U x

def changedBound : Prop :=
  let g := s.geometry p.safe.widths
  p.changedFactors s x ≤ exp ((10^9-8)*Iterated.price (a:=a) (g.deleted x)) *
    (p.keptJac s.U x * p.savedCross s.U x)

theorem commonFactors_nonneg : 0 ≤ p.commonFactors s x :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (p.firstEdges_nn s.U x) (Real.exp_pos _).le)
    (prod_nonneg fun _ _ => norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _))
    (p.commonCross_nn s.U x)

theorem paid_modified :
    p.paid s.U x * p.modifiedFactors s x = p.commonFactors s x * p.savedCross s.U x := by
  have e : ‖crossTerm s p.safe.widths x‖ = p.commonCross s.U x * p.savedCross s.U x :=
    p.replaced_across s.U x
  change (p.firstEdges s.U x * p.firstHeight s.U x *
      (∏ e ∈ p.selected s.U x, p.crossFactor s.U x e)) *
    (‖heightTerm s p.safe.widths x‖ * ‖crossTerm s p.safe.widths x‖ * ‖wallJac s p.safe.widths x‖) = _
  rw [e,commonFactors]
  ring

theorem adjusted_kept :
    p.adjustedFactors s x * p.keptJac s.U x = p.commonFactors s x * p.changedFactors s x := by
  have h : ‖Formula.monomial f (p.originalList s.U x)‖ * p.savedHeight s.U x =
      p.firstHeight s.U x * exp (p.heightCost s.U x) * ‖heightTerm s p.safe.widths x‖ :=
    p.height_payment s.U x
  have e : p.savedFactors s x =
      p.savedHeight s.U x * ∏ e ∈ p.selected s.U x, p.radialFactor s.U x e := rfl
  rw [adjustedFactors,p.outside_split,p.original_across,e]
  let X := (∏ e ∈ p.selected s.U x, p.crossFactor s.U x e) *
    p.actualJac s.U x * exp ((p.residualCost s.U x - p.gain s.U x)/2) *
    (∏ e ∈ p.selected s.U x, p.radialFactor s.U x e) * p.commonCross s.U x
  calc
    _ = (‖Formula.monomial f (p.originalList s.U x)‖ * p.savedHeight s.U x) *
          (‖Formula.inner (p.originalList s.U x)‖ * p.keptJac s.U x) * X := by unfold X;ring
    _ = _ := by
      rw [h,p.wall_payment,commonFactors,changedFactors,Real.exp_add]
      unfold X
      ring

theorem remaining_of_changed (h : p.changedBound s x) : p.Remaining s x := by
  let g := s.geometry p.safe.widths
  let q := exp ((10^9-8)*Iterated.price (a:=a) (g.deleted x))
  change p.adjustedFactors s x ≤ q * (p.paid s.U x * p.modifiedFactors s x)
  apply le_of_mul_le_mul_right _ (p.keptJac_pos s.U x)
  rw [p.adjusted_kept,p.paid_modified]
  refine (mul_le_mul_of_nonneg_left (show p.changedFactors s x ≤ q *
    (p.keptJac s.U x * p.savedCross s.U x) from h) (p.commonFactors_nonneg s x)).trans_eq ?_
  unfold q g
  ring

#print axioms paid_modified
#print axioms adjusted_kept
#print axioms remaining_of_changed
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
