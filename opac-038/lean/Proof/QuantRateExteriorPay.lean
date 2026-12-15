import QuantRateExteriorTangent

/-! The signed radial first variation, the angular reserve and the
Jacobian are in a single inequality on the changed coordinates. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (s : Solution a f R) (x : Circles a)

def signedCost :=
  p.heightCost s.U x + p.tangentCost s.U x + (p.residualCost s.U x - p.gain s.U x)/2

def signedBound : Prop :=
  let g := s.geometry p.safe.widths
  exp (p.signedCost s x) * p.lateEdges s.U x * p.actualJac s.U x ≤
    exp ((10^9-8)*Iterated.price (a:=a) (g.deleted x)) * p.keptJac s.U x

theorem changed_of_signed (reg : Sweep.Regular (index a.u) a.M f)
    (h : p.signedBound s x) : p.changedBound s x := by
  let g := s.geometry p.safe.widths
  let q := exp ((10^9-8)*Iterated.price (a:=a) (g.deleted x))
  have pos : 0 ≤ p.savedCross s.U x := prod_nonneg fun _ _ => norm_nonneg _
  change p.changedFactors s x ≤ q * (p.keptJac s.U x * p.savedCross s.U x)
  rw [changedFactors,← mul_assoc q]
  refine (mul_le_mul_of_nonneg_left (p.tangent_product s.U x reg)
    (mul_nonneg (mul_nonneg (exp_pos _).le (norm_nonneg _)) (p.lateEdges_nn s.U x))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (show exp (p.signedCost s x) * p.lateEdges s.U x * p.actualJac s.U x ≤ q * p.keptJac s.U x from h) pos)
  simp only [signedCost,Real.exp_add,actualJac]
  ring

theorem remaining_of_signed (reg : Sweep.Regular (index a.u) a.M f)
    (h : p.signedBound s x) : p.Remaining s x :=
  p.remaining_of_changed s x (p.changed_of_signed s x reg h)

theorem remaining_of_costs (reg : Sweep.Regular (index a.u) a.M f)
    {J E : ℝ} (jac : p.actualJac s.U x ≤ exp J * p.keptJac s.U x)
    (edges : p.lateEdges s.U x ≤ exp E)
    (h : p.signedCost s x + E + J ≤
      (10^9-8)*Iterated.price (a:=a) ((s.geometry p.safe.widths).deleted x)) : p.Remaining s x := by
  apply p.remaining_of_signed s x reg
  refine (mul_le_mul (mul_le_mul_of_nonneg_left edges (exp_pos _).le) jac
    (norm_nonneg _) (mul_pos (exp_pos _) (exp_pos _)).le).trans ?_
  rw [← mul_assoc,← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (p.keptJac_pos s.U x).le

#print axioms changed_of_signed
#print axioms remaining_of_signed
#print axioms remaining_of_costs
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
