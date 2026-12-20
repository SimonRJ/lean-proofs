import QuantRateRestoreBase

/-! Keep the exact saved angular Weyl factor on quiet pairs. Its
subtraction from the radial tangent restores the signed difference with
the actual angular factor. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}
namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem saved_ratio (e : Formula.Edge a) :
    Pairs.ratio (p.savedRadius U x) (0:T (rank a.row)) e = exp (-p.savedGap U x e) := by
  have h (k : Fin (rank a.row)) : ‖Damping.node (p.savedRadius U x) 0 k‖ =
      exp (-p.savedExponent U x (physicalLabel a k)) := by
    rw [p.saved_node,savedPhysicalNode,norm_mul,p.phase_unit,one_mul]
    exact p.replaced_norm U x (physicalLabel a k)
  rw [Pairs.ratio,h,h,← exp_sub,savedGap]
  congr 1
  ring

theorem saved_ratio_lt (e : Formula.Edge a) (he : e ∈ p.selected U x) :
    Pairs.ratio (p.savedRadius U x) (0:T (rank a.row)) e < 1 := by
  rw [p.saved_ratio,Real.exp_lt_one_iff,neg_lt_zero]
  exact p.saved_separation U x _ _ (mem_filter.mp he).2.1

theorem saved_factor_eq (e : Formula.Edge a) (he : e ∈ p.selected U x) :
    Formula.ratioAt (p.replacedList U x) e =
      exp (p.savedWeyl U x e) * (1-exp (-p.savedGap U x e)) := by
  have h := Pairs.factor_eq _ _ e (p.saved_ratio_lt U x e he)
  unfold Pairs.factor at h
  have h' := (div_eq_iff (sub_pos.mpr (p.saved_ratio_lt U x e he)).ne').mp h
  rw [p.saved_ratio,p.saved_node,p.saved_node] at h'
  simp only [savedPhysicalNode,mul_div_mul_left _ _ (p.phase_ne U x)] at h'
  rw [savedWeyl,p.saved_ratio]
  exact h'

theorem tangent_saved (e : Formula.Edge a) (he : e ∈ p.selected U x) :
    p.radialFactor U x e ≤ exp (p.tangentAt U x e - p.savedWeyl U x e) *
      Formula.ratioAt (p.replacedList U x) e := by
  let l := physicalLabel a e.1
  let k := physicalLabel a e.2
  let r := p.labelExponent U x l - p.labelExponent U x k
  have h : 0 < p.savedGap U x e := p.saved_separation U x l k (mem_filter.mp he).2.1
  have q : p.radialFactor U x e = 1-exp (-r) := by
    change 1 - ‖p.physicalNode U x e.1‖ / ‖p.physicalNode U x e.2‖ = _
    rw [p.physicalNode_norm,p.physicalNode_norm,← Real.exp_sub]
    unfold r l k
    ring_nf
  have d : p.tangentAt U x e = (r-p.savedGap U x e)/(exp (p.savedGap U x e)-1) := by
    unfold tangentAt radialShift r l k savedGap
    ring
  rw [p.saved_factor_eq U x e he,← mul_assoc,← Real.exp_add,sub_add_cancel,q,d]
  exact radial_tangent h r

def savedCredit := ∑ e ∈ p.quietPairs U x, p.savedWeyl U x e

theorem tangent_restored (reg : Sweep.Regular (index a.u) a.M f) :
    (∏ e ∈ p.selected U x, p.radialFactor U x e) ≤
      exp (p.tangentCost U x - p.savedCredit U x) * p.savedCross U x := by
  have splitSum : p.tangentCost U x - p.savedCredit U x =
      ∑ e ∈ p.selected U x, if e ∈ p.livePairs U x then p.tangentAt U x e
        else p.tangentAt U x e - p.savedWeyl U x e := by
    rw [tangentCost,savedCredit,quietPairs,sdiff_eq_filter,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl (fun e _ => ?_)
    by_cases h : e ∈ p.livePairs U x <;> simp [h]
  rw [splitSum,savedCross,Real.exp_sum,← prod_mul_distrib]
  refine prod_le_prod (fun e he => (p.radialFactor_pos U x reg e he).le) ?_
  intro e he
  split
  · exact p.tangent_edge U x e he
  · exact p.tangent_saved U x e he

#print axioms saved_factor_eq
#print axioms tangent_restored
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
