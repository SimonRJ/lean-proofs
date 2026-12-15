import QuantRateExteriorJacFactor

/-! Jacobian comparison for every point of the physical torus.
No differentiability at a deleted scalar coordinate is required.
On the complement of the core the price absorbs the single mean
correction as well. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Clipped Mollify Deformation
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

namespace PreparedColumn
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem jac_top_deriv (h : removed (a:=a) ((p.safe.widths.geom U).deleted x) (first a) = 0)
    (k : Fin (topDim a+1)) :
    let d := (p.safe.widths.geom U).D
    HasDerivAt (fun t : ℝ => d.topFn k (t:UnitAddCircle)) (p.savedSlope U x (topKey a k))
      (d.relative (x (first a)) k) := by
  intro d
  let w := p.safe.widths
  let g := w.geom U
  let q := topKey a k
  have hk := ExteriorProduct.del_none g x (first a) h q.2
  let r := g.scaledEntry x (first a) q.2
  have eq : d.relative (x (first a)) k = topTurns a f * r := by
    change _ = topTurns a f * (d.relative (x (first a)) k / topTurns a f)
    rw [mul_div_cancel₀ _ w.ht.ne']
  have e : p.savedSlope U x (topKey a k) =
      deriv (Coupled.ext (U.u (first a))) (r:ℂ) := by
    unfold savedSlope
    change deriv _ (g.savedEntry x (first a) q.2) = _
    rw [Geometry.savedEntry,if_neg hk]
    rfl
  rw [eq,e]
  exact Cutoff.inner_derivative w.one w.ht w.small _ (U.holo _) (g.kept_bound x _ _ hk)

theorem jac_late_deriv (k : Fin (tail a))
    (h : removed (a:=a) ((p.safe.widths.geom U).deleted x) (lateKey a k).1 = 0) :
    let d := (p.safe.widths.geom U).D
    HasDerivAt (fun t : ℝ => d.laterFn k (t:UnitAddCircle)) (p.savedSlope U x (lateKey a k))
      (rel ((pack a x).2 k)) := by
  intro d
  let w := p.safe.widths
  let g := w.geom U
  let i := (byBlock a k).1
  let q := lateKey a k
  have hk := ExteriorProduct.del_none g x q.1 h q.2
  let r := g.scaledEntry x q.1 q.2
  have eq : rel ((pack a x).2 k) = laterTurns a widthJ i * r := by
    rw [pack_apply]
    unfold r q
    rw [lateKey,Geometry.scaledEntry]
    dsimp only
    rw [Fin.cons_succ]
    change _ = laterTurns a widthJ i * (_ / laterTurns a widthJ i)
    rw [mul_div_cancel₀ _ (w.later i).2.1.ne']
    rfl
  have e : p.savedSlope U x (lateKey a k) =
      deriv (Coupled.ext (U.u q.1)) (r:ℂ) := by
    unfold savedSlope
    change deriv _ (g.savedEntry x q.1 q.2) = _
    rw [Geometry.savedEntry,if_neg hk]
  rw [eq,e]
  exact Cutoff.inner_derivative w.one (w.later i).2.1 (w.later i).2.2 _ (U.holo q.1)
    (g.kept_bound x _ _ hk)

theorem jac_top_bound :
    ‖derivDet (p.safe.widths.geom U).D.top (x (first a))‖ ≤
      exp 1 * ∏ k, p.jacFactor U x (topKey a k) := by
  let g := p.safe.widths.geom U
  by_cases h : removed (a:=a) (g.deleted x) (first a) = 0
  · have ht := g.top_present x h
    simp_rw [fun k => p.jacFactor_exact U x (topKey a k) h]
    exact JacEstimate.top_inner g.D _ ht.1 ht.2 _ (fun k => p.savedSlope_bound U x _)
      (p.jac_top_deriv U x h)
  have small := det_size (p.cut_top_lip U) (x (first a))
  rw [NNReal.coe_one,show (1:ℝ)+2*1 = 3 by norm_num] at small
  have b : (3:ℝ)^(topDim a+1) ≤ ∏ k, p.jacFactor U x (topKey a k) := by
    rw [show (3:ℝ)^(topDim a+1) = ∏ _ : Fin (topDim a+1), (3:ℝ) by simp]
    exact prod_le_prod (fun _ _ => by norm_num) (fun k _ => p.jacFactor_large U x (topKey a k) h)
  exact small.trans (b.trans (le_mul_of_one_le_left (le_trans (by positivity) b)
    (Real.one_le_exp (by norm_num))))

theorem jac_late_bound :
    ‖derivDet (p.safe.widths.geom U).D.later (pack a x).2‖ ≤
      ∏ k, p.jacFactor U x (lateKey a k) := by
  let g := p.safe.widths.geom U
  refine (det_bound _).trans (prod_le_prod (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) ?_)
  intro k _
  change JacEstimate.row g.D (pack a x).2 k ≤ _
  by_cases h : removed (a:=a) (g.deleted x) (lateKey a k).1 = 0
  · rw [JacEstimate.row_inner g.D _ k (p.jac_late_deriv U x k h),p.jacFactor_exact U x _ h]
  exact (JacEstimate.row_small g.D _ k (p.cut_later_lip U k)).trans (p.jacFactor_large U x _ h)

theorem actualJac_bound :
    let g := p.safe.widths.geom U
    p.actualJac U x ≤ exp (1+5*Iterated.price (a:=a) (g.deleted x)) * p.keptJac U x := by
  intro g
  have ht : (pack a x).1 = x (first a) := by rw [pack_apply]
  have eq : p.actualJac U x =
      ‖derivDet g.D.top (x (first a))‖ * ‖derivDet g.D.later (pack a x).2‖ := by
    change ‖(g.D.contour (rank_eq a)).jac ((pack a x).1,(pack a x).2)‖ = _
    rw [g.D.jac_eq,norm_mul,ht]
  rw [eq,Real.exp_add,mul_assoc,←p.jacFactor_split U x,←mul_assoc]
  exact mul_le_mul (p.jac_top_bound U x) (p.jac_late_bound U x)
    (norm_nonneg _) ((norm_nonneg _).trans (p.jac_top_bound U x))

theorem exteriorJac_bound (he : pack a x ∈ (p.safe.widths.geom U).coreᶜ) :
    let g := p.safe.widths.geom U
    p.actualJac U x ≤ exp (6*Iterated.price (a:=a) (g.deleted x)) * p.keptJac U x := by
  intro g
  exact (p.actualJac_bound U x).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [g.exterior_price x he])) (p.keptJac_pos U x).le)

#print axioms jac_top_bound
#print axioms jac_late_bound
#print axioms actualJac_bound
#print axioms exteriorJac_bound
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
