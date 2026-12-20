import QuantRateExterior

/-! The saved radial separation supplies a supporting line for the
cross-block Weyl factor. Retaining its sign lets this first variation
combine with the height and low-frequency trace terms. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem radial_tangent {b : ℝ} (hb : 0 < b) (r : ℝ) :
    1 - exp (-r) ≤ exp ((r-b)/(exp b-1)) * (1-exp (-b)) := by
  have pos : 0 < exp b - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hb)
  have hp : 0 < 1 - exp (-b) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-r)) (exp_pos (-b)).le
  rw [← Real.exp_add,show -b+(b-r) = -r by ring] at e
  have id : (r-b)/(exp b-1)*(1-exp (-b)) = (r-b)*exp (-b) := by
    rw [Real.exp_neg]
    field_simp
    <;> ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp ((r-b)/(exp b-1))) hp.le)
  rw [add_mul,id]
  linarith only [e]

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def savedExponent (q : NameAt a) :=
  let s := fittedSource a f
  let g := p.safe.widths.geom U
  s.depth q.1 + s.width q.1 * (Coupled.ext (U.u q.1) (g.savedEntry x q.1 q.2)).im

def radialShift (q : NameAt a) :=
  p.labelExponent U x q - p.savedExponent U x q

def savedGap (e : Formula.Edge a) :=
  p.savedExponent U x (physicalLabel a e.1) - p.savedExponent U x (physicalLabel a e.2)

def tangentAt (e : Formula.Edge a) :=
  (p.radialShift U x (physicalLabel a e.1) - p.radialShift U x (physicalLabel a e.2)) /
    (exp (p.savedGap U x e) - 1)

def tangentCost := ∑ e ∈ p.selected U x, p.tangentAt U x e

theorem replaced_norm (q : NameAt a) :
    ‖p.replacedList U x q.1 q.2‖ = exp (-p.savedExponent U x q) := by
  let g := p.safe.widths.geom U
  have e : (g.savedEntry x q.1 q.2).im = 0 := by
    unfold Geometry.savedEntry
    split <;> simp
  rw [replacedList,fittedNode,Complex.norm_exp]
  congr 1
  simp only [savedExponent,Complex.add_re,Complex.neg_re,Complex.ofReal_re,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.add_im]
  unfold g at e
  rw [e]
  ring

theorem radialShift_kept (q : NameAt a) (h : q ∉ (p.safe.widths.geom U).deleted x) :
    p.radialShift U x q = 0 := by
  have e := p.original_norm U x q
  rw [p.same_label U x q h,p.replaced_norm,Real.exp_eq_exp,neg_inj] at e
  exact sub_eq_zero.mpr e.symm

theorem radialShift_deleted (i : Index a) (u : Fin (a.fittedPlan.ks.get i))
    (h : u ∈ deletedIn a ((p.safe.widths.geom U).deleted x) i) :
    p.radialShift U x ⟨i,u⟩ = p.shiftLoss U x i u := by
  simp only [radialShift,savedExponent,shiftLoss,Geometry.savedEntry,if_pos h]

theorem saved_depth_close (q : NameAt a) :
    |p.savedExponent U x q - (fittedSource a f).depth q.1| ≤ (fittedSource a f).width q.1 / 4 := by
  have hp := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le q.1)
  simp only [savedExponent,add_sub_cancel_left,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
    ((Coupled.ext_norm _ _).trans ((norm_le_pi_norm U.u _).trans U.bound))) hp.le).trans_eq ?_
  ring

theorem radialShift_bound (q : NameAt a) :
    |p.radialShift U x q| ≤ (fittedSource a f).width q.1 / 2 := by
  have b : |p.labelExponent U x q - (fittedSource a f).depth q.1| ≤ (fittedSource a f).width q.1 / 4 :=
    p.exponent_bound U x q.1 _
  unfold radialShift
  exact (abs_sub_le _ _ _).trans (add_le_add b
    ((abs_sub_comm _ _).trans_le (p.saved_depth_close U x q)) |>.trans_eq (by ring))

theorem saved_separation (l k : NameAt a) (h : k.1 < l.1) :
    0 < p.savedExponent U x l - p.savedExponent U x k := by
  rcases l with ⟨i,u⟩
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero => exact False.elim ((not_lt.mpr (first_le a k.1)) h)
  | succ i =>
    have hl := (abs_le.mp ((p.saved_depth_close U x ⟨i.succ,u⟩).trans
      (scale_tiny p i i.succ le_rfl))).1
    have hk := (abs_le.mp ((p.saved_depth_close U x k).trans
      (scale_tiny p i k.1 h.le))).2
    dsimp only at hl
    rw [depth_later] at hl
    linarith only [hl,hk,(separation_all a f i k.1 h).2,later_pos a i]

theorem tangent_edge (e : Formula.Edge a) (he : e ∈ p.selected U x) :
    p.radialFactor U x e ≤ exp (p.tangentAt U x e) * Formula.ratioAt (p.replacedList U x) e := by
  let l := physicalLabel a e.1
  let k := physicalLabel a e.2
  let r := p.labelExponent U x l - p.labelExponent U x k
  have h : 0 < p.savedGap U x e := p.saved_separation U x l k (mem_filter.mp he).2.1
  have b : 1 - exp (-p.savedGap U x e) ≤ Formula.ratioAt (p.replacedList U x) e := by
    have n := norm_sub_norm_le (1:ℂ) (p.replacedList U x l.1 l.2 / p.replacedList U x k.1 k.2)
    rw [norm_one,norm_div,p.replaced_norm,p.replaced_norm,← Real.exp_sub,
      show -p.savedExponent U x l - -p.savedExponent U x k = -p.savedGap U x e by
        unfold savedGap l k;ring] at n
    exact n
  have q : p.radialFactor U x e = 1-exp (-r) := by
    change 1 - ‖p.physicalNode U x e.1‖ / ‖p.physicalNode U x e.2‖ = _
    rw [p.physicalNode_norm,p.physicalNode_norm,← Real.exp_sub]
    unfold r l k
    ring_nf
  have d : p.tangentAt U x e = (r-p.savedGap U x e)/(exp (p.savedGap U x e)-1) := by
    unfold tangentAt radialShift r l k savedGap
    ring
  rw [q,d]
  exact (radial_tangent h r).trans (mul_le_mul_of_nonneg_left b (exp_pos _).le)

theorem tangent_product (reg : Sweep.Regular (index a.u) a.M f) :
    (∏ e ∈ p.selected U x, p.radialFactor U x e) ≤
      exp (p.tangentCost U x) * p.savedCross U x := by
  rw [tangentCost,savedCross,Real.exp_sum,← prod_mul_distrib]
  exact prod_le_prod (fun e he => (p.radialFactor_pos U x reg e he).le) (p.tangent_edge U x)

#print axioms radial_tangent
#print axioms radialShift_kept
#print axioms radialShift_deleted
#print axioms radialShift_bound
#print axioms tangent_product
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
