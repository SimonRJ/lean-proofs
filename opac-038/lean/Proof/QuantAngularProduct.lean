import QuantAngular

/-! At actual displaced radii, every ordered deleted cross pair is paid
exactly once. No nonvanishing hypothesis on the physical traces. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def savedSums := nodeSums f U ((p.safe.widths.geom U).savedEntry x)
def angularGain (e : Pairs.Edge (WindowLaw.rank a.row)) :=
  surplus (Pairs.angle (p.physicalRadius U x) (p.physicalAngle U x) e)
    ((fittedSource a f).depth (physicalLabel a e.1).1) a.M
    (earlierCount a (physicalLabel a e.1).1)

theorem label_payment (reg : Sweep.Regular (index a.u) a.M f)
    (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M)
    (l m : NameAt a) (h : m.1 < l.1) (z : Arc.C) :
    let r := p.labelExponent U x l
    let s := p.labelExponent U x m
    exp (-(r-s)) < 1 ∧
      weylLog z (exp (-(r-s))) + surplus z ((fittedSource a f).depth l.1) a.M (earlierCount a l.1) ≤
      Sweep.deficit z (exp (-(r+s))) f (p.savedSums U x) (standard a.M) := by
  rcases l with ⟨i,v⟩
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero => exact False.elim ((not_lt.mpr (first_le a m.1)) h)
  | succ i =>
    let u := Fin.cast (width_eq a m.1).symm m.2
    let w := Fin.cast (width_eq a i.succ).symm v
    have hl := abs_le.mp ((p.exponent_bound U x i.succ w).trans (scale_tiny p i i.succ le_rfl))
    have he := abs_le.mp ((p.exponent_bound U x m.1 u).trans (scale_tiny p i m.1 (le_of_lt h)))
    rw [depth_later] at hl
    dsimp only [earlierCount,Fin.cons_succ]
    rw [depth_later]
    refine ⟨exp_lt_one_iff.mpr ?_,p.pay_actual U x reg bd i m.1 h w u z⟩
    change -(p.exponentAt U x i.succ w - p.exponentAt U x m.1 u) < 0
    linarith only [hl,he,separation_all a f i m.1 h,later_pos a i]

theorem physical_payment_edge (reg : Sweep.Regular (index a.u) a.M f)
    (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M)
    (e : Pairs.Edge (WindowLaw.rank a.row)) (h : (physicalLabel a e.2).1 < (physicalLabel a e.1).1) :
    let ρ := p.physicalRadius U x
    let y := p.physicalAngle U x
    Pairs.ratio ρ y e < 1 ∧
      weylLog (Pairs.angle ρ y e) (Pairs.ratio ρ y e) + p.angularGain U x e ≤
        Pairs.total ρ y f (p.savedSums U x) (standard a.M) e := by
  let z := Pairs.angle (p.physicalRadius U x) (p.physicalAngle U x) e
  have H := p.label_payment U x reg bd (physicalLabel a e.1) (physicalLabel a e.2) h z
  have eq : Pairs.ratio (p.physicalRadius U x) (p.physicalAngle U x) e =
      exp (-(p.labelExponent U x (physicalLabel a e.1) - p.labelExponent U x (physicalLabel a e.2))) := by
    change ‖p.physicalNode U x e.1‖ / ‖p.physicalNode U x e.2‖ = _
    rw [physicalNode_norm,physicalNode_norm,← exp_sub,neg_sub,sub_neg_eq_add]
    ring_nf
  have eq' : Pairs.product (p.physicalRadius U x) (p.physicalAngle U x) e =
      exp (-(p.labelExponent U x (physicalLabel a e.1) + p.labelExponent U x (physicalLabel a e.2))) := by
    change ‖p.physicalNode U x e.1‖ * ‖p.physicalNode U x e.2‖ = _
    rw [physicalNode_norm,physicalNode_norm,← exp_add,neg_add]
  dsimp only [Pairs.total]
  rw [eq,eq']
  exact H

def selected := crossPairs a ((p.safe.widths.geom U).deleted x)
def crossFactor (e : Pairs.Edge (WindowLaw.rank a.row)) :=
  ‖1 - p.physicalNode U x e.1 / p.physicalNode U x e.2‖
def radialFactor (e : Pairs.Edge (WindowLaw.rank a.row)) :=
  1 - Pairs.ratio (p.physicalRadius U x) (p.physicalAngle U x) e

theorem cross_product (reg : Sweep.Regular (index a.u) a.M f)
    (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M) :
    let ρ := p.physicalRadius U x
    let y := p.physicalAngle U x
    let P := p.selected U x
    (∏ e ∈ P, p.crossFactor U x e) ≤ (∏ e ∈ P, p.radialFactor U x e) *
       exp ((∑ e ∈ P, Pairs.total ρ y f (p.savedSums U x) (standard a.M) e) -
         ∑ e ∈ P, p.angularGain U x e) := by
  intro ρ y P
  rw [← sum_sub_distrib,Real.exp_sum,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => norm_nonneg _) ?_
  intro e he
  obtain ⟨hlt,hpay⟩ := p.physical_payment_edge U x reg bd e (mem_filter.mp he).2.1
  have bound := Real.exp_le_exp.mpr (le_sub_iff_add_le.mpr hpay)
  rw [← Pairs.factor_eq _ _ _ hlt] at bound
  rw [mul_comm]
  exact (div_le_iff₀ (sub_pos.mpr hlt)).mp bound

#print axioms cross_product
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
