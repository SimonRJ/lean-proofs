import QuantRateExteriorNodes
import QuantHeight

/-! Exact cancellation for every cross-block edge untouched by a
deletion. Both products use the physical pair order, with numerator
first, and the same selected set as the angular payment. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace Formula
abbrev Edge (a : Sample) := Pairs.Edge (WindowLaw.rank a.row)

def ratioAt (V : NodeList a) (e : Edge a) :=
  let l := physicalLabel a e.1
  let k := physicalLabel a e.2
  ‖1 - V l.1 l.2 / V k.1 k.2‖

def crossEdges (a : Sample) :=
  univ.filter fun e : Edge a => (physicalLabel a e.2).1 < (physicalLabel a e.1).1

theorem across_prod (V : NodeList a) :
    ‖across V‖ = ∏ e ∈ crossEdges a, ratioAt V e := by
  let C (k l : NameAt a) := if k.1 < l.1 then 1 - V l.1 l.2 / V k.1 k.2 else (1:ℂ)
  have ex : across V = ∏ v, ∏ u, C (physicalLabel a u) (physicalLabel a v) := by
    rw [prod_comm]
    simp_rw [prod_names a (C _)]
    rw [prod_names a (fun q => ∏ j, ∏ v, C q ⟨j,v⟩)]
    exact prod_congr rfl fun _ _ => prod_comm
  rw [ex,crossEdges,prod_filter,Fintype.prod_prod_type]
  simp only [norm_prod,C,ratioAt,apply_ite norm,norm_one]

end Formula

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def commonCross := ∏ e ∈ Formula.crossEdges a \ p.selected U x,
    Formula.ratioAt (p.replacedList U x) e

def savedCross := ∏ e ∈ p.selected U x, Formula.ratioAt (p.replacedList U x) e

theorem commonCross_nn : 0 ≤ p.commonCross U x := prod_nonneg fun _ _ => norm_nonneg _

theorem selected_sub : p.selected U x ⊆ Formula.crossEdges a :=
  fun _ he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.1⟩

theorem ratioAt_original (e : Formula.Edge a) :
    Formula.ratioAt (p.originalList U x) e = p.crossFactor U x e := by
  rw [crossFactor,p.unrotate U x e.1,p.unrotate U x e.2,
    mul_div_mul_left _ _ (p.phase_ne U x)]
  rfl

theorem original_across :
    ‖Formula.across (p.originalList U x)‖ =
      p.commonCross U x * ∏ e ∈ p.selected U x, p.crossFactor U x e := by
  rw [Formula.across_prod,← prod_sdiff (p.selected_sub U x)]
  apply congrArg₂ (· * ·) _ (prod_congr rfl fun e _ => p.ratioAt_original U x e)
  apply prod_congr rfl
  intro e he
  have a₁ := (mem_filter.mp (mem_sdiff.mp he).1).2
  have a₂ := (mem_sdiff.mp he).2
  have miss : ¬ (physicalLabel a e.1 ∈ (p.safe.widths.geom U).deleted x ∨
      physicalLabel a e.2 ∈ (p.safe.widths.geom U).deleted x) :=
    fun hit => a₂ (mem_filter.mpr ⟨mem_univ _,a₁,hit⟩)
  obtain ⟨k,l⟩ := not_or.mp miss
  simp only [Formula.ratioAt,p.same_label U x _ k,p.same_label U x _ l]

theorem replaced_across :
    ‖Formula.across (p.replacedList U x)‖ = p.commonCross U x * p.savedCross U x := by
  rw [Formula.across_prod,← prod_sdiff (p.selected_sub U x)]
  rfl

#print axioms original_across
#print axioms replaced_across
end PreparedColumn

open ExteriorProduct
namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def keptJac :=
  let g := p.safe.widths.geom U
  ∏ i, retainedJac (deletedIn a (g.deleted x) i)
    (fun u => deriv (Coupled.ext (U.u i)) (g.savedEntry x i u))

def ratiosIn (i : Index a) :=
  edgeRatios ((fittedSource a f).width i)
    (deletedIn a ((p.safe.widths.geom U).deleted x) i) (p.originalList U x i)

def lateEdges := ∏ i ∈ univ.erase (first a), p.ratiosIn U x i

def firstEdges :=
  let g := p.safe.widths.geom U
  scaledPairs (topTau a f) (g.frameX x) (p.frameRad U x) (p.frameArg U x) (g.frameI x)

theorem keptJac_pos : 0 < p.keptJac U x := by
  let g := p.safe.widths.geom U
  apply prod_pos
  intro i _
  apply prod_pos
  intro u _
  split
  · exact one_pos
  · rw [← missingLog_diagonal p.safe.widths U i (g.saved_bound x i u)]
    exact norm_pos_iff.mpr (Complex.exp_ne_zero _)

theorem ratios_top : p.ratiosIn U x (first a) = p.firstEdges U x := by
  rw [ratiosIn,width_first,p.original_top]
  exact p.top_edge_ratios U x

theorem lateEdges_nn : 0 ≤ p.lateEdges U x := by
  unfold lateEdges ratiosIn edgeRatios
  refine prod_nonneg fun i _ => prod_nonneg fun _ _ => prod_nonneg fun _ _ => ?_
  have hp := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le i)
  split
  · exact div_nonneg (norm_nonneg _) hp.le
  · exact zero_le_one

theorem firstEdges_nn : 0 ≤ p.firstEdges U x := by
  rw [← p.ratios_top,ratiosIn,edgeRatios]
  refine prod_nonneg fun _ _ => prod_nonneg fun _ _ => ?_
  have hp := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le (first a))
  split
  · exact div_nonneg (norm_nonneg _) hp.le
  · exact zero_le_one

theorem wall_payment (p : PreparedColumn a f R) (s : Solution a f R) (x : Circles a) :
    ‖Formula.inner (p.originalList s.U x)‖ * p.keptJac s.U x =
      (p.firstEdges s.U x * p.lateEdges s.U x) * ‖wallJac s p.safe.widths x‖ := by
  let g := p.safe.widths.geom s.U
  have h : ‖Formula.inner (p.originalList s.U x)‖ =
      ∏ i, weylBlock (p.originalList s.U x i) := by
    simp only [Formula.inner,weylBlock,norm_prod,apply_ite norm,norm_one]
  rw [h,← p.ratios_top,lateEdges,mul_prod_erase _ (p.ratiosIn s.U x) (mem_univ (first a)),wallJac]
  dsimp only [keptJac]
  rw [norm_prod,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  exact wall_identity (p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le i))
    (deletedIn a (g.deleted x) i) (p.originalList s.U x i) (p.replacedList s.U x i) _
    (p.same_position s.U x i)

#print axioms keptJac_pos
#print axioms wall_payment
end PreparedColumn


namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def firstHeight := exp (-(a.x:ℝ) * ∑ i, p.frameRad U x i)

def savedHeight := ∏ i : Fin (N a), ‖(p.referenceTop U x i ^ a.x)⁻¹‖

def shiftLoss (i : Index a) (u : Fin (a.fittedPlan.ks.get i)) :=
  let s := fittedSource a f
  p.labelExponent U x ⟨i,u⟩ - (s.depth i + s.width i * (Coupled.ext (U.u i) 0).im)

def heightCost :=
  let g := p.safe.widths.geom U
  ∑ i ∈ univ.erase (first a), ∑ u ∈ deletedIn a (g.deleted x) i,
    ((fittedSource a f).height i:ℝ) * p.shiftLoss U x i u

theorem original_norm (q : NameAt a) :
    ‖p.originalList U x q.1 q.2‖ = exp (-p.labelExponent U x q) := by
  obtain ⟨k,rfl⟩ := (physicalEquiv a).surjective q
  have b := p.physicalNode_norm U x k
  rw [p.unrotate,norm_mul,p.phase_unit,one_mul] at b
  exact b

theorem first_height :
    (∏ u, ‖(p.originalList U x (first a) u ^ (fittedSource a f).height (first a))⁻¹‖) =
      p.firstHeight U x := by
  rw [firstHeight,mul_sum,Real.exp_sum,p.original_top,fitted_height_top]
  refine prod_congr rfl fun u _ => ?_
  rw [← p.frame_node,norm_inv,norm_pow,Shift.node,Complex.norm_exp,
    neg_mul,Real.exp_neg,Real.exp_nat_mul]
  simp

theorem deleted_height (i : Index a) (u : Fin (a.fittedPlan.ks.get i))
    (hu : u ∈ deletedIn a ((p.safe.widths.geom U).deleted x) i) :
    ‖(p.originalList U x i u ^ (fittedSource a f).height i)⁻¹‖ =
      ‖(p.replacedList U x i u ^ (fittedSource a f).height i)⁻¹‖ *
       exp (((fittedSource a f).height i:ℝ) * p.shiftLoss U x i u) := by
  have eq : ‖p.replacedList U x i u‖ = exp (-((fittedSource a f).depth i +
      (fittedSource a f).width i * (Coupled.ext (U.u i) 0).im)) := by
    rw [replacedList,Geometry.savedEntry,if_pos hu,fittedNode,Complex.norm_exp]
    congr 1
    simp [Complex.mul_re,Complex.mul_im]
    <;> ring
  have eo : ‖p.originalList U x i u‖ = exp (-p.labelExponent U x ⟨i,u⟩) :=
    p.original_norm U x ⟨i,u⟩
  rw [norm_inv,norm_inv,norm_pow,norm_pow,eq,eo,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_neg,← Real.exp_neg,← Real.exp_add]
  unfold shiftLoss
  congr 1
  ring

theorem height_payment :
    ‖Formula.monomial f (p.originalList U x)‖ * p.savedHeight U x =
      p.firstHeight U x * exp (p.heightCost U x) * ‖Formula.monomial f (p.replacedList U x)‖ := by
  let g := p.safe.widths.geom U
  let B (i : Index a) := deletedIn a (g.deleted x) i
  let A (V : NodeList a) (i : Index a) := ∏ u, ‖(V i u ^ (fittedSource a f).height i)⁻¹‖
  have b (i : Index a) : A (p.originalList U x) i =
      A (p.replacedList U x) i *
        exp (∑ u ∈ B i, ((fittedSource a f).height i:ℝ) * p.shiftLoss U x i u) := by
    rw [Real.exp_sum]
    unfold B
    rw [deletedIn,prod_filter]
    unfold A
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun u _ => ?_
    split
    · rename_i d
      exact p.deleted_height U x i u (mem_filter.mpr ⟨mem_univ _,d⟩)
    · rename_i d
      rw [mul_one,p.same_position U x i u (fun hu => d (mem_filter.mp hu).2)]
  have x₁ (V : NodeList a) : ‖Formula.monomial f V‖ =
      A V (first a) * ∏ i ∈ univ.erase (first a), A V i := by
    simp only [Formula.monomial,norm_prod]
    exact (mul_prod_erase _ (A V) (mem_univ _)).symm
  have y₁ : A (p.originalList U x) (first a) = p.firstHeight U x := p.first_height U x
  have y₂ : A (p.replacedList U x) (first a) = p.savedHeight U x := by
    unfold A
    rw [fitted_height_top]
    rfl
  rw [x₁,x₁,y₁,y₂]
  have aux : (∏ i ∈ univ.erase (first a), A (p.originalList U x) i) =
      (∏ i ∈ univ.erase (first a), A (p.replacedList U x) i) * exp (p.heightCost U x) := by
    simp_rw [b,prod_mul_distrib]
    rw [← Real.exp_sum]
    rfl
  rw [aux]
  ring

#print axioms height_payment
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
