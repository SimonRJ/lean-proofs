import QuantRateExteriorPay

/-! Group all first variations by the deleted label. This form combines
with any linearisation of the low-frequency radial trace, retaining the
actual saved gaps even when both labels of a pair are replaced. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def gapResponse (k l : NameAt a) : ℝ :=
  if l.1 < k.1 then (exp (p.savedExponent U x k - p.savedExponent U x l) - 1)⁻¹ else 0

def chargedHeight (f : ℕ → ℕ) (k : NameAt a) : ℝ :=
  if k.1 = first a then 0 else ((fittedSource a f).height k.1:ℝ)

def coefficientAt (k : NameAt a) : ℝ :=
  chargedHeight f k + ((∑ l : NameAt a, p.gapResponse U x k l) -
    (∑ l : NameAt a, p.gapResponse U x l k))

theorem height_group :
    p.heightCost U x = ∑ k : NameAt a, p.radialShift U x k * chargedHeight f k := by
  rw [Fintype.sum_sigma,← add_sum_erase _ _ (mem_univ (first a))]
  simp only [chargedHeight,if_true,mul_zero,sum_const_zero,zero_add]
  unfold heightCost
  apply sum_congr rfl
  intro i hi
  have h := (mem_erase.mp hi).1
  rw [if_neg h,deletedIn,sum_filter]
  refine sum_congr rfl fun u _ => ?_
  split
  · rename_i t
    rw [p.radialShift_deleted U x i u (mem_filter.mpr ⟨mem_univ _,t⟩),mul_comm]
  · rename_i t
    rw [p.radialShift_kept U x _ t,zero_mul]

theorem tangent_group :
    p.tangentCost U x = ∑ k : NameAt a, ∑ l : NameAt a,
      (p.radialShift U x k - p.radialShift U x l) * p.gapResponse U x k l := by
  let F := fun k l : NameAt a =>
    (p.radialShift U x k - p.radialShift U x l) * p.gapResponse U x k l
  have e : (∑ k : NameAt a, ∑ l : NameAt a, F k l) =
      ∑ k, ∑ l, F (physicalLabel a k) (physicalLabel a l) := by
    rw [← Equiv.sum_comp (physicalEquiv a) (fun k => ∑ l, F k l)]
    exact sum_congr rfl fun k _ => (Equiv.sum_comp (physicalEquiv a) (F (physicalLabel a k))).symm
  rw [tangentCost,selected,crossPairs,sum_filter,Fintype.sum_prod_type,e]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  by_cases h : (physicalLabel a l).1 < (physicalLabel a k).1
  · by_cases t : physicalLabel a k ∈ (p.safe.widths.geom U).deleted x ∨
        physicalLabel a l ∈ (p.safe.widths.geom U).deleted x
    · simp only [h,t,and_self,if_true,tangentAt,savedGap,F,gapResponse,div_eq_mul_inv]
    · obtain ⟨u,v⟩ := not_or.mp t
      simp only [t,and_false,if_false,F,p.radialShift_kept U x _ u,
        p.radialShift_kept U x _ v,sub_zero,zero_mul]
  · simp only [h,false_and,if_false,F,gapResponse,mul_zero]

theorem height_tangent_group :
    p.heightCost U x + p.tangentCost U x =
      ∑ k ∈ (p.safe.widths.geom U).deleted x,
        p.radialShift U x k * p.coefficientAt U x k := by
  have e : (∑ k ∈ (p.safe.widths.geom U).deleted x, p.radialShift U x k * p.coefficientAt U x k) =
      ∑ k : NameAt a, p.radialShift U x k * p.coefficientAt U x k := by
    refine sum_subset (subset_univ _) fun k _ hk => ?_
    rw [p.radialShift_kept U x k hk,zero_mul]
  rw [p.height_group,p.tangent_group,e]
  simp_rw [sub_mul,sum_sub_distrib]
  rw [sum_comm (f:=fun k l => p.radialShift U x l * p.gapResponse U x k l),
      ← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [coefficientAt,mul_add,mul_sub,mul_sum,mul_sum]

#print axioms height_group
#print axioms tangent_group
#print axioms height_tangent_group
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
