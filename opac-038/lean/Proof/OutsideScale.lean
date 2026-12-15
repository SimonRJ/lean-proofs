import OutsideTransfer

/-! The volume change for the retained angles can be paid for uniformly
with one unit of the deletion price, even when the top block is empty. -/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Tilt Tilt.Growth Tilt.Sweep

variable {a : Sample}
theorem scale_floor (a : Sample) {k : ℕ} (hk : k ∈ a.fittedPlan.ks) {s : ℝ}
    (h : 1/(a.M:ℝ)^3 ≤ s) : exp (-(k:ℝ)) ≤ s := by
  have lb : 3*log (a.M:ℝ) ≤ (k:ℝ) := Labels.fitted_lower a.h a.S.toSampling a.g
    (Saddle.analyticHeights a.h a.S.toSampling a.g) k hk
  have mp : 0 < (a.M:ℝ) := by
    have t := big_M a.S.toSampling
    exact_mod_cast (show 0 < a.M by omega)
  refine (exp_le_exp.mpr (neg_le_neg lb)).trans (le_trans (le_of_eq ?_) h)
  rw [exp_neg,one_div, show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.exp_nat_mul,exp_log mp]

namespace Geometry
variable (g : Geometry a)
def fullScale : Index a → ℝ :=
  Fin.cons (topScale g.t (topDim a)) (fun i => g.s i ^ laterDim a i)

theorem fullScale_prod : (∏ i, g.fullScale i) = g.scale 1 := by
  have eq : (∏ b, g.scales b) = ∏ i, g.s i ^ laterDim a i := by
    have h := (byBlock a).prod_comp (fun j => g.s j.1)
    rw [Fintype.prod_sigma] at h
    simpa only [prod_const,card_univ,Fintype.card_fin] using h
  change (∏ i : Fin (a.tail.length+1), g.fullScale i) = _
  rw [Fin.prod_univ_succ]
  change topScale g.t (topDim a) * (∏ i, g.s i ^ laterDim a i) = _
  rw [← eq,topScale,scale,massScale]
  ring

theorem pay_volume (J : Deleted a) (x : Circles a) (c : ℝ) (hc : 0 ≤ c)
    (P : Index a → ℝ) (hp : ∀ i, 0 ≤ P i)
    (bound : ∀ i, P i ≤ exp (fee a J i) * g.fullScale i * g.factors J i (x i)) :
    c * (∏ i, P i) ≤ exp (Iterated.price (a:=a) J) * g.scale c * ∏ i, g.factors J i (x i) := by
  refine (mul_le_mul_of_nonneg_left (prod_le_prod (fun i _ => hp i) (fun i _ => bound i)) hc).trans_eq ?_
  rw [prod_mul_distrib,prod_mul_distrib,← Real.exp_sum,g.fullScale_prod,price_eq]
  unfold fee scale massScale
  ring

end Geometry

end OPAC038.Torus.Iterated.Fitted.Outside

