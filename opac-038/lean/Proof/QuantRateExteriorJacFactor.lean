import QuantRateExteriorJacLocal

/-! Charge each affected block a factor exp(5 times the number
of its deleted coordinates) per label, including the top block. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Clipped Mollify Deformation
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

namespace PreparedColumn
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def savedSlope (q : NameAt a) :=
  deriv (Coupled.ext (U.u q.1)) ((p.safe.widths.geom U).savedEntry x q.1 q.2)

def jacFactor (q : NameAt a) : ℝ :=
  let g := p.safe.widths.geom U
  exp (5*(removed (a:=a) (g.deleted x) q.1:ℝ)) *
    if q.2 ∈ deletedIn a (g.deleted x) q.1 then 1 else ‖1+p.savedSlope U x q‖

theorem savedSlope_bound (q : NameAt a) : ‖p.savedSlope U x q‖ ≤ 1/2 := by
  let g := p.safe.widths.geom U
  have h : ‖g.savedEntry x q.1 q.2‖ ≤ 4*R :=
    (g.saved_bound x q.1 q.2).trans (by change R ≤ 4*R;linarith only [p.safe.widths.one])
  have b := wall_dd_rate p.safe.widths.large U q.1 h h
  rw [TransportFix.dd,if_pos rfl] at b
  exact b.trans (by linarith only [(norm_le_pi_norm U.u q.1).trans U.bound])

theorem jacFactor_large (q : NameAt a)
    (h : removed (a:=a) ((p.safe.widths.geom U).deleted x) q.1 ≠ 0) :
    3 ≤ p.jacFactor U x q := by
  let m := removed (a:=a) ((p.safe.widths.geom U).deleted x) q.1
  have r : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have e : 6 ≤ exp (5*m) := by linarith only [r,Real.add_one_le_exp (5*(m:ℝ))]
  unfold jacFactor
  refine le_trans (by norm_num : (3:ℝ) ≤ 6*(1/2)) (mul_le_mul e ?_ (by norm_num) (exp_pos _).le)
  split
  · norm_num
  · exact away_zero (p.savedSlope_bound U x q)

theorem jacFactor_kept (q : NameAt a)
    (h : q.2 ∉ deletedIn a ((p.safe.widths.geom U).deleted x) q.1) :
    ‖1+p.savedSlope U x q‖ ≤ p.jacFactor U x q := by
  simp only [jacFactor,if_neg h]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))

theorem jacFactor_exact (q : NameAt a)
    (h : removed (a:=a) ((p.safe.widths.geom U).deleted x) q.1 = 0) :
    p.jacFactor U x q = ‖1+p.savedSlope U x q‖ := by
  have hk := ExteriorProduct.del_none (p.safe.widths.geom U) x q.1 h q.2
  simp [jacFactor,h,hk]

theorem jacFactor_split :
    (∏ k, p.jacFactor U x (topKey a k)) * (∏ l, p.jacFactor U x (lateKey a l)) =
      exp (5*Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x)) * p.keptJac U x := by
  have h := Equiv.prod_comp (allLabels a) (p.jacFactor U x)
  rw [Fintype.prod_sum_type,Fintype.prod_sigma] at h
  change (∏ k, p.jacFactor U x (allLabels a (Sum.inl k))) *
      (∏ l, p.jacFactor U x (allLabels a (Sum.inr l))) = _
  rw [h,price_eq,mul_sum,Real.exp_sum,keptJac]
  simp only [jacFactor,savedSlope,prod_mul_distrib,ExteriorProduct.retainedJac]
  congr 1
  refine prod_congr rfl (fun i _ => ?_)
  rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul]
  congr 1
  ring

theorem cut_later_lip (k : Fin (tail a)) :
    LipschitzWith 1 ((p.safe.widths.geom U).D.laterFn k) := by
  let w := p.safe.widths
  let i := (byBlock a k).1
  have h := Cutoff.lip w.one (w.later i).2.1 (w.later i).2.2 (U.u i.succ)
    ((norm_le_pi_norm U.u _).trans U.bound) (U.holo _)
  refine h.weaken ?_
  change 1/(2*R) ≤ (1:ℝ)
  rw [div_le_iff₀ (by linarith [w.one])]
  linarith [w.one]

theorem cut_top_lip (k : Fin (topDim a+1)) :
    LipschitzWith 1 ((p.safe.widths.geom U).D.top k) := by
  let w := p.safe.widths
  let d := (w.geom U).D
  let t := topTurns a f
  have tp : 0 < t := w.ht
  have rp : 0 < R := by linarith only [w.large]
  have hb (j : Fin (topDim a+1)) (y : UnitAddCircle) : ‖d.topFn j y‖ ≤ t/4 :=
    Cutoff.bound w.ht _ ((norm_le_pi_norm U.u (first a)).trans U.bound) y
  have hl : 16/d.b*(t/4)+17/4*(d.L:ℝ) ≤ 1 := by
    change 16/(t*R)*(t/4)+17/4*(1/(2*R)) ≤ (1:ℝ)
    rw [show 16/(t*R)*(t/4)+17/4*(1/(2*R)) = 49/(8*R) by field_simp;ring]
    rw [div_le_iff₀ (by positivity)]
    linarith only [w.large]
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [dist_eq_norm,NNReal.coe_one]
  exact (Mollify.field_change (le_refl _) d.hi d.small hb d.topLip k y z).trans
    (mul_le_mul_of_nonneg_right hl dist_nonneg)

#print axioms jacFactor_split
#print axioms cut_later_lip
#print axioms cut_top_lip
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
