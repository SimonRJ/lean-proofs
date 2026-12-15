import QuantRateEdgesPoint
import QuantRateEdgeCount

/-! The directed ratios in every later block are paid by a fixed
deletion price and one eighth of the restricted angular gain. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume Coupled
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn

variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def listedPay (v u : NameAt a) :=
  p.livePay U x ((physicalEquiv a).symm v) ((physicalEquiv a).symm u)

theorem listedPay_sum :
    ∑ v, ∑ q, p.listedPay U x v q = p.liveGain U x := by
  have eq (v : NameAt a) : ∑ q, p.listedPay U x v q =
      ∑ l, p.livePay U x ((physicalEquiv a).symm v) l :=
    Equiv.sum_comp (physicalEquiv a).symm (p.livePay U x ((physicalEquiv a).symm v))
  simp_rw [eq]
  rw [Equiv.sum_comp (physicalEquiv a).symm (fun k => ∑ l, p.livePay U x k l)]
  have e : p.liveGain U x = ∑ e : Formula.Edge a,
      if e ∈ p.livePairs U x then p.angularGain U x e else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,liveGain]
  rw [e,Fintype.sum_prod_type]
  rfl

theorem edge_payment (small : (32:ℝ)*10^16*Growth.step a.M ≤ 1)
    (d : Severe.Fit a 1 0) (cap : R ≤ exp 100000)
    (i : Fin a.tail.length) (u v : Fin (a.fittedPlan.ks.get i.succ))
    (q : NameAt a) (hq : q.1 < i.succ) :
    ‖1 - p.originalList U x i.succ u / p.originalList U x i.succ v‖ /
      (fittedSource a f).width i.succ ≤
      exp (500000 + ((laterBefore a i:ℝ) / (16 * (laterDim a i:ℝ))) *
        (p.listedPay U x ⟨i.succ,u⟩ q + p.listedPay U x ⟨i.succ,v⟩ q)) := by
  let k := (physicalEquiv a).symm ⟨i.succ,u⟩
  let l := (physicalEquiv a).symm ⟨i.succ,v⟩
  let b := (physicalEquiv a).symm q
  have label (y : NameAt a) : physicalLabel a ((physicalEquiv a).symm y) = y :=
    (physicalEquiv a).apply_symm_apply _
  have hk : (physicalLabel a k).1 = i.succ := by unfold k; rw [label]
  have hl : (physicalLabel a l).1 = i.succ := by unfold l; rw [label]
  have hb : (physicalLabel a b).1 < i.succ := by unfold b; rw [label]; exact hq
  have hu := p.edgeDir_bound U x small d cap i k b hk hb
  have hv := p.edgeDir_bound U x small d cap i l b hl hb
  refine EdgePayment.merge hu hv (p.livePay_nn U x k b) (p.livePay_nn U x l b)
    (by positivity) ?_
  rw [originalList,originalList,div_div_div_cancel_right₀ (p.phase_ne U x)]
  have hp := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le i.succ)
  have h := norm_sub_le_norm_sub_add_norm_sub (p.edgeDir U x k) (p.edgeDir U x b) (p.edgeDir U x l)
  rw [norm_sub_rev (p.edgeDir U x b)] at h
  have m := (p.edgeDir_radial U x i k l hk hl).trans (add_le_add le_rfl h)
  refine (div_le_div_of_nonneg_right m hp.le).trans_eq ?_
  rw [add_div,add_div,mul_div_cancel_right₀ _ hp.ne',add_assoc]

theorem late_edges (small : (32:ℝ)*10^16*Growth.step a.M ≤ 1)
    (d : Severe.Fit a 1 0) (cap : R ≤ exp 100000) :
    p.lateEdges U x ≤ exp (10^6 * Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x) +
      p.liveGain U x / 8) := by
  rw [← listedPay_sum]
  exact edge_aggregation ((p.safe.widths.geom U).deleted x) (fittedSource a f).width
    (p.originalList U x) (p.listedPay U x)
    (fun i => p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le i))
    (fun v u => p.livePay_nn U x _ _) (fun i u v _ _ => p.edge_payment U x small d cap i u v)

end PreparedColumn

theorem late_edges_uniform (R : ℝ) (_hR : 10^6 ≤ R) (cap : R ≤ exp 100000) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a),
        p.lateEdges U x ≤ exp (10^6 * Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x) +
          p.liveGain U x / 8) := by
  obtain ⟨m,H⟩ := later_step_small (32*10^16)
  obtain ⟨n,F⟩ := Severe.fit_uniform (D:=1) (K:=0) le_rfl le_rfl
  exact ⟨m+n,fun a ha _ _ _ p U x =>
    p.late_edges U x (H a (by omega)) (F a (by omega)) cap⟩

#print axioms PreparedColumn.listedPay_sum
#print axioms PreparedColumn.edge_payment
#print axioms late_edges_uniform
end OPAC038.Torus.Iterated.Fitted.Outside
