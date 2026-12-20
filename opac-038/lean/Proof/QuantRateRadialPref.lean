import QuantRateRadialPrefScalar
import QuantRatePaddedTrace

/-! The exact radial prefactor differs from one by a multiple of the
active trace cost. Angles on deleted coordinates may be arbitrary. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth WindowLaw Spin
open Stage.ClippedProduct Stage.Volume Coupled
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a) (k : ↥(powers a f))

include p in
theorem radial_cost_point (i : Index a) (T : Fin (a.fittedPlan.ks.get i) → ℝ)
    (ht : ∀ v, |T v - (fittedSource a f).depth i| ≤ (fittedSource a f).width i / 4) :
    |(∑ v, exp (-(k.val:ℝ)*T v)) - (fittedSource a f).realWeight k i| ≤
      (fittedSource a f).traceCost R k i * (fittedSource a f).aligned k := by
  let s := fittedSource a f
  have h (v : Fin (a.fittedPlan.ks.get i)) : |T v - s.depth i| ≤ s.amplitude R i := by
    have hp : 0 < s.width i := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le i)
    rw [FiniteSource.amplitude,abs_of_pos hp]
    exact (ht v).trans (le_trans (by linarith only [hp] : s.width i / 4 ≤ s.width i)
      (le_mul_of_one_le_right hp.le (by linarith only [p.safe.widths.one])))
  have eq : s.realWeight k i =
      ∑ _ : Fin (a.fittedPlan.ks.get i), exp (-(k.val:ℝ) * s.depth i) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl
  change |(∑ v, exp (-(k.val:ℝ)*T v)) - s.realWeight k i| ≤ s.traceCost R k i * s.aligned k
  rw [eq,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun v _ =>
    RadialPref.close_factor (Nat.cast_nonneg k.val) (h v))).trans_eq ?_)
  have hp : 0 < s.aligned k := physical_aligned_pos k
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,FiniteSource.real_traceCost,
    mul_right_comm _ _ (s.aligned k),div_mul_cancel₀ _ hp.ne',← mul_assoc]
  rfl

include p in
theorem radial_cost (ρ : Radii) (y : T (WindowLaw.rank a.row)) (E : NameAt a → ℝ)
    (eq : ∀ l, ‖Damping.node ρ y l‖ = exp (-E (physicalLabel a l)))
    (ht : ∀ q, |E q - (fittedSource a f).depth q.1| ≤ (fittedSource a f).width q.1 / 4) :
    |Damping.radial ρ y k.val / (fittedSource a f).aligned k - 1| ≤
      ∑ i, (fittedSource a f).traceCost R k i := by
  have h : Damping.radial ρ y k.val =
      ∑ i : Index a, ∑ v, exp (-(k.val:ℝ) * E ⟨i,v⟩) := by
    have t := Equiv.sum_comp (physicalEquiv a) (fun q => exp (-(k.val:ℝ) * E q))
    rw [Fintype.sum_sigma] at t
    rw [← t]
    unfold Damping.radial
    refine sum_congr rfl fun l _ => ?_
    rw [eq,← exp_nat_mul,mul_neg,neg_mul]
    rfl
  have hp := physical_aligned_pos k
  rw [h,div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  unfold FiniteSource.aligned
  rw [← sum_sub_distrib,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    p.radial_cost_point k i (fun v => E ⟨i,v⟩) (fun v => ht ⟨i,v⟩))

theorem saved_radial_cost :
    |Damping.radial (p.savedRadius U x) (0 : T (WindowLaw.rank a.row)) k.val /
      (fittedSource a f).aligned k - 1| ≤ ∑ i, (fittedSource a f).traceCost R k i := by
  refine p.radial_cost k _ _ (p.savedExponent U x) ?_ (p.saved_depth_close U x)
  intro l
  rw [saved_node,savedPhysicalNode,norm_mul,phase_unit,one_mul]
  exact p.replaced_norm U x _

theorem physical_radial_cost :
    |Damping.radial (p.physicalRadius U x) (p.physicalAngle U x) k.val /
      (fittedSource a f).aligned k - 1| ≤ ∑ i, (fittedSource a f).traceCost R k i :=
  p.radial_cost k _ _ (p.labelExponent U x) (p.physicalNode_norm U x)
    (fun q => p.exponent_bound U x q.1 _)

theorem saved_norm_cost :
    |‖p.savedSums U x k.val‖ / (fittedSource a f).aligned k - 1| ≤
      ∑ i, (fittedSource a f).traceCost R k i := by
  have t := PaddedLog.trace_cost p.safe.widths U x univ k
  rw [PaddedLog.trace_all] at t
  have e := (abs_norm_sub_norm_le _ _).trans t
  rw [norm_one,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (physical_aligned_pos k)] at e
  exact e

theorem ratioPref_bound :
    |p.ratioPref U x k - 1| ≤ 20 * (∑ i, (fittedSource a f).traceCost R k i) :=
  RadialPref.scaled (physical_aligned_pos k) (p.physical_radial_cost U x k)
    (p.saved_radial_cost U x k) (p.saved_norm_cost U x k) (p.cost k)

#print axioms radial_cost
#print axioms saved_norm_cost
#print axioms ratioPref_bound
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
