import QuantRateRadialConvertBase

/-! The top block needs only an absolute first-moment bound on the
low band. The estimate is independent of the number of deleted labels. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Spin Tilt.Growth Coupled
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

private theorem radial_small_exp {w k r : ℝ} (hk : 0 ≤ k) (h : k*w ≤ 1/24) (hr : |r| ≤ w/4) :
    |exp (-k*r) - 1| ≤ k*w/2 := by
  have b : |-k*r| ≤ k*w/4 := by
    rw [abs_mul,abs_neg,abs_of_nonneg hk,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hr hk
  have c : ‖((-k*r:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs];linarith only [b,h]
  have t := Complex.norm_exp_sub_one_le c
  rw [← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs] at t
  linarith only [b,t]

theorem radial_top_point (q : NameAt a) (hq : q.1 = first a)
    (k : ↥(powers a f)) (hP : |p.ratioPref U x k| ≤ 2) :
    |p.radialTerm U x q k| ≤
      10 * ((Sweep.cycles f k.val:ℝ)*k.val * exp (-(k.val:ℝ)*(fittedSource a f).depth (first a)) /
        (fittedSource a f).aligned k) * (fittedSource a f).width (first a) := by
  let w := (fittedSource a f).width (first a)
  have wp : 0 < w := p.safe.widths.rad_pos
  have hp : (k.val:ℝ)*w ≤ 1/24 := by
    have t : (k.val:ℝ) * (|w| * (R+1)) ≤ 1/24 := p.safe.hierarchy.topWidth k
    rw [abs_of_pos wp,← mul_assoc] at t
    exact (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) wp.le)
      (by linarith only [p.safe.widths.one] : 1 ≤ R+1)).trans t
  have e : (fittedSource a f).depth q.1 = 0 := by rw [hq];rfl
  have ea : |p.labelExponent U x q| ≤ w/4 := by
    have h : |p.labelExponent U x q - (fittedSource a f).depth q.1| ≤ (fittedSource a f).width q.1/4 :=
      p.exponent_bound U x _ _
    rw [e,sub_zero,hq] at h
    exact h
  have eb : |p.savedExponent U x q| ≤ w/4 := by
    have h := p.saved_depth_close U x q
    rw [e,sub_zero,hq] at h
    exact h
  have ed : |p.radialShift U x q| ≤ w/2 := by
    have h := p.radialShift_bound U x q
    rw [hq] at h
    exact h
  have g := (abs_sub_le (exp (-(k.val:ℝ)*p.labelExponent U x q)) 1
    (exp (-(k.val:ℝ)*p.savedExponent U x q))).trans (add_le_add
      (radial_small_exp (Nat.cast_nonneg _) hp ea)
      ((abs_sub_comm _ _).trans_le (radial_small_exp (Nat.cast_nonneg _) hp eb)))
  have b : |(exp (-(k.val:ℝ)*p.labelExponent U x q) - exp (-(k.val:ℝ)*p.savedExponent U x q)) *
      p.ratioPref U x k + (k.val:ℝ)*p.radialShift U x q| ≤ 10*(k.val:ℝ)*w := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k.val)]
    linarith only [mul_le_mul g hP (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left ed (Nat.cast_nonneg (α:=ℝ) k.val),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k.val) wp.le]
  have D := physical_aligned_pos k
  simp only [radialTerm,e,show (fittedSource a f).depth (first a) = 0 from rfl,
    mul_zero,Real.exp_zero,mul_one,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Sweep.cycles f k.val)),abs_of_pos D]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)) D.le).trans_eq ?_
  unfold w
  ring

theorem radial_top (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (q : NameAt a) (hq : q.1 = first a) (hP : ∀ k, |p.ratioPref U x k| ≤ 2) :
    (∑ k : ↥(powers a f), if standard a.M < k.val then (0:ℝ) else |p.radialTerm U x q k|) ≤
       10 * N a := by
  have hp := p.safe.widths.rad_pos.trans_le (p.safe.widths.rad_le (first a))
  have top := Drift.top hf reg
  have b := (mul_le_mul_of_nonneg_right (le_abs_self _) hp.le).trans top
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 10))
  rw [driftPower,sum_mul,mul_sum]
  refine sum_le_sum fun k _ => ?_
  split
  · simp
  · exact (p.radial_top_point U x q hq k (hP k)).trans_eq (by ring)

#print axioms radial_top_point
#print axioms radial_top
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
