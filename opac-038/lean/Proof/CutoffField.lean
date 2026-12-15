import FittedQuantifiers
import CoupledSpace

/-! The actual displacement on a circle, measured in turns.
A piecewise linear taper agrees with the analytic field on the whole
retained region. It is zero outside the doubled interval. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Clipped Coupled
namespace Cutoff

variable {R t : ℝ}

def loc (R t : ℝ) (z : UnitAddCircle) := psi (2*t*R) (rel z)
def amp (R t : ℝ) (z : UnitAddCircle) := max 0 (min t (2*t-‖z‖/R))
def field (t : ℝ) (u : Disk R) (z : UnitAddCircle) :=
  (amp R t z : ℂ) * Coupled.ext u ((loc R t z/t:ℝ):ℂ)

theorem cut (hR : 1 ≤ R) (ht : 0 < t) (hs : t*R ≤ 1/2000) : Cut (2*t*R) := by
  constructor
  · have : 0 < R := by linarith
    positivity
  · linarith

theorem loc_change (h : Cut (2*t*R)) (x y : UnitAddCircle) :
    |loc R t x - loc R t y| ≤ dist x y := by
  have p : CloseMod (rel x) (rel y) (dist x y) :=
    close_iff.mpr (by rw [cast_rel,cast_rel])
  obtain ⟨j,hj⟩ := p
  unfold loc
  rw [← periodic (2*t*R) (rel y) j]
  exact (psi_change h _ _).trans hj

theorem amp_change (hR : 0 < R) (t : ℝ) (x y : UnitAddCircle) :
    |amp R t x - amp R t y| ≤ dist x y / R := by
  have h0 : 0 ≤ dist x y / R := div_nonneg dist_nonneg hR.le
  have h : |(2*t-‖x‖/R)-(2*t-‖y‖/R)| ≤ dist x y / R := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm,← sub_div,abs_div,abs_of_pos hR]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le x y |>.trans_eq (dist_eq_norm x y).symm) hR.le
  have q := min_change (show |t-t| ≤ dist x y / R by simpa using h0) h
  have a := min_change (show |(0:ℝ)-0| ≤ dist x y / R by simpa using h0)
    (show abs (-min t (2*t-‖x‖/R) - -min t (2*t-‖y‖/R)) ≤ dist x y / R by
      rw [neg_sub_neg,abs_sub_comm]; exact q)
  unfold amp
  have nm (v : ℝ) : -max 0 v = min 0 (-v) := by
    rcases le_total 0 v with h|h
    · rw [max_eq_right h,min_eq_right (neg_nonpos.mpr h)]
    · rw [max_eq_left h,min_eq_left (neg_nonneg.mpr h),neg_zero]
  rw [← nm,← nm,neg_sub_neg,abs_sub_comm] at a
  exact a

theorem bound (ht : 0 < t) (u : Disk R) (hu : ‖u‖ ≤ 1/4) (z : UnitAddCircle) :
    ‖field t u z‖ ≤ t/4 := by
  have ha : 0 ≤ amp R t z := le_max_left _ _
  have hb : amp R t z ≤ t := max_le ht.le (min_le_left _ _)
  rw [field,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  exact (mul_le_mul hb ((ext_norm u _).trans hu) (norm_nonneg _) ht.le).trans_eq (by ring)

theorem on_inner (hR : 1 ≤ R) (ht : 0 < t) (hs : t*R ≤ 1/2000)
    (u : Disk R) {x : ℝ} (hx : |x| ≤ R) :
    field t u ((t*x : ℝ) : UnitAddCircle) = (t:ℂ) * Coupled.ext u (x:ℂ) := by
  have ab : |t*x| ≤ t*R := by rw [abs_mul,abs_of_pos ht]; exact mul_le_mul_of_nonneg_left hx ht.le
  have hr : 0 < R := by linarith
  have nz : ‖((t*x : ℝ) : UnitAddCircle)‖ ≤ t*R := by
    rw [← dist_zero_right,← AddCircle.coe_zero]
    apply close_iff.mp
    exact ⟨0,by simpa using ab⟩
  have hb : amp R t ((t*x : ℝ) : UnitAddCircle) = t := by
    unfold amp
    rw [min_eq_left (by linarith [(div_le_iff₀ hr).mpr nz]),max_eq_right ht.le]
  have hc : loc R t ((t*x : ℝ) : UnitAddCircle) = t*x := by
    rw [loc,psi_eq _ (cast_rel _)]
    exact local_eq (cut hR ht hs) (by linarith [abs_nonneg (t*x)])
  rw [field,hb,hc,mul_div_cancel_left₀ _ ht.ne']

theorem off_outer (hR : 0 < R) (t : ℝ) (u : Disk R) (z : UnitAddCircle)
    (hz : 2*t*R ≤ ‖z‖) : field t u z = 0 := by
  have h : min t (2*t - ‖z‖/R) ≤ 0 :=
    (min_le_right _ _).trans (sub_nonpos.mpr ((le_div_iff₀ hR).mpr hz))
  simp [field,amp,max_eq_left h]

theorem slope (hR : 1 ≤ R) (u : Disk R) (hu : ‖u‖ ≤ 1/4)
    (ha : DiffContOnCl ℂ (Coupled.ext u) (ball 0 (16*R)))
    {x y : ℝ} (hx : |x| ≤ 2*R) (hy : |y| ≤ 2*R) :
    ‖Coupled.ext u x - Coupled.ext u y‖ ≤ |x-y| * (1/(28*R)) := by
  have hv : ‖TransportFix.dd (Coupled.ext u) (x:ℂ) (y:ℂ)‖ ≤ 1/(28*R) := by
    have hd := TransportFix.dd_disk (R:=2*R) (b:=16*R) (D:=1/4) (by linarith)
      (by linarith) ha (fun z _ => (ext_norm u z).trans hu)
      (y:=(y:ℂ)) (x:=(x:ℂ)) (by simpa using hy)
      (by simpa using (hx.trans (show 2*R ≤ 16*R by linarith)))
    exact hd.trans_eq (by rw [div_eq_div_iff (by linarith) (by linarith)]; ring)
  rw [← TransportFix.recover, norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)

theorem norm_small (hR : 1 ≤ R) (ht : 0 < t) (hs : t*R ≤ 1/2000)
    (u : Disk R) (hu : ‖u‖ ≤ 1/4) (z : UnitAddCircle) :
    ‖field t u z‖ ≤ 1/1000/(2*π) := by
  refine (bound ht u hu z).trans ?_
  rw [le_div_iff₀ (by positivity : 0 < 2*π)]
  nlinarith only [hs, mul_le_mul_of_nonneg_left Real.pi_le_four ht.le,
    mul_le_mul_of_nonneg_left hR ht.le]

theorem change (hR : 1 ≤ R) (ht : 0 < t) (hs : t*R ≤ 1/2000)
    (u : Disk R) (hu : ‖u‖ ≤ 1/4)
    (ha : DiffContOnCl ℂ (Coupled.ext u) (ball 0 (16*R)))
    (x y : UnitAddCircle) :
    dist (field t u x) (field t u y) ≤ 1/(2*R) * dist x y := by
  let U := fun z : UnitAddCircle => Coupled.ext u ((loc R t z/t:ℝ):ℂ)
  have hr : 0 < R := by linarith
  have hull (z : UnitAddCircle) : |loc R t z/t| ≤ 2*R := by
    rw [abs_div, abs_of_pos ht,div_le_iff₀ ht]
    exact (cap (cut hR ht hs) _).trans_eq (by ring)
  have diff : ‖U x - U y‖ ≤ dist x y/t * (1/(28*R)) := by
    refine (slope hR u hu ha (hull x) (hull y)).trans ?_
    rw [← sub_div,abs_div,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (loc_change (cut hR ht hs) _ _) ht.le) (by positivity)
  have h1 : ‖((amp R t x : ℂ)-(amp R t y : ℂ))* U y‖ ≤ dist x y / R * (1/4) := by
    rw [norm_mul, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (amp_change hr _ _ _) ((ext_norm u _).trans hu) (norm_nonneg _) (by positivity)
  have h2 : ‖(amp R t x : ℂ) * (U x - U y)‖ ≤ t * (dist x y/t * (1/(28*R))) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (show 0 ≤ amp R t x from le_max_left _ _)]
    exact mul_le_mul (max_le ht.le (min_le_left _ _)) diff (norm_nonneg _) ht.le
  rw [dist_eq_norm,show field t u x - field t u y =
    ((amp R t x : ℂ)-(amp R t y : ℂ))* U y + (amp R t x : ℂ) * (U x - U y) by
      unfold field U; ring]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← mul_assoc t, mul_div_cancel₀ _ ht.ne']
  have hn : 0 ≤ dist x y * R⁻¹ := mul_nonneg dist_nonneg (by positivity)
  simp only [div_eq_mul_inv, mul_inv_rev]
  linarith only [hn]

theorem lip (hR : 1 ≤ R) (ht : 0 < t) (hs : t*R ≤ 1/2000)
    (u : Disk R) (hu : ‖u‖ ≤ 1/4)
    (ha : DiffContOnCl ℂ (Coupled.ext u) (ball 0 (16*R))) :
    LipschitzWith ⟨1/(2*R), by exact div_nonneg (by norm_num) (by linarith)⟩ (field t u) :=
  LipschitzWith.of_dist_le_mul (change hR ht hs u hu ha)

open Filter Topology

theorem inner_derivative (hR : 1 ≤ R) (ht : 0 < t) (hs : t*R ≤ 1/2000)
    (u : Disk R) (ha : DiffContOnCl ℂ (Coupled.ext u) (ball 0 (16*R)))
    {x : ℝ} (hx : |x| < R) :
    HasDerivAt (fun y : ℝ => field t u (y : UnitAddCircle))
      (deriv (Coupled.ext u) (x : ℂ)) (t*x) := by
  have mem : (x : ℂ) ∈ ball (0 : ℂ) (16*R) := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]; linarith
  have hd := (ha.differentiableAt isOpen_ball mem).hasDerivAt.comp_ofReal
  have e : t*x/t = x := mul_div_cancel_left₀ _ ht.ne'
  have hd' : HasDerivAt (fun y : ℝ => Coupled.ext u (y : ℂ))
      (deriv (Coupled.ext u) (x : ℂ)) (t*x/t) := by rw [e]; exact hd
  have hcomp := (hd'.scomp (t*x) ((hasDerivAt_id' (t*x)).div_const t)).const_mul (t:ℂ)
  have he : (t:ℂ) * ((1/t:ℝ) • deriv (Coupled.ext u) (x:ℂ)) =
      deriv (Coupled.ext u) (x:ℂ) := by
    rw [Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,mul_one_div,
      div_self ht.ne',Complex.ofReal_one,one_mul]
  rw [he] at hcomp
  apply hcomp.congr_of_eventuallyEq
  have hn : ∀ᶠ y : ℝ in 𝓝 (t*x), |y/t| < R :=
    (continuousAt_id.div_const t).abs.eventually (gt_mem_nhds (by simpa [e] using hx))
  filter_upwards [hn] with y hy
  have q := on_inner hR ht hs u hy.le
  rw [mul_div_cancel₀ _ ht.ne'] at q
  exact q

#print axioms inner_derivative
#print axioms on_inner
#print axioms off_outer
#print axioms norm_small
#print axioms lip
end Cutoff
end OPAC038.Torus.Iterated.Fitted.Outside

