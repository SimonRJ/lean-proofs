import QuantMixedOriented
import FittedPairIdentity

/-! Holomorphy across within-block collisions. -/
noncomputable section
open MeasureTheory Metric Filter Topology
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled TransportFix
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem ext_hol (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a) {z : ℂ}
    (hz : ‖z‖ ≤ 4*R) : AnalyticAt ℂ (Coupled.ext (U.u i)) z :=
  (U.holo i).differentiableOn.analyticAt (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr (by linarith)))

theorem dd_short (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a) {x y : ℂ}
    (hx : ‖x‖ ≤ 4*R) (hy : ‖y‖ ≤ 4*R) :
    ‖dd (Coupled.ext (U.u i)) x y‖ ≤ 1/100 := by
  have b := dd_disk (R:=4*R) (b:=16*R) (D:=1/4)
    (by linarith) (by linarith) (U.holo i)
    (fun z _ => (Coupled.ext_norm _ z).trans ((norm_le_pi_norm U.u i).trans U.bound))
    hy (hx.trans (by linarith))
  refine b.trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 16*R-4*R)]
  linarith

theorem sine_analytic {t : ℂ} (ht : ‖t‖ < 1/100) :
    AnalyticAt ℂ (fun z => if z = 0 then 0 else Complex.log (Complex.sin z / z)) t := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [ball_mem_nhds t (by linarith : 0 < 1/100-‖t‖)] with z hz
  exact FiniteSource.log_sinc_at (by linarith only [mem_ball.mp hz,norm_sub_norm_le z t,dist_eq_norm z t])

def logDisk (f : ℕ → ℕ) (U : Fields a R) (i : Index a) (z : ℂ × ℂ) :=
  missingLog f U i z.1 z.2

theorem log_analytic_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X Y : E → ℂ} {w : E} (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a)
    (d : (fittedSource a f).Domain (1000*R))
    (dx : AnalyticAt ℂ X w) (dy : AnalyticAt ℂ Y w)
    (hx : ‖X w‖ ≤ 4*R) (hy : ‖Y w‖ ≤ 4*R)
    (hd : AnalyticAt ℂ (fun z => dd (Coupled.ext (U.u i)) (X z) (Y z)) w) :
    AnalyticAt ℂ (fun z => missingLog f U i (X z) (Y z)) w := by
  let s := fittedSource a f
  let t := fun z => (s.width i:ℂ)*(FiniteSource.node U.u i (X z) - FiniteSource.node U.u i (Y z))/2
  have dt : AnalyticAt ℂ t w := by
    unfold t
    simp only [div_eq_mul_inv]
    exact ((analyticAt_const (v:=(s.width i:ℂ))).mul
      (((transformed_analytic hR U i (mem_closedBall_zero_iff.mpr hx)).comp' dx).sub
      ((transformed_analytic hR U i (mem_closedBall_zero_iff.mpr hy)).comp' dy))).mul
        (analyticAt_const (v:=(2:ℂ)⁻¹))
  have lt : ‖t w‖ < 1/100 := by
    have h (z : ℂ) (hz : ‖z‖ ≤ 4*R) : ‖(2:ℂ)*FiniteSource.node U.u i z‖ ≤ 40*(1000*R) := by
      rw [norm_mul,Complex.norm_ofNat]
      linarith only [transformed_bound hR U i (mem_closedBall_zero_iff.mpr hz),hR]
    have q := d.sine_small i (h _ hx) (h _ hy)
    rw [show ((fittedSource a f).width i:ℂ) * (2*FiniteSource.node U.u i (X w) -
      2*FiniteSource.node U.u i (Y w))/2 = 2*t w by unfold t s; ring,norm_mul,Complex.norm_ofNat] at q
    linarith
  let g := fun z => 1 + dd (Coupled.ext (U.u i)) (X z) (Y z)
  have dg : AnalyticAt ℂ g w := (analyticAt_const (v:=(1:ℂ))).add hd
  have sl : g w ∈ Complex.slitPlane := Complex.mem_slitPlane_of_norm_lt_one
    ((dd_short hR U i hx hy).trans_lt (by norm_num))
  exact ((FiniteSource.analytic_clog_at sl).comp' dg).add ((sine_analytic lt).comp' dt)

theorem log_analytic_left (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a)
    (d : (fittedSource a f).Domain (1000*R)) {x y : ℂ}
    (hx : ‖x‖ ≤ 4*R) (hy : ‖y‖ ≤ 4*R) :
    AnalyticAt ℂ (fun z => missingLog f U i z y) x := by
  refine log_analytic_comp (X:=id) (Y:=fun _ => y) hR U i d analyticAt_id analyticAt_const hx hy ?_
  exact (dd_holo (U.holo i) (show ‖y‖ < 16*R by linarith)).differentiableOn.analyticAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))

theorem log_analytic_off (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a)
    (d : (fittedSource a f).Domain (1000*R)) {p : ℂ × ℂ}
    (hx : ‖p.1‖ ≤ 4*R) (hy : ‖p.2‖ ≤ 4*R) (ne : p.1 ≠ p.2) :
    AnalyticAt ℂ (logDisk f U i) p := by
  refine log_analytic_comp (X:=Prod.fst) (Y:=Prod.snd) hR U i d analyticAt_fst analyticAt_snd hx hy ?_
  have e := (ext_hol hR U i hx).comp' (analyticAt_fst (p:=p))
  have g := (ext_hol hR U i hy).comp' (analyticAt_snd (p:=p))
  refine ((e.sub g).div (analyticAt_fst.sub analyticAt_snd) (sub_ne_zero.mpr ne)).congr ?_
  filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (show p.1 ≠ p.2 from ne)] with z hz
  exact (if_neg (show z.1 ≠ z.2 from hz)).symm

theorem log_analytic_right (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a)
    (d : (fittedSource a f).Domain (1000*R)) {x y : ℂ}
    (hx : ‖x‖ ≤ 4*R) (hy : ‖y‖ ≤ 4*R) :
    AnalyticAt ℂ (fun z => missingLog f U i x z) y := by
  simp_rw [missingLog_symm f U i x]
  exact log_analytic_left hR U i d hy hx

theorem log_disk_bound (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a)
    (d : (fittedSource a f).Domain (1000*R)) {x y : ℂ}
    (hx : ‖x‖ ≤ 4*R) (hy : ‖y‖ ≤ 4*R) :
    ‖missingLog f U i x y‖ ≤ 1/32 := by
  have bd := d.sine_tiny i (transformed_bound hR U i (mem_closedBall_zero_iff.mpr hx))
    (transformed_bound hR U i (mem_closedBall_zero_iff.mpr hy))
  have b := dd_short hR U i hx hy
  have h := Complex.norm_log_one_add_half_le_self (b.trans (by norm_num : (1:ℝ)/100 ≤ 1/2))
  unfold missingLog
  exact (norm_add_le _ _).trans (add_le_add h bd |>.trans (by linarith only [b]))

#print axioms log_disk_bound
#print axioms log_analytic_right
#print axioms log_analytic_left
#print axioms log_analytic_off
end OPAC038.Torus.Iterated.Fitted.Outside
