import QuantLogLater
import QuantTopKernel
import QuantTopMass

/-! Exact removal of the raw coordinate from either side of the top
kernel. On the active set the restored coordinate is not clipped. Its
empirical sum and its reference mean are both zero. -/
noncomputable section
open MeasureTheory Finset Metric Real
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Compact.Powers Compact.Slice Outside.FittedReference Coupled
open Stage.Volume Stage.ClippedProduct
open Outside (Fields fittedSource fitted_size_pos fittedNode PreparedColumn)
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
open Outside.TopKernel

variable {a : Sample} {f : ℕ → ℕ} {R t : ℝ} {D : Angles a} {z : Product a}

theorem raw_top_zero (ht : 0 < t) (hb : D.b = t*R) (hz : active D R t z) :
    ∑ k, clip R ((full (first a) (z (first a))).points k) = 0 := by
  have e := coords_first a (byBlock a) (coords a (byBlock a) z).1 (coords a (byBlock a) z).2
  simp only [Prod.mk.eta,MeasurableEquiv.symm_apply_apply] at e
  have hx : z (first a) ∈ sectionBox (topDim a) R := by
    rw [e]
    exact (trace_boxes D ht hb).2 hz.2.1
  simp only [full,dif_pos rfl]
  refine Eq.trans (sum_congr rfl ?_) (sum_restorePair (0,z (first a)))
  intro k _
  have h := abs_le.mp (cube_iff.mp hx k)
  change clip R (restorePair (0,z (first a)) k) = _
  rw [clip,min_eq_right h.2,max_eq_right h.1]

theorem drift_remove (hR : 1 ≤ R) (i : Block a) (x : Coord a i)
    (hz : ∑ k, clip R ((full i x).points k) = 0) {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall 0 R)) (c : ℂ) :
    drift R i x (fun y => F y - c*y) = drift R i x F := by
  have cont := hF.sub (continuousOn_const.mul (continuousOn_id' _) : ContinuousOn
    (fun y : ℂ => c*y) (closedBall 0 R))
  rw [drift_eq hR _ _ cont,drift_eq hR _ _ hF,sum_sub_distrib,← mul_sum,
    ← Complex.ofReal_sum,hz,Complex.ofReal_zero,mul_zero,sub_zero]
  have hi := ref_int hR (width_pos a i) hF
  have hj := (ref_int hR (width_pos a i) (continuousOn_id' _ : ContinuousOn
    (fun z : ℂ => z) (closedBall 0 R))).const_mul c
  unfold laws
  rw [integral_sub hi hj,integral_const_mul,mean_zero _ hR,mul_zero,sub_zero]

def slope (p : Labels a f) : ℂ :=
  (ratio p:ℂ) * (Complex.I * (phase p:ℂ)) / (N a:ℂ)

def clean (f : ℕ → ℕ) (U : Fields a R) (p : Labels a f) (y : ℂ) :=
  amp f U (first a) p y - slope p * y

theorem clean_analytic (hR : 1 ≤ R) (U : Fields a R) (p : Labels a f) :
    AnalyticOnNhd ℂ (clean f U p) (closedBall 0 (4*R)) :=
  fun z hz => (amp_analytic hR U (first a) p z hz).sub (analyticAt_const.mul analyticAt_id)

theorem clean_drift (hR : 1 ≤ R) (ht : 0 < t) (hb : D.b = t*R) (hz : active D R t z)
    (U : Fields a R) (p : Labels a f) :
    drift R (first a) (z (first a)) (clean f U p) =
      drift R (first a) (z (first a)) (amp f U (first a) p) :=
  drift_remove hR _ _ (raw_top_zero ht hb hz) (amp_cont hR U _ p) _

def cleanCoeff (f : ℕ → ℕ) (U : Fields a R) (x : Coord a (first a)) (p : Labels a f) :=
  diagCoeff (baseTrace f U p) (drift R (first a) x (amp f U (first a) p))

def cleanKernel (f : ℕ → ℕ) (U : Fields a R) (x : Coord a (first a)) :=
  separated (fun p => count a f p * cleanCoeff f U x p) (clean f U) (clean f U)

theorem clean_kernel_analytic (hR : 1 ≤ R) (U : Fields a R) (x : Coord a (first a)) :
    AnalyticOnNhd ℂ (cleanKernel f U x) (disk (4*R)) := by
  intro y hy
  unfold cleanKernel
  apply Finset.analyticAt_sum
  intro p _
  exact (analyticAt_const.mul ((clean_analytic hR U p y.1 hy.1).comp analyticAt_fst)).mul
    ((clean_analytic hR U p y.2 hy.2).comp analyticAt_snd)

theorem clean_pairing (hR : 1 ≤ R) (ht : 0 < t) (hb : D.b = t*R) (hz : active D R t z)
    (U : Fields a R) (prep : PreparedColumn a f R) :
    fittedH f U {first a} (single (first a) (z (first a))) - fittedH f U ∅ 0 =
      pairing R (cleanKernel f U (z (first a))) (first a) (first a) (z (first a)) (z (first a)) := by
  have h := fitted_safe hR U prep
  have g (p : Labels a f) : ContinuousOn (clean f U p) (closedBall 0 R) :=
    (clean_analytic hR U p).continuousOn.mono (closedBall_subset_closedBall (by linarith))
  unfold fittedH
  rw [diag_pairing hR (by norm_num : (0:ℝ) < 99/100) h (amp_cont hR U),diagKernel,cleanKernel,
    pairing_separated hR _ _ _ _ _ _ _ (amp_cont hR U _) (amp_cont hR U _),
    pairing_separated hR _ _ _ _ _ _ _ g g]
  simp_rw [clean_drift hR ht hb hz U]
  rfl

#print axioms raw_top_zero
#print axioms clean_pairing
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
