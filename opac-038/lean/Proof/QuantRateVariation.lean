import QuantRateNonPower

/-! The full complex first variation vanishes block by block on the
active set. The constant offsets disappear by mass balance. Outside the
top the slopes vanish, and at the top both raw means are zero. -/
noncomputable section
open MeasureTheory Finset Metric
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Compact.Powers Compact.Slice Outside.FittedReference
variable {a : Sample} {R : ℝ}

theorem drift_congr (hR : 1 ≤ R) (i : Block a) (x : Coord a i)
    {F G : ℂ → ℂ} (e : ∀ y, ‖y‖ ≤ R → F y = G y) :
    drift R i x F = drift R i x G := by
  unfold drift
  apply sum_congr rfl
  intro k _
  apply integral_congr_ae
  filter_upwards [support_real (full i x).n hR] with z hz
  unfold delta
  apply congrArg₂ (· - ·)
  · apply e
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact clip_limit (by linarith only [hR]) _
  · apply e
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hz.1

theorem drift_const (R : ℝ) (i : Block a) (x : Coord a i) (c : ℂ) :
    drift R i x (fun _ => c) = 0 := by simp [drift,delta]

theorem drift_sub (hR : 1 ≤ R) (i : Block a) (x : Coord a i) {F G : ℂ → ℂ}
    (hf : ContinuousOn F (closedBall 0 R)) (hg : ContinuousOn G (closedBall 0 R)) :
    drift R i x (fun y => F y - G y) = drift R i x F - drift R i x G := by
  rw [drift_eq hR _ _ (hf.sub hg),drift_eq hR _ _ hf,drift_eq hR _ _ hg,sum_sub_distrib]
  have hi : Integrable F (laws a R i) := ref_int hR (width_pos a i) hf
  have hj : Integrable G (laws a R i) := ref_int hR (width_pos a i) hg
  rw [integral_sub hi hj]
  ring

end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog

namespace OPAC038.Torus.Iterated.Fitted.Outside.Solution
open Shift Spin Coupled FittedReference
open Spin.QuantLog (drift drift_congr drift_sub drift_const)
variable {a : Sample} {f : ℕ → ℕ} {R t : ℝ} {D : Angles a} {z : Product a}

theorem affine_zero (s : Solution a f R) (hR : 1 ≤ R)
    (ht : 0 < t) (hb : D.b = t*R) (hz : active D R t z) (i : Index a) :
    drift R i (z i) (fun x => s.offset i + s.slope i * x) = 0 := by
  by_cases hi : i = first a
  · subst i
    have e := QuantLog.drift_remove hR (first a) (z (first a))
      (QuantLog.raw_top_zero ht hb hz) (F:=fun _ => s.offset (first a))
      continuousOn_const (-s.slope (first a))
    simpa only [neg_mul,sub_neg_eq_add,drift_const] using e
  simp only [s.later i hi,zero_mul,add_zero,drift_const]

theorem first_variation (s : Solution a f R) (hR : 1 ≤ R)
    (ht : 0 < t) (hb : D.b = t*R) (hz : active D R t z) :
    ∑ i, ((fittedSource a f).size i : ℂ) *
      drift R i (z i) (fun x => -(FiniteSource.node s.v i x)^2/2 +
        (fittedSource a f).gradient (laws a R) s.v i (FiniteSource.node s.v i x) +
        x^2/2 + 2*Coupled.J (laws a R i) (Coupled.ext (s.v i)) x) = 0 := by
  apply sum_eq_zero
  intro i _
  unfold FiniteSource.node
  rw [drift_congr hR i (z i) (G:=fun x => s.offset i + s.slope i * x)
      (fun x hx => s.affine i x (by linarith only [hR,hx])),
    s.affine_zero hR ht hb hz,mul_zero]

def unshiftedPower (s : Solution a f R) (i : Index a) (x : ℂ) :=
  let b := fittedSource a f
  ∑ p, b.num p i (FiniteSource.node s.v i x) / b.P (laws a R) s.v p

theorem unshiftedPower_cont (s : Solution a f R) (hR : 1 ≤ R) (i : Index a) :
    ContinuousOn (s.unshiftedPower i) (closedBall 0 R) := by
  have hn : ContinuousOn (FiniteSource.node s.v i) (closedBall 0 R) :=
    continuousOn_id.add ((Coupled.ext_cont (s.v i)).mono (closedBall_subset_closedBall
      (by linarith)))
  unfold unshiftedPower
  simp only [FiniteSource.num]
  exact continuousOn_finset_sum _ fun p _ =>
    ((continuousOn_const.mul (((fittedSource a f).continuous_A p i).comp_continuousOn hn)).div_const
      _).div_const _

theorem nonPower_eq (s : Solution a f R) (i : Index a) (x : ℂ) (hx : ‖x‖ ≤ 16*R) :
    s.nonPower i x = s.offset i + s.slope i*x - s.unshiftedPower i x := by
  rw [← s.affine i x hx]
  simp only [nonPower,unshiftedPower,FiniteSource.gradient,FiniteSource.node]
  ring

theorem nonPower_cont (s : Solution a f R) (hR : 1 ≤ R) (i : Index a) :
    ContinuousOn (s.nonPower i) (closedBall 0 R) := by
  have a : ContinuousOn (fun x => s.offset i + s.slope i*x) (closedBall (0:ℂ) R) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  refine (a.sub (s.unshiftedPower_cont hR i)).congr ?_
  intro x hx
  exact s.nonPower_eq i x (by linarith only [hR,mem_closedBall_zero_iff.mp hx])

theorem first_variation_block (s : Solution a f R) (w : Widths a f R)
    (ht : 0 < t) (hb : D.b = t*R) (hz : active D R t z) (i : Index a) :
    drift R i (z i) (QuantLog.powerGradient f s.U i) + drift R i (z i) (s.nonPower i) = 0 := by
  have a : ContinuousOn (fun x => s.offset i + s.slope i*x) (closedBall (0:ℂ) R) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have e : drift R i (z i) (s.nonPower i) =
      drift R i (z i) (fun x => s.offset i + s.slope i*x - s.unshiftedPower i x) :=
    drift_congr w.one i (z i) (fun x hx => s.nonPower_eq i x (by linarith only [hx,w.one]))
  have h : drift R i (z i) (QuantLog.powerGradient f s.U i) =
      drift R i (z i) (s.unshiftedPower i) := QuantLog.shift_drift s w i (z i)
  rw [h,e,drift_sub w.one i (z i) a (s.unshiftedPower_cont w.one i),
    s.affine_zero w.one ht hb hz]
  ring

theorem first_variation_split (s : Solution a f R) (w : Widths a f R)
    (ht : 0 < t) (hb : D.b = t*R) (hz : active D R t z) :
    QuantLog.firstVariation f s.U univ z +
      ∑ i, ((fittedSource a f).size i : ℂ) * drift R i (z i) (s.nonPower i) = 0 := by
  rw [QuantLog.firstVariation,← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  rw [← mul_add,s.first_variation_block w ht hb hz,mul_zero]

#print axioms first_variation
#print axioms nonPower_cont
#print axioms first_variation_split
end OPAC038.Torus.Iterated.Fitted.Outside.Solution
