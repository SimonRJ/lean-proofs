import QuantRateReflectDisk

/-! Joint continuity of the unpaired kernels, including the collision
diagonal. Two applications of the bounded divided-difference estimate
give a uniform change bound in each variable. -/
noncomputable section
open MeasureTheory Finset Metric Filter Topology
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled TransportFix
variable {a : Sample} {R : ℝ} {f : ℕ → ℕ}

theorem logDisk_symm (f : ℕ → ℕ) (U : Fields a R) (i : Index a) (x y : ℂ) :
    logDisk f U i (x,y) = logDisk f U i (y,x) :=
  missingLog_symm f U i x y

theorem rawInteraction_symm (f : ℕ → ℕ) (U : Fields a R) (i j : Index a)
    (ne : i ≠ j) (x y : ℂ) :
    rawInteraction f U i j (x,y) = rawInteraction f U j i (y,x) := by
  rcases lt_or_gt_of_ne ne with h|h
  · simp only [rawInteraction,FiniteSource.oriented,if_pos h,if_neg (not_lt_of_ge h.le)]
  · simp only [rawInteraction,FiniteSource.oriented,if_pos h,if_neg (not_lt_of_ge h.le)]

theorem rawInteraction_continuousOn (hR : 10^6 ≤ R) (U : Fields a R)
    (i j : Index a) (ne : i ≠ j) (d : (fittedSource a f).Domain (1000*R)) :
    ContinuousOn (rawInteraction f U i j) (QuantSeries.disk (4*R)) := by
  intro z hz
  have hx : AnalyticAt ℂ (fun w : ℂ × ℂ => FiniteSource.node U.u i w.1) z :=
    (transformed_analytic hR U i hz.1).comp' analyticAt_fst
  have hy : AnalyticAt ℂ (fun w : ℂ × ℂ => FiniteSource.node U.u j w.2) z :=
    (transformed_analytic hR U j hz.2).comp' analyticAt_snd
  exact (d.analytic_oriented ne hx hy
    ((transformed_bound hR U i hz.1).trans (by linarith))
    ((transformed_bound hR U j hz.2).trans (by linarith))).continuousAt.continuousWithinAt

theorem dd_change (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a)
    {x y z : ℂ} (hx : ‖x‖ ≤ 4*R) (hy : ‖y‖ ≤ 4*R) (hz : ‖z‖ ≤ 4*R) :
    ‖dd (Coupled.ext (U.u i)) x z - dd (Coupled.ext (U.u i)) y z‖ ≤ ‖x-y‖ := by
  let g := Coupled.ext (U.u i)
  have big : 4*R < 16*R := by linarith
  have nn : 0 ≤ 4*R := by linarith
  have e (w : ℂ) (hw : ‖w‖ ≤ 16*R) : ‖dd g w z‖ ≤ 1 :=
    (dd_disk big nn (U.holo i) (fun t _ =>
      (Coupled.ext_norm _ t).trans ((norm_le_pi_norm U.u i).trans U.bound)) hz hw).trans
        (by rw [div_le_iff₀ (sub_pos.mpr big)]; linarith)
  have t := dd_disk big nn (dd_holo (U.holo i) (hz.trans_lt big)) e hy (hx.trans big.le)
  rw [← TransportFix.recover (fun w => dd g w z) x y,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (t.trans (by rw [div_le_iff₀ (sub_pos.mpr big)]; linarith))

theorem dd_joint (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a) :
    ContinuousOn (fun p : ℂ × ℂ => dd (Coupled.ext (U.u i)) p.1 p.2)
      (QuantSeries.disk (4*R)) := by
  let g := Coupled.ext (U.u i)
  intro z hz
  have hx := mem_closedBall_zero_iff.mp hz.1
  have hy := mem_closedBall_zero_iff.mp hz.2
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  have tends : Tendsto (fun p : ℂ × ℂ => ‖p.1-z.1‖ + ‖p.2-z.2‖)
      (𝓝[QuantSeries.disk (4*R)] z) (𝓝 0) := by
    have c : Continuous (fun p : ℂ × ℂ => ‖p.1-z.1‖ + ‖p.2-z.2‖) := by fun_prop
    simpa using (c.tendsto z).mono_left
      (nhdsWithin_le_nhds (s:=QuantSeries.disk (4*R)))
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ tends
  · filter_upwards [self_mem_nhdsWithin] with p hp
    have px := mem_closedBall_zero_iff.mp hp.1
    have py := mem_closedBall_zero_iff.mp hp.2
    refine (norm_sub_le_norm_sub_add_norm_sub _ (dd g z.1 p.2) _).trans
      (add_le_add (dd_change hR U i px hx py) ?_)
    rw [dd_symm g z.1 p.2,dd_symm g z.1 z.2]
    exact dd_change hR U i py hy hx

theorem logDisk_continuousOn (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a)
    (d : (fittedSource a f).Domain (1000*R)) :
    ContinuousOn (logDisk f U i) (QuantSeries.disk (4*R)) := by
  intro p hp
  have hx := mem_closedBall_zero_iff.mp hp.1
  have hy := mem_closedBall_zero_iff.mp hp.2
  let s := fittedSource a f
  let t := fun z : ℂ × ℂ =>
    (s.width i:ℂ)*(FiniteSource.node U.u i z.1 - FiniteSource.node U.u i z.2)/2
  have dt : AnalyticAt ℂ t p := by
    unfold t
    simp only [div_eq_mul_inv]
    exact ((analyticAt_const (v:=(s.width i:ℂ))).mul
      (((transformed_analytic hR U i hp.1).comp' analyticAt_fst).sub
      ((transformed_analytic hR U i hp.2).comp' analyticAt_snd))).mul
        (analyticAt_const (v:=(2:ℂ)⁻¹))
  have lt : ‖t p‖ < 1/100 := by
    have h (z : ℂ) (hz : ‖z‖ ≤ 4*R) : ‖(2:ℂ)*FiniteSource.node U.u i z‖ ≤ 40*(1000*R) := by
      rw [norm_mul,Complex.norm_ofNat]
      linarith only [transformed_bound hR U i (mem_closedBall_zero_iff.mpr hz),hR]
    have q := d.sine_small i (h _ hx) (h _ hy)
    rw [show ((fittedSource a f).width i:ℂ) * (2*FiniteSource.node U.u i p.1 -
      2*FiniteSource.node U.u i p.2)/2 = 2*t p by unfold t s; ring,norm_mul,Complex.norm_ofNat] at q
    linarith
  have sl : 1 + dd (Coupled.ext (U.u i)) p.1 p.2 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one ((dd_short hR U i hx hy).trans_lt (by norm_num))
  have v : ContinuousWithinAt (fun _ : ℂ × ℂ => (1:ℂ)) (QuantSeries.disk (4*R)) p :=
    continuousWithinAt_const
  have c := v.add (dd_joint hR U i p hp)
  exact (c.clog sl).add ((sine_analytic lt).comp' dt).continuousAt.continuousWithinAt

#print axioms logDisk_continuousOn
#print axioms rawInteraction_continuousOn
end OPAC038.Torus.Iterated.Fitted.Outside

