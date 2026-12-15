import QuantRatePaddedBase
import QuantRateCrossLinear
import QuantMixedOriented

/-! Direct quantitative pairings on all padded lists. The restored
trace coordinate is not constrained, so no identity for the first
power sum enters this estimate. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

section General
variable (g : Geometry a) (x : Circles a) {K : ℝ} {F : ℂ × ℂ → ℂ}

theorem pairing_collision_bound (d : QuantSeries.CollisionDisk g.L (4*K) F) (i j : Index a) :
    ‖pairing g x F i j‖ ≤ K * (Real.sqrt (g.records x i).fluct * Real.sqrt (g.records x j).fluct) := by
  have L : 1 ≤ g.L := by linarith only [g.large]
  have z : (0:ℂ) ∈ Metric.closedBall 0 (4*g.L) := Metric.mem_closedBall_self (by linarith)
  have k : 0 ≤ 4*K := (norm_nonneg _).trans (d.bound (0,0) ⟨z,z⟩)
  obtain ⟨c,hc,hF⟩ := d.series (by linarith)
  have b := QuantSeries.bilinear_sum L k (size_pos i) (size_pos j) hF hc
    (Saved.list g x i) (Saved.list g x j)
  obtain ⟨sa,ea⟩ := Saved.moments g x i
  obtain ⟨sb,eb⟩ := Saved.moments g x j
  have m := (KernelPair.bound (by linarith : 0 < g.L) k rfl rfl sa sb (c:=c)
    (fun p q _ _ => hc p q)).2
  rw [ea,eb,b.tsum_eq,show 4*K/4 = K by ring] at m
  exact m

theorem pairing_bound (d : QuantSeries.Disk g.L (4*K) F) (i j : Index a) :
    ‖pairing g x F i j‖ ≤ K * (Real.sqrt (g.records x i).fluct * Real.sqrt (g.records x j).fluct) := by
  refine pairing_collision_bound g x ⟨?_,?_,?_,d.bound⟩ i j
  · intro z y hz hy
    exact (d.analytic (z,y) ⟨mem_closedBall_zero_iff.mpr hz,mem_closedBall_zero_iff.mpr hy⟩).curry_left
  · intro z y hz hy
    exact (d.analytic (z,y) ⟨mem_closedBall_zero_iff.mpr hz,mem_closedBall_zero_iff.mpr hy⟩).curry_right
  · intro z hz hy _
    exact d.analytic z ⟨mem_closedBall_zero_iff.mpr hz,mem_closedBall_zero_iff.mpr hy⟩

theorem pairing_remove (u v : ℂ → ℂ) (i j : Index a) :
    pairing g x (QuantSeries.removeAxes F u v) i j = pairing g x F i j := by
  unfold pairing QuantSeries.bilinear
  refine sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => ?_))
  apply integral_congr_ae
  filter_upwards with z
  simp only [KernelPair.sample,KernelPair.contrast,QuantSeries.removeAxes]
  ring

theorem pairing_mixed (f : ℕ → ℕ) (U : Fields a R) (i j : Index a) :
    pairing g x (rawInteraction f U i j) i j = pairing g x (pairInteraction f U i j) i j := by
  unfold pairing QuantSeries.bilinear
  refine sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => ?_))
  apply integral_congr_ae
  filter_upwards with z
  simp only [KernelPair.sample,KernelPair.contrast,pairInteraction,rawInteraction,FiniteSource.mixedPair]
  ring
end General

theorem padded_linear_bound {K : ℝ} (w : Widths a f R) (U : Fields a R) (x : Circles a)
    (i : Index a) (d : (fittedSource a f).Domain (1000*R)) (c : ℂ)
    (h : ∀ z ∈ QuantSeries.disk (4*R), ‖logDisk f U i z - c*(z.1 + z.2)‖ ≤ 4*K) :
    let g := w.geom U
    ‖pairing g x (logDisk f U i) i i‖ ≤ K * (g.records x i).fluct := by
  intro g
  let u := fun z : ℂ => c*z
  have hc (z : ℂ) : AnalyticAt ℂ u z := (analyticAt_const (v:=c)).mul analyticAt_id
  have e : QuantSeries.CollisionDisk g.L (4*K) (QuantSeries.removeAxes (logDisk f U i) u u) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro z y hz hy
      exact (log_analytic_left w.large U i d hz hy).sub ((hc z).add (analyticAt_const (v:=u y)))
    · intro z y hz hy
      exact (log_analytic_right w.large U i d hz hy).sub ((analyticAt_const (v:=u z)).add (hc y))
    · intro p hp hq ne
      exact (log_analytic_off w.large U i d hp hq ne).sub
        (((hc p.1).comp' analyticAt_fst).add ((hc p.2).comp' analyticAt_snd))
    · intro z hz
      rw [QuantSeries.removeAxes,show u z.1 + u z.2 = c*(z.1+z.2) by rw [mul_add]]
      exact h z hz
  have b := pairing_collision_bound g x e i i
  rw [pairing_remove,Real.mul_self_sqrt (g.records x i).fluct_nn] at b
  exact b

#print axioms pairing_collision_bound
#print axioms pairing_bound
#print axioms pairing_mixed
#print axioms padded_linear_bound
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
