import QuantSavedFluct

/-! The rectangular Cauchy sums apply without a trace-zero assumption
on the retained list. Real zero padding is performed before centring. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

namespace Saved
open PhaseSum
variable (g : Geometry a) (x : Circles a)

def paired (K : ℝ) (i j : Index a) (v : ℂ) : Prop :=
  ∃ F : ℂ × ℂ → ℂ, QuantSeries.Disk g.L (4*K) F ∧
    v = QuantSeries.bilinear g.L F (list g x i) (list g x j)

theorem moments (i : Index a) :
    let A := KernelPair.fluct (Compact.Powers.gaussian (a.fittedPlan.ks.get i) (3*g.L)) g.L
      (list g x i)
    Summable (KernelPair.mass g.L A) ∧
      KernelPair.Y g.L A = Real.sqrt (g.records x i).fluct := by
  have n : 1 ≤ a.fittedPlan.ks.get i := (show 1 ≤ 16 by decide).trans
    (a.all_large (List.get_mem _ _))
  have b := Empirical.fluct_norm n (by linarith only [g.large] : 1 ≤ g.L) (list g x i)
  rw [← records_fluct]
  refine ⟨b.1,b.2.trans ?_⟩
  congr 1
  unfold fluct statistic PhaseSum.envelope
  ring

theorem paired_bound {i j : Index a} {K : ℝ} {v : ℂ} (h : paired g x K i j v) :
    ‖v‖ ≤ K * (Real.sqrt (g.records x i).fluct * Real.sqrt (g.records x j).fluct) := by
  have L : 1 ≤ g.L := by linarith only [g.large]
  obtain ⟨F,d,rfl⟩ := h
  have z : (0:ℂ) ∈ Metric.closedBall 0 (4*g.L) := Metric.mem_closedBall_self (by linarith)
  have k : 0 ≤ 4*K := (norm_nonneg _).trans (d.bound (0,0) ⟨z,z⟩)
  have n (i : Index a) : 1 ≤ a.fittedPlan.ks.get i := (show 1 ≤ 16 by decide).trans
    (a.all_large (List.get_mem _ _))
  obtain ⟨c,hc,hF⟩ := d.series (by linarith)
  have b := QuantSeries.bilinear_sum L k (n i) (n j) hF hc (list g x i) (list g x j)
  obtain ⟨sa,ea⟩ := moments g x i
  obtain ⟨sb,eb⟩ := moments g x j
  have m := (KernelPair.bound (by linarith : 0 < g.L) k rfl rfl sa sb (c:=c)
    (fun p q _ _ => hc p q)).2
  rw [ea,eb,b.tsum_eq,show 4*K/4 = K by ring] at m
  exact m

/-- Local input on the actual finite list, at a fixed exterior point.
The top trace and its square have already been subtracted from H. -/
structure Kernels (b : ℝ) (H : Finset (Index a) → ℂ) where
  diagonal : ∀ i, paired g x b i i (H {i} - H ∅)
  K : ℝ
  nn : 0 ≤ K
  rate : ((blocks a:ℝ) - 1) * K/2 ≤ b
  mixed : ∀ i j I, i ≠ j → i ∉ I → j ∉ I →
    paired g x K i j (Rectangle.inc H i (insert j I) - Rectangle.inc H i I)

variable {g x} {H : Finset (Index a) → ℂ} {b : ℝ}
theorem Kernels.slices (d : Kernels g x b H) :
    (∀ i, ‖H {i} - H ∅‖ ≤ b * (g.records x i).fluct) ∧
    ‖H univ - H ∅ - ∑ i, (H {i} - H ∅)‖ ≤ b * g.fluctTotal x := by
  constructor
  · intro i
    have h := paired_bound g x (d.diagonal i)
    rwa [Real.mul_self_sqrt (g.records x i).fluct_nn] at h
  · have h := Rectangle.residual H (fun i => Real.sqrt (g.records x i).fluct) d.K d.nn
      (fun i j I e hi hj => paired_bound g x (d.mixed i j I e hi hj)) univ
    simp only [card_univ,Fintype.card_fin,Real.sq_sqrt (g.records x _).fluct_nn] at h
    exact h.trans (mul_le_mul_of_nonneg_right d.rate (g.all_fluct x))

#print axioms moments
#print axioms paired_bound
#print axioms Kernels.slices
end Saved
end OPAC038.Torus.Iterated.Fitted.Outside

