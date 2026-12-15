import QuantRatePaddedBase

/-! Every partial replacement of the empirical blocks keeps the real
part of each normalized fitted trace at least 99/100. The lists may
have repeated entries, and their first moments may be nonzero. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

variable (w : Widths a f R) (U : Fields a R) (x : Circles a)

def empirical (i : Index a) (p : QuantLog.Labels a f) :=
  ((∑ v, (fittedNode f U i ((w.geom U).savedEntry x i v))^p.val) -
    (fittedSource a f).weight p i) / ((fittedSource a f).aligned p : ℂ)

theorem drift_amp (i : Index a) (p : QuantLog.Labels a f) :
    drift (w.geom U) x i (QuantLog.amp f U i p) =
      empirical w U x i p - QuantLog.expected f U i p := by
  have ne : (a.fittedPlan.ks.get i:ℂ) ≠ 0 := by exact_mod_cast (fitted_size_pos a i).ne'
  rw [drift]
  congr 1
  · unfold QuantLog.amp empirical
    rw [← sum_div,← physical_block_identity p U i ((w.geom U).savedEntry x i),
      mul_div_cancel_left₀ _ ne]
  · unfold QuantLog.amp QuantLog.expected
    rw [integral_div,mul_div_cancel₀ _ ne]
    rfl

theorem trace_mask (I : Finset (Index a)) (p : QuantLog.Labels a f) :
    traceAt w U x I p =
      1 + ∑ i, if i ∈ I then empirical w U x i p else QuantLog.expected f U i p := by
  have he : QuantLog.baseTrace f U p = 1 + ∑ i, QuantLog.expected f U i p := rfl
  have e : (univ.filter (fun i : Index a => i ∈ I)) = I := by ext; simp
  unfold traceAt
  rw [he,add_assoc]
  congr 1
  conv_lhs =>
    arg 2
    rw [← e,sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [drift_amp]
  split <;> ring

theorem trace_all (p : QuantLog.Labels a f) :
    traceAt w U x univ p =
      (∑ i, ∑ j, (fittedNode f U i ((w.geom U).savedEntry x i j))^p.val) /
        ((fittedSource a f).aligned p : ℂ) := by
  have ne : ((fittedSource a f).aligned p : ℂ) ≠ 0 := by
    exact_mod_cast (physical_aligned_pos p).ne'
  simp only [trace_mask,mem_univ,if_true,empirical,← sum_div,sum_sub_distrib,
    fitted_weight_sum,sub_div,div_self ne,add_sub_cancel]

theorem trace_cost (I : Finset (Index a)) (p : QuantLog.Labels a f) :
    ‖traceAt w U x I p - 1‖ ≤ ∑ i, (fittedSource a f).traceCost R p i := by
  rw [trace_mask,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  split
  · exact physical_block_cost p U i _ ((w.geom U).saved_bound x i)
  · haveI := prob a w.one i
    have b := (support a w.one i).mono (fun y hy => entry_trace_cost p U i hy)
    simpa only [QuantLog.expected,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=laws a R i)
        (f:=fun y => (fittedSource a f).A p i (FiniteSource.node U.u i y)) b

theorem trace_safe (p : PreparedColumn a f R) (I : Finset (Index a)) (k : QuantLog.Labels a f) :
    99/100 ≤ (traceAt w U x I k).re := by
  have h := (Complex.abs_re_le_norm _).trans ((trace_cost w U x I k).trans (p.cost k))
  rw [Complex.sub_re,Complex.one_re] at h
  linarith only [(abs_le.mp h).1]

theorem trace_insert {I : Finset (Index a)} {i : Index a} (hi : i ∉ I) (k : QuantLog.Labels a f) :
    traceAt w U x (insert i I) k = traceAt w U x I k +
      drift (w.geom U) x i (QuantLog.amp f U i k) := by
  unfold traceAt
  rw [sum_insert hi]
  ring

theorem trace_single (i : Index a) (k : QuantLog.Labels a f) :
    traceAt w U x {i} k = QuantLog.baseTrace f U k +
      drift (w.geom U) x i (QuantLog.amp f U i k) := by simp [traceAt]

theorem trace_empty (k : QuantLog.Labels a f) :
    traceAt w U x ∅ k = QuantLog.baseTrace f U k := by simp [traceAt]

#print axioms drift_amp
#print axioms trace_all
#print axioms trace_safe
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
