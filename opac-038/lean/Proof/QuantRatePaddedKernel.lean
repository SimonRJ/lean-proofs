import QuantRatePaddedTrace
import QuantLogMixed

/-! Scalar coefficients for the first and mixed rectangle increments.
The top correction is made inside the kernel, retaining the true
nonzero padded trace in all logarithmic coefficients. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

variable (w : Widths a f R) (U : Fields a R) (x : Circles a)

def diagKernel (i : Index a) :=
  QuantLog.separated (fun k => QuantLog.count a f k *
    QuantLog.diagCoeff (QuantLog.baseTrace f U k)
      (drift (w.geom U) x i (QuantLog.amp f U i k)))
    (QuantLog.amp f U i) (QuantLog.amp f U i)

def topKernel (z : ℂ × ℂ) := diagKernel w U x (first a) z - z.1*z.2/2

def mixedKernel (I : Finset (Index a)) (i j : Index a) :=
  QuantLog.separated (fun k => QuantLog.count a f k *
    QuantLog.mixedCoeff (traceAt w U x I k)
      (drift (w.geom U) x i (QuantLog.amp f U i k))
      (drift (w.geom U) x j (QuantLog.amp f U j k)))
    (QuantLog.amp f U i) (QuantLog.amp f U j)

theorem diagCoeff_bound (p : PreparedColumn a f R) (i : Index a) (k : QuantLog.Labels a f) :
    ‖QuantLog.diagCoeff (QuantLog.baseTrace f U k)
      (drift (w.geom U) x i (QuantLog.amp f U i k))‖ ≤ 4 := by
  have h := trace_safe w U x p ∅ k
  have j := trace_safe w U x p {i} k
  rw [trace_empty] at h
  rw [trace_single] at j
  exact (QuantLog.diagCoeff_bound (by norm_num : (0:ℝ) < 99/100) h j).trans (by norm_num)

theorem mixedCoeff_bound (p : PreparedColumn a f R) {i j : Index a} {I : Finset (Index a)}
    (hne : i ≠ j) (hi : i ∉ I) (hj : j ∉ I) (k : QuantLog.Labels a f) :
    ‖QuantLog.mixedCoeff (traceAt w U x I k)
      (drift (w.geom U) x i (QuantLog.amp f U i k))
      (drift (w.geom U) x j (QuantLog.amp f U j k))‖ ≤ 4 := by
  have hij : i ∉ insert j I := by simp [hne,hi]
  have b := trace_safe w U x p (insert i I) k
  have c := trace_safe w U x p (insert j I) k
  have d := trace_safe w U x p (insert i (insert j I)) k
  rw [trace_insert _ _ _ hi] at b
  rw [trace_insert _ _ _ hj] at c
  rw [trace_insert _ _ _ hij,trace_insert _ _ _ hj] at d
  exact (QuantLog.mixedCoeff_bound (by norm_num : (0:ℝ) < 99/100)
    (trace_safe w U x p I k) b c d).trans (by norm_num)

theorem topKernel_analytic : AnalyticOnNhd ℂ (topKernel w U x) (QuantSeries.disk (4*R)) := by
  intro z hz
  exact (QuantLog.sep_analytic w.one U (first a) (first a) _ z hz).sub
    ((analyticAt_fst.mul analyticAt_snd).div analyticAt_const (by norm_num : (2:ℂ) ≠ 0))

#print axioms diagCoeff_bound
#print axioms mixedCoeff_bound
#print axioms topKernel_analytic
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
