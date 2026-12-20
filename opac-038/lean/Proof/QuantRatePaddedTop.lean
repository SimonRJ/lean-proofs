import QuantRatePaddedTopTransfer
import QuantRatePaddedCoeff

/-! Uniform bound on the corrected top kernel for every padded list. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

theorem topKernel_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (w : Widths a f R) (s : Solution a f R) (x : Circles a), ∀ z ∈ QuantSeries.disk (4*R),
        ‖topKernel w s.U x z‖ ≤ C * step a.M^2 :=
  topKernel_from_high R hR (diagCoeff_high R hR)

#print axioms topKernel_uniform
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog

