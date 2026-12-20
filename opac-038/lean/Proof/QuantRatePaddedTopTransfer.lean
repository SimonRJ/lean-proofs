import QuantRatePaddedTopBound
import QuantRatePaddedKernel
import QuantRateField

/-! Transfer the high-band coefficient estimate to the actual padded
top kernel at the same solution as the displacement estimate. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

theorem topKernel_from_high (R : ℝ) (hR : 10^6 ≤ R)
    (high : ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (w : Widths a f R) (U : Fields a R) (x : Circles a) (p : ↥(powers a f)),
      standard a.M < p.val →
      ‖QuantLog.diagCoeff (QuantLog.baseTrace f U p)
        (drift (w.geom U) x (first a) (QuantLog.amp f U (first a) p)) + 1/2‖ ≤
        100*step a.M^2) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (w : Widths a f R) (s : Solution a f R) (x : Circles a), ∀ z ∈ QuantSeries.disk (4*R),
        ‖topKernel w s.U x z‖ ≤ C * step a.M^2 := by
  have hr : 1 ≤ R := by linarith
  obtain ⟨C,hc,m₀,H₀⟩ := top_displacement_rate R hR
  obtain ⟨m₁,H₁⟩ := QuantLog.phase_step_sq (40*R) (by linarith)
  obtain ⟨m₂,H₂⟩ := TopKernel.high_near_rate
  obtain ⟨m₃,H₃⟩ := prepared_uniform R hR
  obtain ⟨m₄,H₄⟩ := high
  refine ⟨419 * (40*R+C)^2, by positivity, m₀+m₁+m₂+m₃+m₄,?_⟩
  intro a am bd f hf reg w s x z hz
  have p := H₃ a (by omega) bd f hf reg
  let D := fun k => QuantLog.diagCoeff (QuantLog.baseTrace f s.U k)
    (drift (w.geom s.U) x (first a) (QuantLog.amp f s.U (first a) k))
  exact padded_top_bound hf reg hr hc s.U D (H₀ a (by omega) f hf reg s).2
    (H₁ a (by omega) f hf reg) (H₂ a (by omega) f hf reg)
    (diagCoeff_bound w s.U x p (first a)) (H₄ a (by omega) bd f hf reg w s.U x) z hz

#print axioms topKernel_from_high
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog

