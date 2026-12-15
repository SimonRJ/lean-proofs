import QuantRateCurvature
import QuantRateCrossLinear

/-! The empirical pairing has zero contribution from the linear term.
The representation is for the original log, including diagonal entries. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric Filter Topology
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
open OPAC038.TransportFix
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R C : ℝ}

theorem later_curvature_represented (R C : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
      ∀ (s : Solution a f R) (i : Fin a.tail.length) (c : ℂ),
      ‖s.v i.succ‖^2 ≤ C*step a.M → ‖c‖^2 ≤ C*step a.M →
      (∀ z : ℂ, ‖z‖ ≤ 16*R+1 →
        ‖(fittedSource a f).gradient (laws a R) s.v i.succ z - c*z^3‖ ≤ C*step a.M) →
      ∀ x : Coord a i.succ, Empirical.Represented R (curvatureCost R C * step a.M)
        i.succ i.succ x x (QuantSeries.pairing R (logDisk f s.U i.succ) i.succ i.succ x x) := by
  obtain ⟨m,H⟩ := later_curvature_rate R C hR
  obtain ⟨n,D⟩ := fitted_domain (1000*R) (by linarith)
  refine ⟨m+n,?_⟩
  intro b hm g hg reg s i c hv hc cubic x
  have d := D b (by omega) (Bands.sharp_rank b) g hg reg
  refine missing_linear_represented hR s.U i.succ d c ?_ x
  intro z hz
  have h := H b (by omega) g s i c hv hc cubic z.1 z.2
    (mem_closedBall_zero_iff.mp hz.1) (mem_closedBall_zero_iff.mp hz.2)
  exact h.trans (le_mul_of_one_le_left ((norm_nonneg _).trans h) (by norm_num))

#print axioms later_curvature_represented
end OPAC038.Torus.Iterated.Fitted.Outside
