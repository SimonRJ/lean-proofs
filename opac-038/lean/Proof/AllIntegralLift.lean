import AllIntegralLiftBase
import AllIntegralErrors

/-! Two-integral estimates free of any upper bound on f 1.
The preceding code generates new declarations. No modified claim
can be used until checked against its displayed type. -/
set_option maxHeartbeats 0

open Lean
run_elab
  OPAC038.ContourLift.transport [
    ``OPAC038.Torus.Iterated.Fitted.Outside.small_ratios,
    ``OPAC038.Torus.Iterated.Fitted.Outside.small_errors,
    ``OPAC038.Torus.Iterated.Fitted.Outside.actual_errors]

noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}


open Character Reflection EqualBlock

theorem free_ratios (ε : ℝ) (hε : 0 < ε) :
    ∃ m q : ℕ, ∀ a : Sample, m ≤ a.M → q ≤ a.u → ∀ f, Profile a.n f →
      Sweep.Admissible (index a.u) a.M f →
        Limit.Ratios (A a.n a.row f) (B a.n a.row f) ((rank a.row:ℝ)^2) (ε*√(a.n:ℝ)) :=
  _root_.OPAC038.Uncut.OPAC038.Torus.Iterated.Fitted.Outside.small_ratios ε hε

theorem free_errors (ε : ℝ) (hε : 0 < ε) :
    ∃ m q : ℕ, ∀ a : Sample, m ≤ a.M → q ≤ a.u → ∀ f, Profile a.n f →
      Sweep.Admissible (index a.u) a.M f → ∃ X : ℝ, 0 < X ∧
        |(A a.n a.row f:ℝ) - X| ≤ ε*X ∧
        |(B a.n a.row f:ℝ) - (rank a.row:ℝ)^2*(A a.n a.row f:ℝ)| ≤
          ε*√(a.n:ℝ)*X :=
  _root_.OPAC038.Uncut.OPAC038.Torus.Iterated.Fitted.Outside.small_errors ε hε

theorem free_actual_errors {η : ℝ} (hp : 0 < η) (hη : η ≤ 1/2000) :
    ∃ m q : ℕ, ∀ a : Sample, m ≤ a.M → q ≤ a.u → ∀ f, Profile a.n f →
      Sweep.Admissible (index a.u) a.M f →
      ∀ (p : PreparedColumn a f (10^15)) (s : Solution a f (10^15)),
        ∃ pieces : Pieces a, let X := contourMass p s pieces
        0 < X ∧ |(A a.n a.row f:ℝ) - X| ≤ 31*η*X ∧
        |(B a.n a.row f:ℝ) - (rank a.row:ℝ)^2*(A a.n a.row f:ℝ)| ≤
          10*η*√(a.n:ℝ)*X :=
  _root_.OPAC038.Uncut.OPAC038.Torus.Iterated.Fitted.Outside.actual_errors hp hη

#print axioms free_ratios
#print axioms free_errors
#print axioms free_actual_errors
end OPAC038.Torus.Iterated.Fitted.Outside
