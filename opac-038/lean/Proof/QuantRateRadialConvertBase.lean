import QuantRateRadialPrefBase
import QuantRateExteriorDriftBase

/-! The radial Taylor remainder at a deleted label and active power. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Spin Tilt.Growth Coupled
open Stage.ClippedProduct Stage.Volume
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def radialTerm (l : NameAt a) (k : ↥(powers a f)) :=
  let s := fittedSource a f
  (Sweep.cycles f k.val:ℝ) *
    ((exp (-(k.val:ℝ)*p.labelExponent U x l) - exp (-(k.val:ℝ)*p.savedExponent U x l)) *
      p.ratioPref U x k + (k.val:ℝ) * p.radialShift U x l * exp (-(k.val:ℝ)*s.depth l.1)) / s.aligned k

end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
