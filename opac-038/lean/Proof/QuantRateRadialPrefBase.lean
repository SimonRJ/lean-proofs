import QuantRateRestoreBase

/-! The exact radial prefactor in the linear radial variation. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth WindowLaw Spin
open Stage.ClippedProduct Stage.Volume Coupled
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a) (k : ↥(powers a f))

def ratioPref : ℝ :=
  (fittedSource a f).aligned k *
    (Damping.radial (p.physicalRadius U x) (p.physicalAngle U x) k.val +
      Damping.radial (p.savedRadius U x) (0 : T (WindowLaw.rank a.row)) k.val) /
    (2 * ‖p.savedSums U x k.val‖^2)

end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
