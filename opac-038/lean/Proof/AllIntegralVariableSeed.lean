import AllIntegralVariableCode
import AllFlexMoment

/-! Extend the integer row witnesses to any permitted tilt schedule. -/
set_option maxHeartbeats 0
open Lean OPAC038
run_elab
  ScaleLift.transport [
    ``BandCopy.OPAC038.Tilt.Layout.build,
    ``BandCopy.OPAC038.Tilt.Growth.recipe,
    ``BandCopy.OPAC038.Shift.Sample.row,
    ``BandCopy.OPAC038.Shift.Sample.fit,
    ``BandCopy.OPAC038.Torus.Iterated.Fitted.Outside.IdealAbel.X]

#check @OPAC038.Adapt.Shift.Sample.mk
#check @OPAC038.Adapt.Shift.Sample.S
#check @OPAC038.Adapt.Torus.Iterated.Fitted.Outside.IdealAbel.X
#print axioms OPAC038.Adapt.Tilt.Layout.build
#print axioms OPAC038.Adapt.Tilt.Growth.recipe
