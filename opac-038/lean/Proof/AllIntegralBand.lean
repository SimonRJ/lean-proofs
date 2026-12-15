import AllIntegralBandBase
import AllIntegralFree

/-! Specialise the individual-column integral estimates and the integer
row construction to the arithmetic hypotheses of a degree window. -/
set_option maxHeartbeats 0
open Lean
run_elab
  OPAC038.BandLift.transport [
    ``OPAC038.Torus.Iterated.Fitted.Outside.accepted_ratios,
    ``OPAC038.Torus.Iterated.Fitted.Outside.accepted_errors,
    ``OPAC038.Tilt.Layout.build,
    ``OPAC038.Tilt.Growth.recipe]

#check @OPAC038.BandCopy.OPAC038.Shift.Sample.mk
#check @OPAC038.BandCopy.OPAC038.Torus.Iterated.Fitted.Outside.accepted_errors
#print axioms OPAC038.BandCopy.OPAC038.Torus.Iterated.Fitted.Outside.accepted_ratios
#print axioms OPAC038.BandCopy.OPAC038.Torus.Iterated.Fitted.Outside.accepted_errors
#print axioms OPAC038.BandCopy.OPAC038.Tilt.Layout.build
#print axioms OPAC038.BandCopy.OPAC038.Tilt.Growth.recipe
