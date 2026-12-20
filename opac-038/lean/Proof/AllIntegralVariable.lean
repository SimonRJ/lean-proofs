import AllIntegralVariableMinor

/-! Replay the full lower and upper contour estimates with arbitrary tilt. -/
set_option maxHeartbeats 0
open Lean OPAC038
run_elab
  ScaleLift.transport [
    ``OPAC038.BandCopy.OPAC038.Torus.Iterated.Fitted.Outside.free_errors,
    ``OPAC038.BandCopy.OPAC038.Torus.Iterated.Fitted.Outside.free_ratios,
    ``OPAC038.BandCopy.OPAC038.Torus.Iterated.Bands.sharp_rank]
#check OPAC038.Adapt.Torus.Iterated.Fitted.Outside.free_errors
#print axioms OPAC038.Adapt.Torus.Iterated.Fitted.Outside.free_errors
#print axioms OPAC038.Adapt.Torus.Iterated.Fitted.Outside.free_ratios
#print axioms OPAC038.Adapt.Torus.Iterated.Bands.sharp_rank
