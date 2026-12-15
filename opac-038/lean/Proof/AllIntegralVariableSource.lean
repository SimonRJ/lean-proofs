import AllIntegralVariablePrefix

/-! The variable-scale source and cutoff. -/
set_option maxHeartbeats 0
open Lean OPAC038
run_elab
  ScaleLift.transport [
    ``OPAC038.BandCopy.OPAC038.Torus.Iterated.Fitted.Outside.gap_cutoff,
    ``OPAC038.BandCopy.OPAC038.Torus.Iterated.Fitted.Outside.fittedSource]

#check @OPAC038.Adapt.TailTest.index_le
#check @OPAC038.Adapt.Shift.Sample.large
#check @OPAC038.Adapt.Torus.Iterated.Fitted.Outside.fittedSource
#print axioms OPAC038.Adapt.Torus.Iterated.Fitted.Outside.gap_cutoff
