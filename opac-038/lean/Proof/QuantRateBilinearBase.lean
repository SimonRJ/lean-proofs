import QuantRateMask
import QuantRateBilinearCore

/- One symmetric logarithmic kernel for each pair of blocks. The
baseline takes the full wall at each block and each cross pair once. -/
noncomputable section
open MeasureTheory Finset
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Outside Outside.FittedReference

variable {a : Sample} {R : ℝ}

def B (f : ℕ → ℕ) (U : Fields a R) (i j : Index a) :=
  if i = j then logDisk f U i else rawInteraction f U i j

def pairBase (f : ℕ → ℕ) (U : Fields a R) : ℂ :=
  ∑ i, ∑ j, if i ≤ j then
    (a.fittedPlan.ks.get i:ℂ)*(a.fittedPlan.ks.get j:ℂ)*
      (∫ u, ∫ v, B f U i j (u,v) ∂laws a R j ∂laws a R i) else 0

end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
