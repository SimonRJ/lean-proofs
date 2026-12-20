import QuantLogShift
import QuantLogTop

/-! The height, interaction, reference Gaussian and divided-difference
terms of the projected first variation, evaluated before centring. -/
noncomputable section
open MeasureTheory Finset Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.Solution
open Shift Spin Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def nonPower (s : Solution a f R) (i : Index a) (x : ℂ) : ℂ :=
  let b := fittedSource a f;
  -Complex.I * b.height i * (b.width i : ℂ) * FiniteSource.node s.v i x / b.size i +
    (∑ j, ∫ y, b.pairKernel i j (FiniteSource.node s.v i x) (FiniteSource.node s.v j y)
      ∂laws a R j) + x^2/2 + 2*Coupled.J (laws a R i) (Coupled.ext (s.v i)) x

end OPAC038.Torus.Iterated.Fitted.Outside.Solution
