import QuantAngularSaved
import QuantGap

/- A uniform denominator bound in terms of the top block alone. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem saved_low (k : ℕ) (hk : k ∈ powers a f) :
    (N a:ℝ)/2 ≤ ‖p.savedSums U x k‖ := by
  have b : (N a:ℝ) ≤ (fittedSource a f).aligned ⟨k,hk⟩ :=
    (fittedSource a f).aligned_top _ rfl
  let g := p.safe.widths.geom U
  apply le_trans _ (physical_trace_lower ⟨k,hk⟩ U (g.savedEntry x) (g.saved_bound x) (p.cost _))
  linarith only [b, Nat.cast_nonneg (α:=ℝ) (N a)]

#print axioms saved_low
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
