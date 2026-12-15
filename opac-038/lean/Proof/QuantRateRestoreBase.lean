import QuantRateExteriorGroup

/-! The angular contraction is spent selectively. The broad set
`selected` is still used for exact radial bookkeeping, but on quiet
edges both angular terms must be retained as signed differences. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}
namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def activeEarlier (k : Fin (WindowLaw.rank a.row)) : Prop :=
  let c := ‖Severe.dir p U x k.val - Severe.centre (p.safe.widths.geom U) x‖
  if (physicalLabel a k).1 = first a then (a.M:ℝ)^(-(9:ℝ)/10) < c
  else (fittedSource a f).depth (physicalLabel a k).1 ≤ c

def live (e : Formula.Edge a) : Prop :=
  e.1 ∈ p.deletedPositions U x ∨ p.activeEarlier U x e.2

open scoped Classical in
def livePairs := (p.selected U x).filter (p.live U x)

def quietPairs := p.selected U x \ p.livePairs U x

def liveGain := ∑ e ∈ p.livePairs U x, p.angularGain U x e

def actualTotal (e : Formula.Edge a) := Pairs.total (p.physicalRadius U x) (p.physicalAngle U x)
  f (p.savedSums U x) (standard a.M) e

def savedTotal (e : Formula.Edge a) := Pairs.total (p.savedRadius U x) (0 : T (rank a.row))
  f (Pairs.power (p.savedRadius U x) (0 : T (rank a.row))) (standard a.M) e

def actualWeyl (e : Formula.Edge a) :=
  weylLog (Pairs.angle (p.physicalRadius U x) (p.physicalAngle U x) e)
    (Pairs.ratio (p.physicalRadius U x) (p.physicalAngle U x) e)

def savedWeyl (e : Formula.Edge a) :=
  weylLog (Pairs.angle (p.savedRadius U x) (0 : T (rank a.row)) e)
    (Pairs.ratio (p.savedRadius U x) (0 : T (rank a.row)) e)

def quietCost (e : Formula.Edge a) := p.savedTotal U x e - p.actualTotal U x e +
  p.actualWeyl U x e - p.savedWeyl U x e

def liveCount :=
  let g := p.safe.widths.geom U
  let z := Severe.dir p U x
  let P := Severe.centre g x
  ((Severe.far a z P).card:ℝ) + Later.count (Severe.severe a z P) a.tail.length

def radialChange := ∑ i ∈ p.deletedPositions U x,
  Pairs.radialLabel (p.physicalRadius U x) (p.savedRadius U x)
    (p.physicalAngle U x) (0 : T (rank a.row)) f (standard a.M) i

def withinChange := ∑ e ∈ Pairs.incident (p.deletedPositions U x) (p.selected U x),
  (p.savedTotal U x e - p.actualTotal U x e)

def adjustedCost := p.heightCost U x + p.tangentCost U x + p.radialChange U x / 2 +
  p.withinChange U x / 2 + (∑ e ∈ p.livePairs U x, p.savedTotal U x e) -
  p.liveGain U x / 2 + ∑ e ∈ p.quietPairs U x, p.quietCost U x e

open scoped Classical

theorem mem_livePairs {e : Formula.Edge a} : e ∈ p.livePairs U x ↔
    e ∈ p.selected U x ∧ (e.1 ∈ p.deletedPositions U x ∨ p.activeEarlier U x e.2) :=
  by rw [livePairs,mem_filter];rfl

theorem live_sub : p.livePairs U x ⊆ p.selected U x := filter_subset (p.live U x) (p.selected U x)

theorem mem_quietPairs {e : Formula.Edge a} : e ∈ p.quietPairs U x ↔
    e ∈ p.selected U x ∧ e.1 ∉ p.deletedPositions U x ∧ ¬ p.activeEarlier U x e.2 := by
  rw [quietPairs,mem_sdiff,p.mem_livePairs]
  tauto

end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
