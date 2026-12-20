import QuantAngularTrace
import ShiftTrace

/-! A second list of physical nodes built from the saved coordinates.
All terms are restored to the original frame by one common rotation. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def physicalEquiv (a : Sample) : Fin (WindowLaw.rank a.row) ≃ NameAt a := by
  apply Equiv.ofBijective (physicalLabel a)
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_,?_⟩
  · intro q
    obtain ⟨k,rfl⟩ := (allLabels a).surjective q
    cases k with
    | inl i => exact ⟨Spin.left (rank_eq a) i,physicalLabel_left _ _⟩
    | inr i => exact ⟨Spin.right (rank_eq a) i,physicalLabel_right _ _⟩
  · rw [← Fintype.card_congr (allLabels a),Fintype.card_sum,Fintype.card_fin,
      Fintype.card_fin,Fintype.card_fin,rank_eq]

theorem physical_sum (a : Sample) (g : NameAt a → ℂ) :
    ∑ k, g (physicalLabel a k) = ∑ i, ∑ v, g ⟨i,v⟩ := by
  have h := Equiv.sum_comp (physicalEquiv a) g
  rw [Fintype.sum_sigma] at h
  exact h

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def commonPhase := Shift.rotation ((p.safe.widths.geom U).D.centre (x (first a)))

def savedPhysicalNode (k : Fin (WindowLaw.rank a.row)) : ℂ :=
  let q := physicalLabel a k
  p.commonPhase U x * fittedNode f U q.1 ((p.safe.widths.geom U).savedEntry x q.1 q.2)

theorem savedPhysicalNode_ne (k : Fin (WindowLaw.rank a.row)) : p.savedPhysicalNode U x k ≠ 0 := by
  refine mul_ne_zero (norm_ne_zero_iff.mp ?_) (Complex.exp_ne_zero _)
  rw [commonPhase,Shift.rotation_unit]
  exact one_ne_zero

def savedRadius : Radii := fun i =>
  if h : i < WindowLaw.rank a.row then
    Units.mk0 (p.savedPhysicalNode U x ⟨i,h⟩) (p.savedPhysicalNode_ne U x _) else 1

theorem saved_node (k : Fin (WindowLaw.rank a.row)) :
    Damping.node (p.savedRadius U x) 0 k = p.savedPhysicalNode U x k := by
  simp [Damping.node,wave,savedRadius,k.isLt]

theorem saved_power (k : ℕ) :
    Pairs.power (p.savedRadius U x) (0 : T (WindowLaw.rank a.row)) k =
      p.commonPhase U x ^ k * p.savedSums U x k := by
  rw [Pairs.power,Spread.sum_form]
  simp only [Damping.natural_wave,saved_node,savedPhysicalNode,mul_pow,← Finset.mul_sum]
  exact congrArg (p.commonPhase U x ^ k * ·) (physical_sum a (fun q =>
    fittedNode f U q.1 ((p.safe.widths.geom U).savedEntry x q.1 q.2) ^ k))

theorem saved_power_norm (k : ℕ) :
    ‖Pairs.power (p.savedRadius U x) (0 : T (WindowLaw.rank a.row)) k‖ =
      ‖p.savedSums U x k‖ := by
  rw [saved_power,norm_mul,norm_pow,commonPhase,Shift.rotation_unit,one_pow,one_mul]

theorem saved_trace_actual :
    Bands.tracePart (p.savedRadius U x) (0 : T (WindowLaw.rank a.row)) f (standard a.M) =
      p.savedTrace U x := by
  exact Finset.prod_congr rfl fun i _ => congrArg (· ^ Sweep.cycles f (i+1))
    (p.saved_power_norm U x (i+1))

theorem residual_congr :
    let ρ := p.physicalRadius U x
    let y := p.physicalAngle U x
    let S := Pairs.power (p.savedRadius U x) (0 : T (WindowLaw.rank a.row))
    let K := standard a.M
    p.residualCost U x = Pairs.base ρ y f S K -
      ∑ e ∈ (Pairs.both (p.selected U x))ᶜ, Pairs.total ρ y f S K e := by
  simp only [residualCost,Pairs.base,Pairs.radialCost,Pairs.total,Sweep.deficit,term,saved_power_norm]

#print axioms saved_power
#print axioms residual_congr
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
