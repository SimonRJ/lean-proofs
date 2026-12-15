import QuantRatePaddedWalls
import QuantRateMask

/-! Finite telescoping of the complete padded interaction. The only
trace correction belongs to the first singleton. Every cross pair is
counted once, with no symmetry premise on the array of bounds. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem cross_inc (F : Finset (Index a) → ℂ) (W : Index a → ℂ) (V : Index a → Index a → ℂ)
    {i j : Index a} {I : Finset (Index a)} (hne : i ≠ j) (hi : i ∉ I) (hj : j ∉ I) :
    let H := fun I => F I + pairSlices W V I
    Rectangle.inc H i (insert j I) - Rectangle.inc H i I =
      Rectangle.inc F i (insert j I) - Rectangle.inc F i I + (V i j + V j i) := by
  intro H
  have a (J : Finset (Index a)) : Rectangle.inc H i J =
      Rectangle.inc F i J + Rectangle.inc (pairSlices W V) i J := by
    simp only [H,Rectangle.inc]
    ring
  have both : i ∉ insert j I := by simp [hne,hi]
  rw [a,a,pairSlices_inc W V both,pairSlices_inc W V hi,sum_insert hj,sum_insert hj]
  ring

theorem telescope (g : Geometry a) (x : Circles a)
    (F : Finset (Index a) → ℂ) (W : Index a → ℂ) (V : Index a → Index a → ℂ)
    (Q : ℂ) {C : ℝ} (hC : 1 ≤ C)
    (h0 : F ∅ = 0)
    (diag : ∀ i, ‖F {i} - F ∅ - (if i = first a then Q else 0) + W i‖ ≤
      C * step a.M * (g.records x i).fluct)
    (zero : ∀ i, V i i = 0)
    (cross : ∀ i j, i ≠ j → ‖V i j + V j i‖ ≤ (step a.M^2/(blocks a:ℝ)) *
      (Real.sqrt (g.records x i).fluct * Real.sqrt (g.records x j).fluct))
    (power : ∀ i j I, i ≠ j → i ∉ I → j ∉ I →
      ‖Rectangle.inc F i (insert j I) - Rectangle.inc F i I‖ ≤ (step a.M^2/(blocks a:ℝ)) *
        (Real.sqrt (g.records x i).fluct * Real.sqrt (g.records x j).fluct)) :
    ∃ (P : Index a → ℂ) (E : ℂ),
      (∀ i, ‖P i‖ ≤ C*step a.M*(g.records x i).fluct) ∧
      ‖E‖ ≤ C*step a.M*g.fluctTotal x ∧
      F univ + pairSlices W V univ = Q + (∑ i, P i) + E := by
  let H := fun I => F I + pairSlices W V I
  let Y := fun i => Real.sqrt (g.records x i).fluct
  let D := 2*step a.M^2/(blocks a:ℝ)
  have mixed (i j : Index a) (I : Finset (Index a)) (ne : i ≠ j) (hi : i ∉ I) (hj : j ∉ I) :
      ‖Rectangle.inc H i (insert j I) - Rectangle.inc H i I‖ ≤ D * (Y i * Y j) := by
    rw [cross_inc F W V ne hi hj]
    refine (norm_add_le _ _).trans
      ((add_le_add (power i j I ne hi hj) (cross i j ne)).trans_eq ?_)
    unfold D Y
    ring
  have total := Rectangle.residual H Y D (by unfold D; positivity) mixed univ
  simp only [card_univ,Fintype.card_fin,Y,Real.sq_sqrt (g.records x _).fluct_nn] at total
  let P := fun i => H {i} - H ∅ - (if i = first a then Q else 0)
  refine ⟨P,H univ - H ∅ - ∑ i, (H {i} - H ∅),?_,?_,?_⟩
  · intro i
    have eq : P i = F {i} - F ∅ - (if i = first a then Q else 0) + W i := by
      simp only [P,H,pairSlices,sum_empty,sum_singleton,zero]
      ring
    rw [eq]
    exact diag i
  · have stepC : step a.M^2 ≤ C*step a.M :=
      (step_sq_le a).trans (le_mul_of_one_le_left (step_range a).1.le hC)
    exact total.trans (mul_le_mul_of_nonneg_right ((mixed_joint_rate a).trans stepC) (g.all_fluct x))
  · have ez : H ∅ = 0 := by simp [H,h0,pairSlices]
    change H univ = _
    simp only [P,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,ez]
    ring

#print axioms telescope
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
