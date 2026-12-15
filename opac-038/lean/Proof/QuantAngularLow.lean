import QuantAngularProduct

/-! The low-band product cancels the full cost of the selected physical
cross pairs, with both orientations and no loss in the complementary sum. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)


theorem low_relative (reg : Sweep.Regular (index a.u) a.M f) :
    let ρ := p.physicalRadius U x
    let y := p.physicalAngle U x
    let S := p.savedSums U x
    let K := standard a.M
    Pairs.low ρ y f S K ≤ exp (Pairs.base ρ y f S K - ∑ e, Pairs.total ρ y f S K e) := by
  intro ρ y S K
  calc
    _ ≤ ∏ i ∈ range K, exp (Pairs.radialCost ρ y f S (i+1) - ∑ e, Pairs.entry ρ y f S (i+1) e) := by
      unfold Pairs.low
      apply Finset.prod_le_prod (by intros; positivity)
      intro i _
      by_cases hi : i+1 ∈ powers a f
      · exact Pairs.frequency ρ y f S a.rank_pos (i+1)
          (norm_pos_iff.mpr (physical_trace_ne ⟨i+1,hi⟩ U _
            ((p.safe.widths.geom U).saved_bound x) (p.cost _)))
      · have hz : Sweep.cycles f (i+1) = 0 := by
          rw [powers_iff reg] at hi
          omega
        simp [Pairs.radialCost,Pairs.entry,term,hz]
    _ = _ := by
      rw [← exp_sum,Finset.sum_sub_distrib,Finset.sum_comm (s:=range K)]
      rfl

def residualCost :=
  let ρ := p.physicalRadius U x
  let y := p.physicalAngle U x
  let S := p.savedSums U x
  let K := standard a.M
  Pairs.base ρ y f S K -
    ∑ e ∈ (Pairs.both (p.selected U x))ᶜ, Pairs.total ρ y f S K e

theorem low_cross_product (reg : Sweep.Regular (index a.u) a.M f)
    (bd : 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M) :
    let ρ := p.physicalRadius U x
    let y := p.physicalAngle U x
    let P := p.selected U x
    Pairs.low ρ y f (p.savedSums U x) (standard a.M) * (∏ e ∈ P, p.crossFactor U x e)^2 ≤
      (∏ e ∈ P, p.radialFactor U x e)^2 *
       exp (p.residualCost U x - 2 * ∑ e ∈ P, p.angularGain U x e) := by
  intro ρ y P
  have hp : 0 ≤ ∏ e ∈ P, p.crossFactor U x e := prod_nonneg fun _ _ => norm_nonneg _
  have h := pow_le_pow_left₀ hp (p.cross_product U x reg bd) 2
  refine le_trans (mul_le_mul (p.low_relative U x reg) h (sq_nonneg _) (exp_pos _).le) ?_
  rw [mul_pow,← exp_nat_mul,mul_left_comm,← exp_add]
  refine le_of_eq (congrArg (fun t => (∏ e ∈ P, p.radialFactor U x e)^2 * exp t) ?_)
  rw [Pairs.split ρ y f (p.savedSums U x) (standard a.M) P (crossPairs_oriented _ _)]
  dsimp only [residualCost,ρ,y,P]
  push_cast
  ring

#print axioms low_relative
#print axioms low_cross_product
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
