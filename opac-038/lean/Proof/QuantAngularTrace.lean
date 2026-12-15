import QuantAngularLow
import SparseDensity

/-! Unsquared payment in the original low trace norms, retaining
every physical radial factor and allowing repeated or absent labels. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)


def savedTrace :=
  ∏ i ∈ range (standard a.M), ‖p.savedSums U x (i+1)‖ ^ Sweep.cycles f (i+1)

theorem savedTrace_pos (reg : Sweep.Regular (index a.u) a.M f) :
    0 < p.savedTrace U x := by
  refine prod_pos ?_
  intro i _
  by_cases hi : i+1 ∈ powers a f
  · exact pow_pos (norm_pos_iff.mpr (physical_trace_ne ⟨i+1,hi⟩ U _
      ((p.safe.widths.geom U).saved_bound x) (p.cost _))) _
  · have hz : Sweep.cycles f (i+1) = 0 := by
      rw [powers_iff reg] at hi
      omega
    rw [hz,pow_zero]
    exact zero_lt_one

theorem low_trace_eq :
    let ρ := p.physicalRadius U x
    let y := p.physicalAngle U x
    Pairs.low ρ y f (p.savedSums U x) (standard a.M) =
      (Bands.tracePart ρ y f (standard a.M) / p.savedTrace U x)^2 := by
  intro ρ y
  unfold Pairs.low Bands.tracePart Pairs.power savedTrace
  rw [← prod_div_distrib,← prod_pow]
  apply prod_congr rfl
  intro i _
  rw [← div_pow,← pow_mul,← pow_mul,Nat.mul_comm]

theorem radialFactor_pos (reg : Sweep.Regular (index a.u) a.M f)
    (e : Pairs.Edge (WindowLaw.rank a.row)) (he : e ∈ p.selected U x) :
    0 < p.radialFactor U x e :=
  sub_pos.mpr (p.physical_payment_edge U x reg (Bands.sharp_rank a) e (mem_filter.mp he).2.1).1

theorem trace_cross_product (reg : Sweep.Regular (index a.u) a.M f) :
    let P := p.selected U x
    Bands.tracePart (p.physicalRadius U x) (p.physicalAngle U x) f (standard a.M) *
      (∏ e ∈ P, p.crossFactor U x e) ≤
      (∏ e ∈ P, p.radialFactor U x e) *
       exp (p.residualCost U x / 2 - ∑ e ∈ P, p.angularGain U x e) * p.savedTrace U x := by
  intro P
  apply (div_le_iff₀ (p.savedTrace_pos U x reg)).mp
  rw [mul_div_right_comm]
  apply le_of_sq_le_sq _ (mul_nonneg (prod_pos (p.radialFactor_pos U x reg)).le (exp_pos _).le)
  rw [mul_pow,mul_pow,← exp_nat_mul]
  have h := p.low_cross_product U x reg (Bands.sharp_rank a)
  dsimp only at h
  have eq := p.low_trace_eq U x
  dsimp only at eq
  rw [← eq,show ((2:ℕ):ℝ) * (p.residualCost U x / 2 - ∑ e ∈ P, p.angularGain U x e) =
      p.residualCost U x - 2 * ∑ e ∈ P, p.angularGain U x e by push_cast; ring]
  exact h

end PreparedColumn

theorem uniform_angular_product (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M →
    ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
    ∃ p : PreparedColumn a f R, ∀ (U : Fields a R) (x : Circles a),
      let P := p.selected U x
      Bands.tracePart (p.physicalRadius U x) (p.physicalAngle U x) f (standard a.M) *
        (∏ e ∈ P, p.crossFactor U x e) ≤
        (∏ e ∈ P, p.radialFactor U x e) *
         exp (p.residualCost U x / 2 - ∑ e ∈ P, p.angularGain U x e) * p.savedTrace U x := by
  obtain ⟨m,H⟩ := prepared_uniform R hR
  refine ⟨m,?_⟩
  intro b hm y hy reg
  have d := H b hm (Bands.sharp_rank b) y hy reg
  exact ⟨d,fun W z => d.trace_cross_product W z reg⟩

#print axioms PreparedColumn.trace_cross_product
#print axioms uniform_angular_product
end OPAC038.Torus.Iterated.Fitted.Outside
