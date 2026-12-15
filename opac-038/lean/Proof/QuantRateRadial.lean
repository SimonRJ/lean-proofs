import QuantRateRadialLater
import QuantRateRadialConvert
import QuantRateRadialConvertTop

/-! Uniform signed radial comparison on the original and saved lists. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

theorem radial_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
      ∀ (p : PreparedColumn a f R) (s : Solution a f R) (x : Circles a),
        p.radialChange s.U x / 2 +
          (∑ k ∈ (p.safe.widths.geom s.U).deleted x, p.radialShift s.U x k * driftPower a f k.1) ≤
             10^7*Iterated.price (a:=a) ((p.safe.widths.geom s.U).deleted x) := by
  obtain ⟨m,H⟩ := Radial.later R hR
  refine ⟨m,?_⟩
  intro a hm f hf reg p s x
  have hp (k : ↥(powers a f)) : |p.ratioPref s.U x k| ≤ 2 := by
    have q := abs_le.mp (p.ratioPref_bound s.U x k)
    exact abs_le.mpr ⟨by linarith only [q.1,p.cost k],by linarith only [q.2,p.cost k]⟩
  rw [p.radial_eq s.U x hf reg,Iterated.price,mul_sum]
  apply sum_le_sum
  intro l _
  refine le_trans (b := ∑ k : ↥(powers a f),
    if standard a.M < k.val then (0:ℝ) else |p.radialTerm s.U x l k|) ?_ ?_
  · exact sum_le_sum fun k _ => by split;exact le_rfl;exact le_abs_self _
  rcases l with ⟨i,u⟩
  change Fin (a.tail.length+1) at i
  cases i using Fin.cases with
  | zero =>
    exact (p.radial_top s.U x hf reg ⟨first a,u⟩ rfl hp).trans
      (mul_le_mul_of_nonneg_right (show (10:ℝ) ≤ 10^7 by norm_num) (Nat.cast_nonneg (N a)))
  | succ i => exact H a hm f hf reg p s.U x i u

#print axioms radial_uniform
end OPAC038.Torus.Iterated.Fitted.Outside

