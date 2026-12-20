import QuantRateRestoreBase

/-! Charge the actual deficit on live pairs only. The exact difference
between the deficit and the Weyl logarithm survives on every quiet pair.
The trace comparison remains valid if an actual trace vanishes. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}
namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

def actualCredit := ∑ e ∈ p.quietPairs U x, (p.actualTotal U x e - p.actualWeyl U x e)

def restoredGain := p.liveGain U x + p.actualCredit U x

theorem actual_cost (reg : Sweep.Regular (index a.u) a.M f) :
    ∑ e ∈ p.selected U x, p.actualWeyl U x e ≤
    (∑ e ∈ p.selected U x, p.actualTotal U x e) - p.restoredGain U x := by
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,← sum_sub_distrib]
  rw [← sum_sdiff (p.live_sub U x)]
  rw [restoredGain,add_comm,liveGain]
  refine add_le_add le_rfl (sum_le_sum ?_)
  intro e he
  exact le_sub_iff_add_le.mpr (by
    rw [add_comm]
    exact (p.physical_payment_edge U x reg (Bands.sharp_rank a) e
      (mem_filter.mp (p.live_sub U x he)).2.1).2)

theorem cross_restored (reg : Sweep.Regular (index a.u) a.M f) :
    (∏ e ∈ p.selected U x, p.crossFactor U x e) ≤ (∏ e ∈ p.selected U x, p.radialFactor U x e) *
      exp ((∑ e ∈ p.selected U x, p.actualTotal U x e) - p.restoredGain U x) := by
  have b := p.actual_cost U x reg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr b)
    (prod_pos (p.radialFactor_pos U x reg)).le)
  rw [Real.exp_sum,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => norm_nonneg _) ?_
  intro e he
  have hlt := (p.physical_payment_edge U x reg (Bands.sharp_rank a) e (mem_filter.mp he).2.1).1
  rw [actualWeyl,← Pairs.factor_eq _ _ _ hlt,mul_comm]
  exact (div_le_iff₀ (sub_pos.mpr hlt)).mp le_rfl

theorem low_restored (reg : Sweep.Regular (index a.u) a.M f) :
    let ρ := p.physicalRadius U x
    let y := p.physicalAngle U x
    let P := p.selected U x
    Pairs.low ρ y f (p.savedSums U x) (standard a.M) * (∏ e ∈ P, p.crossFactor U x e)^2 ≤
      (∏ e ∈ P, p.radialFactor U x e)^2 *
       exp (p.residualCost U x - 2 * p.restoredGain U x) := by
  intro ρ y P
  have hp : 0 ≤ ∏ e ∈ P, p.crossFactor U x e := prod_nonneg fun _ _ => norm_nonneg _
  have h := pow_le_pow_left₀ hp (p.cross_restored U x reg) 2
  refine le_trans (mul_le_mul (p.low_relative U x reg) h (sq_nonneg _) (exp_pos _).le) ?_
  rw [mul_pow,← exp_nat_mul,mul_left_comm,← exp_add]
  refine le_of_eq (congrArg (fun t => (∏ e ∈ P, p.radialFactor U x e)^2 * exp t) ?_)
  rw [Pairs.split ρ y f (p.savedSums U x) (standard a.M) P (crossPairs_oriented _ _)]
  dsimp only [residualCost,actualTotal,ρ,y,P]
  push_cast
  ring

theorem trace_restored (reg : Sweep.Regular (index a.u) a.M f) :
    let P := p.selected U x
    Bands.tracePart (p.physicalRadius U x) (p.physicalAngle U x) f (standard a.M) *
      (∏ e ∈ P, p.crossFactor U x e) ≤
      (∏ e ∈ P, p.radialFactor U x e) *
       exp (p.residualCost U x / 2 - p.restoredGain U x) * p.savedTrace U x := by
  intro P
  apply (div_le_iff₀ (p.savedTrace_pos U x reg)).mp
  rw [mul_div_right_comm]
  apply le_of_sq_le_sq _ (mul_nonneg (prod_pos (p.radialFactor_pos U x reg)).le (exp_pos _).le)
  rw [mul_pow,mul_pow,← exp_nat_mul]
  have h := p.low_restored U x reg
  dsimp only at h
  have eq := p.low_trace_eq U x
  dsimp only at eq
  rw [← eq,show ((2:ℕ):ℝ) * (p.residualCost U x / 2 - p.restoredGain U x) =
      p.residualCost U x - 2 * p.restoredGain U x by push_cast; ring]
  exact h

theorem band_restored (reg : Sweep.Regular (index a.u) a.M f) {q : ℝ}
    (h : p.highActual U x ≤ exp q * p.highReference U x) :
    p.bandActual U x ≤ exp (q + p.residualCost U x / 2 - p.restoredGain U x) * p.bandReference U x := by
  have pos : 0 ≤ Bands.tracePart (p.physicalRadius U x) (p.physicalAngle U x)
    f (standard a.M) := prod_nonneg (fun _ _ => by positivity)
  refine (mul_le_mul h (p.trace_restored U x reg)
    (mul_nonneg pos (prod_nonneg (fun _ _ => norm_nonneg _)))
      (mul_nonneg (exp_pos q).le (p.highReference_nonneg U x))).trans_eq ?_
  rw [add_sub_assoc,Real.exp_add]
  unfold bandReference
  ring

#print axioms trace_restored
#print axioms band_restored
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
