import QuantRateRestoreLow
import QuantRateRestoreWeyl
import QuantRateRestoreEnergy

/-! Convert the restored quiet-edge credit into an exact signed cost.
The same changed products and angular comparison are retained even
where a trace or a same-block Vandermonde is zero. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord
open ExteriorProduct
variable {a : Sample} {f : ℕ → ℕ} {R K : ℝ}
namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem residual_expand :
    p.residualCost U x = p.radialChange U x +
       2 * (∑ e ∈ p.selected U x, p.savedTotal U x e) + p.withinChange U x := by
  rw [p.residual_sparse]
  simp only [Pairs.remainder,radialChange,withinChange,savedTotal,actualTotal,Pairs.total,
    Sweep.deficit,term,saved_power_norm]

def correction (K : ℝ) :=
  (p.gain U x - p.liveGain U x)/2 - p.actualCredit U x - p.liveReserve U x K

theorem adjusted_expand (s : Solution a f R) (K : ℝ) :
    p.signedCost s x + p.correction s.U x K - p.savedCredit s.U x =
      p.adjustedCost s.U x - p.liveReserve s.U x K := by
  rw [signedCost,p.residual_expand,correction,adjustedCost,
    ← sum_sdiff (p.live_sub s.U x)]
  simp only [quietCost,actualCredit,savedCredit,quietPairs,sum_sub_distrib,sum_add_distrib]
  ring

theorem restored_band (reg : Sweep.Regular (index a.u) a.M f)
    (high : p.highActual U x ≤ exp (p.frameCost U x -
      (p.distant U x:ℝ)*a.M/(112589990684262400*N a))*p.highReference U x)
    (price : p.frameCost U x - (p.distant U x:ℝ)*a.M/(112589990684262400*N a) - p.liveGain U x ≤
        -(10^9)*Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x) -
          p.liveGain U x/2 - p.liveReserve U x K) :
    p.bandActual U x ≤
      exp (-(10^9)*Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x) +
        p.correction U x K + (p.residualCost U x - p.gain U x)/2) * p.bandReference U x := by
  refine (p.band_restored U x reg high).trans ?_
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (p.band_nonneg U x reg)
  rw [correction,restoredGain]
  linarith only [price]

theorem changed_restored (s : Solution a f R) (reg : Sweep.Regular (index a.u) a.M f)
    {E J : ℝ} (edges : p.lateEdges s.U x ≤ exp E)
    (jac : p.actualJac s.U x ≤ exp J * p.keptJac s.U x)
    (cost : p.adjustedCost s.U x + E + J ≤
      (10^9-8)*Iterated.price (a:=a) ((s.geometry p.safe.widths).deleted x) +
        p.liveReserve s.U x K) :
    exp (p.correction s.U x K) * p.changedFactors s x ≤
      exp ((10^9-8)*Iterated.price (a:=a) ((s.geometry p.safe.widths).deleted x)) *
        (p.keptJac s.U x * p.savedCross s.U x) := by
  have pos : 0 ≤ p.savedCross s.U x := prod_nonneg fun _ _ => norm_nonneg _
  have b : exp (p.signedCost s x + p.correction s.U x K - p.savedCredit s.U x) *
      p.lateEdges s.U x * p.actualJac s.U x ≤
      exp ((10^9-8)*Iterated.price (a:=a) ((s.geometry p.safe.widths).deleted x)) *
        p.keptJac s.U x := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left edges (exp_pos _).le) jac
      (norm_nonneg _) (mul_pos (exp_pos _) (exp_pos _)).le).trans ?_
    rw [← mul_assoc,← Real.exp_add,← Real.exp_add,adjusted_expand]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [cost]))
      (p.keptJac_pos s.U x).le
  rw [changedFactors,← mul_assoc _ (p.keptJac s.U x)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (p.tangent_restored s.U x reg)
    (mul_nonneg (mul_nonneg (exp_pos _).le (norm_nonneg _)) (p.lateEdges_nn s.U x)))
    (exp_pos _).le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right b pos)
  simp only [signedCost,sub_eq_add_neg,Real.exp_add,actualJac]
  ring

#print axioms residual_expand
#print axioms adjusted_expand
#print axioms restored_band
#print axioms changed_restored
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
