import QuantRateAction
import QuantRateBilinearPadded
import QuantRatePaddedIdentity
import QuantRatePaddedVariation

/-! Reassemble the padded physical action. The surviving linear
functional is the imaginary top slope times the real retained trace. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

namespace Formula
open Spin.QuantLog Spin.Empirical
variable {R : ℝ}

theorem gaussian_saved (g : Geometry a) (x : Circles a) :
    ((ExteriorProduct.gaussianCost g x:ℝ):ℂ) =
      ∑ i, ∑ v, (a.fittedPlan.ks.get i:ℂ) * (g.savedEntry x i v)^2/2 := by
  unfold ExteriorProduct.gaussianCost ExteriorProduct.sqMass
  rw [Complex.ofReal_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_sum,sum_div,Complex.ofReal_sum]
  refine sum_congr rfl ?_
  intro v _
  unfold Geometry.savedEntry
  split <;> simp [*]

theorem single_saved (s : Solution a f R) (w : Widths a f R) (x : Circles a) :
    ExteriorProduct.heightLog s w x + ((ExteriorProduct.gaussianCost (s.geometry w) x:ℝ):ℂ) =
      singleBase f s.U + ∑ i, PaddedLog.drift (s.geometry w) x i (oneBody f s.U i) := by
  rw [ExteriorProduct.heightLog,gaussian_saved,singleBase,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [PaddedLog.drift,← sum_add_distrib]
  exact (show ∀ x y : ℂ, y = x + (y - x) by intros;ring) _
    (∑ k, oneBody f s.U i ((s.geometry w).savedEntry x i k))

theorem saved_action (s : Solution a f R) (w : Widths a f R) (b : Controls a f R)
    (d : (fittedSource a f).Domain (1000*R)) (x : Circles a) :
    ExteriorProduct.action s w x = referenceAction f s.U +
      s.slope (first a) * (((N a:ℝ) * ((s.geometry w).firstData x).trace:ℝ):ℂ) +
      (PaddedLog.fittedH w s.U x univ +
       pairSlices (PaddedLog.wallSlice w s.U x) (PaddedLog.crossSlice w s.U x) univ) := by
  have hk : RegularKernel s := B_continuous w.large s.U d
  have v := s.padded_variation w x
  simp_rw [fun i => saved_variation s i w b hk x,sum_add_distrib] at v
  have single := single_saved s w x
  have pair := PaddedLog.pair_action w.large s w d x
  unfold ExteriorProduct.action referenceAction
  unfold mWeight marg at v
  rw [PaddedLog.powerLog_eq,eq_sub_of_add_eq v]
  linear_combination single + pair

#print axioms gaussian_saved
#print axioms single_saved
#print axioms saved_action
end Formula
end OPAC038.Torus.Iterated.Fitted.Outside

