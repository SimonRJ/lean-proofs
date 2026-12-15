import QuantRateContrast
import QuantRateBilinearSum
import QuantRateGridBase
import QuantRateFormula
import QuantRateMaskRegular
import QuantRateCentral

/-! Reassemble the complex logarithm at the actual stationary solution.
The constant is the all-reference value. It includes the true height,
Gaussian, pair and trace terms and is real by reflection. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

open scoped ComplexConjugate
namespace Formula
open Spin.QuantLog Spin.Empirical
variable {R : ℝ} (p : PreparedColumn a f R) (s : Solution a f R)

def referenceAction (f : ℕ → ℕ) (U : Fields a R) :=
  singleBase f U + baseline f U + pairBase f U

theorem referenceAction_real (p : PreparedColumn a f R) (s : Solution a f R) :
    referenceAction f s.U = conj (referenceAction f s.U) := by
  simp only [referenceAction,map_add,← singleBase_real p s,← pairBase_real p s,
    ← baseline_real p.safe.widths.one s.U s.symmetry p]

theorem single_action (hr : 1 ≤ R) (f : ℕ → ℕ) (U : Fields a R) (z : Product a) :
    heightLog f U z + gaussianCost R z = singleBase f U +
      ∑ i, drift R i (z i) (oneBody f U i) := by
  rw [heightLog,gaussianCost,singleBase,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [drift_grid hr i (z i) (oneBody_cont hr f U i),← sum_add_distrib]
  exact (show ∀ x y : ℂ, y = x + (y - x) by intros;ring) _ (∑ k, oneBody f U i (grid R i (z i) k))

theorem central_action (p : PreparedColumn a f R) (s : Solution a f R)
    (b : Controls a f R) (d : (fittedSource a f).Domain (1000*R))
    (z : Product a) (hz : active (s.geometry p.safe.widths).D R (topTurns a f) z) :
    physicalAction f s.U z = centredH f s.U (referenceAction f s.U) univ z := by
  let w := p.safe.widths
  have hR := w.large
  have hk : RegularKernel s := B_continuous hR s.U d
  have v := s.first_variation_split w w.ht (show (s.geometry w).D.b = topTurns a f*R from
    (s.geometry w).db) hz
  simp_rw [fun i => grid_variation s i w b hk (z i),sum_add_distrib] at v
  have single := single_action w.one f s.U z
  have pair := pair_action hR s.U d z
  have power : powerLog f s.U z = baseline f s.U + firstVariation f s.U univ z +
      fittedH f s.U univ z := log_split w.one s.U _ _
  unfold physicalAction centredH referenceAction
  unfold mWeight marg at v
  rw [power,add_eq_zero_iff_eq_neg.mp v]
  linear_combination single + pair

theorem central_formula (p : PreparedColumn a f R) (s : Solution a f R)
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (b : Controls a f R) (d : (fittedSource a f).Domain (1000*R))
    (z : Product a) (hz : active (s.geometry p.safe.widths).D R (topTurns a f) z) :
    let g := s.geometry p.safe.widths
    quotient f g.D (topTurns a f) g.scales
      (coords a (byBlock a) z).2 (coords a (byBlock a) z).1 =
      (ExteriorProduct.pref a f:ℂ) *
      Complex.exp (centredH f s.U (referenceAction f s.U) univ z) *
      Empirical.jac (topDerivs s.U z) := by
  rw [← central_action p s b d z hz]
  exact central_quotient p s.U z hf reg hz

#print axioms referenceAction_real
#print axioms single_action
#print axioms central_action
#print axioms central_formula
end Formula
end OPAC038.Torus.Iterated.Fitted.Outside

