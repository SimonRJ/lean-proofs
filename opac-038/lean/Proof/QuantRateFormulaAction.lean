import QuantLogIdentity
import QuantExteriorIdentity

/-! The full physical action in the restored grid, without any
deletions. All values are complex, including the Gaussian exponent. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside.Formula
open Shift Tilt Tilt.Sweep WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

open Spin.QuantLog Coupled

def nodes (f : ℕ → ℕ) (U : Fields a R) (z : Product a) : NodeList a :=
  fun i u => fittedNode f U i (grid R i (z i) u)

def heightLog (f : ℕ → ℕ) (U : Fields a R) (z : Product a) : ℂ :=
  ∑ i, ∑ u, -((fittedSource a f).height i : ℂ) *
    (ExteriorProduct.angle f U i (grid R i (z i) u) * Complex.I)

def powerLog (f : ℕ → ℕ) (U : Fields a R) (z : Product a) : ℂ :=
  ∑ p, count a f p * Complex.log (traceAt R (baseTrace f U) (amp f U) univ z p)

def crossLog (f : ℕ → ℕ) (U : Fields a R) (z : Product a) : ℂ :=
  ∑ i, ∑ j, ∑ u, ∑ v, if i < j then (fittedSource a f).crossLog i j
    (FiniteSource.node U.u i (grid R i (z i) u))
    (FiniteSource.node U.u j (grid R j (z j) v)) else 0

def gaussianCost (R : ℝ) (z : Product a) : ℂ :=
  ∑ i, ∑ u, (a.fittedPlan.ks.get i:ℂ) * (grid R i (z i) u)^2 / 2

def physicalAction (f : ℕ → ℕ) (U : Fields a R) (z : Product a) : ℂ :=
  heightLog f U z + powerLog f U z + crossLog f U z + gaussianCost R z +
    (∑ i, ∑ u, ∑ v, missingLogs f U (fun i => grid R i (z i)) i u v)

theorem height_eq (f : ℕ → ℕ) (U : Fields a R) (z : Product a) :
    (∏ i, ∏ u, (nodes f U z i u ^ (fittedSource a f).height i)⁻¹) =
      (ExteriorProduct.heights a f:ℂ) * Complex.exp (heightLog f U z) := by
  simp only [ExteriorProduct.heights,heightLog,Complex.ofReal_prod,Complex.exp_sum,← prod_mul_distrib]
  exact prod_congr rfl (fun i _ => prod_congr rfl (fun u _ => ExteriorProduct.height_restore f U i _))

theorem power_eq (p : PreparedColumn a f R) (U : Fields a R) (z : Product a) :
    (∏ k : ↥(Outside.powers a f), (∑ i, ∑ u, nodes f U z i u ^ k.val)^(fittedSource a f).multiplicity k) =
      (ExteriorProduct.traces a f:ℂ) * Complex.exp (powerLog f U z) := by
  rw [powerLog,log_split p.safe.widths.one]
  exact power_identity p.safe.widths.one U p z

theorem cross_eq (p : PreparedColumn a f R) (U : Fields a R) (z : Product a) :
    (∏ i, ∏ j, ∏ u, ∏ v, if i < j then 1 - nodes f U z j v / nodes f U z i u else 1) =
      (ExteriorProduct.gaps a f:ℂ) * Complex.exp (crossLog f U z) := by
  simp only [ExteriorProduct.gaps,crossLog,Complex.ofReal_prod,Complex.exp_sum,← prod_mul_distrib]
  refine prod_congr rfl (fun i _ => prod_congr rfl (fun j _ =>
    prod_congr rfl (fun u _ => prod_congr rfl (fun v _ => ?_))))
  by_cases lt : i < j
  · simp only [if_pos lt]
    exact ExteriorProduct.cross_restore p.safe U lt (grid_bound p.safe.widths.one i (z i) u)
      (grid_bound p.safe.widths.one j (z j) v)
  · simp [lt]

#print axioms height_eq
#print axioms power_eq
#print axioms cross_eq
end OPAC038.Torus.Iterated.Fitted.Outside.Formula
