import QuantRateFormulaWeight
import QuantRateGridWall
import QuantRateNodes
import SpinGood

/-! Central quotient for the actual fitted profile. The identity is
first proved by multiplication with the joint weight. Division occurs
only on the active set. At a collision both unnormalised densities
vanish and the totalised quotient is zero. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside.Formula
open Shift Tilt Tilt.Sweep WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
open Spin.QuantLog
variable (p : PreparedColumn a f R) (U : Fields a R) (z : Product a)

theorem central_raw (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (hz : active (p.safe.widths.geom U).D R (topTurns a f) z) :
    let g := p.safe.widths.geom U
    rawF a f g.D (rank_eq a) (p.safe.widths.centralArg U z) =
      (jointWeight a z:ℂ) * ((ExteriorProduct.pref a f:ℂ) * Complex.exp (physicalAction f U z) *
        Empirical.jac (topDerivs U z)) := by
  intro g
  let C := g.D.contour (rank_eq a)
  let A := p.safe.widths.centralArg U z
  let J := ∏ i : Index a, ∏ u : Fin (a.fittedPlan.ks.get i),
    (1 + deriv (Coupled.ext (U.u i)) (grid R i (z i) u))
  let L := ∑ i, ∑ u, ∑ v, missingLogs f U (fun i => grid R i (z i)) i u v
  have match_nodes : Matches (C.radius A) (C.angle A) (nodes f U z) :=
    p.safe.widths.centralNode U z hz
  have jac : C.jac A = J * Empirical.jac (topDerivs U z) :=
    p.safe.widths.centralJac U z hz
  have wall : inner (nodes f U z) * J = ExteriorProduct.scale a f *
      (vand a z:ℂ) * Complex.exp L := central_wall p U z hz
  have gauss : (gaussian a z:ℂ) = Complex.exp (-(gaussianCost R z)) :=
    gaussian_grid g hz
  have sc : (ExteriorProduct.scaleReal a f:ℂ) = ExteriorProduct.scale a f := by
    simp only [ExteriorProduct.scaleReal,ExteriorProduct.scale,Complex.ofReal_prod,Complex.ofReal_pow]
  have ex : Complex.exp (-(gaussianCost R z)) * Complex.exp (physicalAction f U z) =
      Complex.exp (heightLog f U z + powerLog f U z + crossLog f U z) * Complex.exp L := by
    rw [← Complex.exp_add,← Complex.exp_add]
    unfold physicalAction L
    congr 1
    ring
  change Torus.weight (C.radius A) a.n f a.row a.ks (C.angle A) * C.jac A = _
  rw [grid_weight _ _ hf reg p U z match_nodes,jac,← mul_assoc,mul_assoc _ (inner _),wall,
    joint_eq,Complex.ofReal_mul,gauss,ExteriorProduct.pref,Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_mul,sc]
  linear_combination -(vand a z:ℂ) * (ExteriorProduct.heights a f:ℂ) *
    (ExteriorProduct.traces a f:ℂ) * (ExteriorProduct.gaps a f:ℂ) *
    ExteriorProduct.scale a f * Empirical.jac (topDerivs U z) * ex

theorem central_quotient (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (hz : active (p.safe.widths.geom U).D R (topTurns a f) z) :
    let g := p.safe.widths.geom U
    quotient f g.D (topTurns a f) g.scales
      (coords a (byBlock a) z).2 (coords a (byBlock a) z).1 =
      (ExteriorProduct.pref a f:ℂ) * Complex.exp (physicalAction f U z) *
        Empirical.jac (topDerivs U z) := by
  intro g
  have ne : (jointWeight a z:ℂ) ≠ 0 := by
    rw [joint_eq]
    exact_mod_cast mul_ne_zero (gaussian_pos a z).ne' hz.2.2
  rw [quotient_eq]
  simp only [sourceAt,Prod.mk.eta,MeasurableEquiv.symm_apply_apply]
  apply (div_eq_iff ne).mpr
  rw [mul_comm _ (jointWeight a z:ℂ)]
  exact central_raw p U z hf reg hz

theorem quotient_collision (hz : vand a z = 0) :
    let g := p.safe.widths.geom U
    quotient f g.D (topTurns a f) g.scales
      (coords a (byBlock a) z).2 (coords a (byBlock a) z).1 = 0 := by
  intro g
  simp only [quotient,sourceAt,Prod.mk.eta,MeasurableEquiv.symm_apply_apply,
    hz,Complex.ofReal_zero,div_zero,zero_mul]

#print axioms central_raw
#print axioms central_quotient
#print axioms quotient_collision
end OPAC038.Torus.Iterated.Fitted.Outside.Formula
