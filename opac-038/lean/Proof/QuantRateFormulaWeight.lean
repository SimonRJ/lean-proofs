import QuantRateFormulaDisc
import QuantRateFormulaAction

/-! The actual height, trace and cross-block factors at any torus
point whose nodes match the restored grid. No phase is discarded. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside.Formula
open Shift Tilt Tilt.Sweep WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

open Spin.QuantLog
def inner (V : NodeList a) : ℂ :=
  ∏ i, ∏ u, ∏ v, if u = v then (1:ℂ) else 1 - V i u / V i v

def across (V : NodeList a) : ℂ :=
  ∏ i, ∏ j, ∏ u, ∏ v, if i < j then 1 - V j v / V i u else 1

def monomial (f : ℕ → ℕ) (V : NodeList a) : ℂ :=
  ∏ i, ∏ u, (V i u ^ (fittedSource a f).height i)⁻¹

theorem factors (ρ : Radii) (x : T (WindowLaw.rank a.row)) (V : NodeList a)
    (h : Matches ρ x V) :
    discriminant ρ (reverseAll 0 a.ks) x * discriminant ρ (roots (WindowLaw.rank a.row)) x =
      across V * inner V :=
  (disc_eq ρ x V h).trans (disc_split V)

theorem full_weight (ρ : Radii) (x : T (WindowLaw.rank a.row)) (V : NodeList a)
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (h : Matches ρ x V) :
    Torus.weight ρ a.n f a.row a.ks x =
      monomial f V *
        (∏ k : ↥(Outside.powers a f), (∑ i, ∑ v, V i v ^ k.val)^(fittedSource a f).multiplicity k) *
      across V * inner V := by
  rw [Torus.weight,polynomial,powers_eq ρ x V hf reg h,mon_eq ρ x V f h,monomial,
    mul_assoc _ (across V),← factors ρ x V h]
  ring

theorem grid_weight (ρ : Radii) (x : T (WindowLaw.rank a.row))
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (p : PreparedColumn a f R) (U : Fields a R) (z : Product a)
    (h : Matches ρ x (nodes f U z)) :
    Torus.weight ρ a.n f a.row a.ks x =
      ((ExteriorProduct.heights a f:ℂ) * (ExteriorProduct.traces a f:ℂ) *
        (ExteriorProduct.gaps a f:ℂ)) *
        Complex.exp (heightLog f U z + powerLog f U z + crossLog f U z) *
        inner (nodes f U z) := by
  rw [full_weight ρ x _ hf reg h,monomial,across,height_eq,power_eq p,cross_eq p,
    Complex.exp_add,Complex.exp_add]
  ring

#print axioms factors
#print axioms full_weight
#print axioms grid_weight
end OPAC038.Torus.Iterated.Fitted.Outside.Formula
