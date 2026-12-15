import QuantPaid
import QuantFrameProduct
import QuantBandUniform

/-! The remaining exterior estimate contains no product of trace powers.
It uses the non-trace factors of the true chart on one side, the modified
ones on the other, and the signed sparse correction. Keep the weights
multiplicative even at collisions. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

open ExteriorProduct
variable {R : ℝ}
namespace PreparedColumn
variable (p : PreparedColumn a f R) (s : Solution a f R) (x : Circles a)

def savedFactors : ℝ :=
  (∏ i : Fin (N a), ‖(p.referenceTop s.U x i ^ a.x)⁻¹‖) *
  (∏ e ∈ p.selected s.U x, p.radialFactor s.U x e)

theorem savedFactors_eq :
    p.bandReference s.U x = p.savedFactors s x * ‖powerTerm s p.safe.widths x‖ := by
  rw [bandReference,mul_comm (∏ e ∈ _, _),← mul_assoc,p.reference_product s x,savedFactors]
  ring

def adjustedFactors : ℝ :=
  p.outside s.U x * exp ((p.residualCost s.U x - p.gain s.U x)/2) * p.savedFactors s x

def modifiedFactors : ℝ :=
  let w := p.safe.widths
  ‖heightTerm s w x‖ * ‖crossTerm s w x‖ * ‖wallJac s w x‖

theorem modifiedFactors_eq :
    ‖modified s p.safe.widths x‖ = p.modifiedFactors s x * ‖powerTerm s p.safe.widths x‖ := by
  simp only [modified,modifiedFactors,norm_mul]
  ring

def Remaining : Prop :=
  let g := s.geometry p.safe.widths
  p.adjustedFactors s x ≤ exp ((10^9-8)*Iterated.price (a:=a) (g.deleted x)) *
      (p.paid s.U x * p.modifiedFactors s x)

theorem density_reduced (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (h : let g := s.geometry p.safe.widths
         p.bandActual s.U x ≤
            exp (-(10^9)*Iterated.price (a:=a) (g.deleted x) +
              (p.residualCost s.U x - p.gain s.U x)/2) * p.bandReference s.U x) :
    let g := s.geometry p.safe.widths
    ‖rawF a f g.D (rank_eq a) (pack a x)‖ * p.paid s.U x ≤
      exp (-(10^9)*Iterated.price (a:=a) (g.deleted x)) *
        (p.adjustedFactors s x * ‖powerTerm s p.safe.widths x‖) := by
  intro g
  rw [p.density_paid s.U x hf reg]
  refine (mul_le_mul_of_nonneg_left h (p.outside_nonneg s.U x)).trans_eq ?_
  rw [savedFactors_eq, Real.exp_add,adjustedFactors]
  ring

theorem raw_suppression (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (hz : rawF a f (s.geometry p.safe.widths).D (rank_eq a) (pack a x) ≠ 0)
    (h : let g := s.geometry p.safe.widths
         p.bandActual s.U x ≤
            exp (-(10^9)*Iterated.price (a:=a) (g.deleted x) +
              (p.residualCost s.U x - p.gain s.U x)/2) * p.bandReference s.U x)
    (k : p.Remaining s x) :
    let g := s.geometry p.safe.widths
    ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
      exp (-8*Iterated.price (a:=a) (g.deleted x)) * ‖modified s p.safe.widths x‖ := by
  intro g
  apply le_of_mul_le_mul_right _ (p.paid_pos s.U x hf reg hz)
  refine (p.density_reduced s x hf reg h).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k
    (norm_nonneg _)) (exp_pos _).le).trans_eq ?_
  rw [modifiedFactors_eq, mul_assoc (exp ((10^9-8)*_)),← mul_assoc,← Real.exp_add,
    show ∀ u : ℝ, -(10^9)*u+(10^9-8)*u = -8*u by intro u;ring]
  ring

end PreparedColumn

theorem raw_uniform (R : ℝ) (hR : 10^15 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ p : PreparedColumn a f R, ∀ s : Solution a f R,
      let g := s.geometry p.safe.widths
      ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
      ‖rawF a f g.D (rank_eq a) (pack a x)‖ * p.paid s.U x ≤
        exp (-(10^9)*Iterated.price (a:=a) (g.deleted x)) *
          (p.adjustedFactors s x * ‖powerTerm s p.safe.widths x‖) := by
  obtain ⟨m,H⟩ := band_uniform R hR
  refine ⟨m,?_⟩
  intro b hm y hy reg p s
  filter_upwards [H b hm y hy reg p s.U] with x hx
  exact fun he => p.density_reduced s x hy reg (hx he)

#print axioms PreparedColumn.savedFactors_eq
#print axioms PreparedColumn.density_reduced
#print axioms PreparedColumn.raw_suppression
#print axioms raw_uniform
end OPAC038.Torus.Iterated.Fitted.Outside

