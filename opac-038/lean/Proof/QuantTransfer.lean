import QuantNumerical
import QuantSavedBound

/-! The fitted threshold already produces the full fixed-point solution.
Only central and exterior statements for that same solution enter here.
The affine term and the defect are eliminated by the verified identities. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

namespace Saved
open ExteriorProduct
variable {C R : ℝ} (s : Solution a f R) (w : Widths a f R)

theorem modified_norm (p : PreparedColumn a f R) (x : Circles a) :
    let g := s.geometry w
    ‖modified s w x‖ = pref a f * g.Wret x *
      exp ((action s w x).re - (defect a (g.deleted x) (s.pairLogs w x)).re) := by
  intro g
  rw [modified_identity s w x p.safe p.cost,norm_mul,norm_mul,Complex.norm_exp,
    Complex.sub_re,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pref_pos w),
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (g.retained_nonneg x)]

theorem exterior (p : PreparedColumn a f R) {base : ℂ}
    (h : let g := s.geometry w
         ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
          rawF a f g.D (rank_eq a) (pack a x) ≠ 0 → (∀ i, Function.Injective (x i)) →
          Expansion s w x (C * step a.M) base ∧
          ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
           exp (-8*Iterated.price (a:=a) (g.deleted x)) * ‖modified s w x‖) :
    s.Exterior w C (pref a f * exp base.re) := by
  let g := s.geometry w
  unfold Solution.Exterior
  dsimp only at h ⊢
  filter_upwards [h] with x hx
  intro he hz hi
  obtain ⟨⟨t,H,act,⟨b⟩⟩,loss⟩ := hx he hz hi
  let P := fun i => H {i} - H ∅
  let E := H univ - H ∅ - ∑ i, P i
  refine ⟨P,E,b.slices.1,b.slices.2,loss.trans_eq ?_⟩
  rw [modified_norm s w p x,act,
    show H univ - H ∅ = (∑ i,P i) + E by unfold E;ring]
  simp only [Complex.add_re,pure_trace (s.pureSlope _),Complex.ofReal_re]
  rw [show ∀ q r t u : ℝ, base.re + 0 + q + (r+t) - u =
        base.re + (q+r+t-u) by intros;ring,Real.exp_add]
  ring

/-- The remaining estimates use the fixed positive prefactor of the physical
product. No numerical estimates or existence of a solution are inputs. -/
theorem uniform_of_expansion (hR : 10^6 ≤ R) (hc : 0 < C) (m : ℕ)
    (proofs : ∀ a : Sample, m ≤ a.M → Small a (chargeConstant C) →
      200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ p : PreparedColumn a f R, ∀ u : Solution a f R,
          let w := p.safe.widths
          let g := u.geometry w
          ∃ j : Spin.AnalyticJet f g.D C R (topTurns a f) g.scales,
            j.pref = pref a f ∧
            ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
              rawF a f g.D (rank_eq a) (pack a x) ≠ 0 → (∀ i, Function.Injective (x i)) →
              Expansion u w x (C * step a.M) (j.H ∅ 0) ∧
              ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
                exp (-8*Iterated.price (a:=a) (g.deleted x)) * ‖modified u w x‖) :
    UniformContour := by
  obtain ⟨n,h⟩ := displacement_uniform R hR
  refine ⟨C,hc,m+n,?_⟩
  intro a hm sm bd f hf reg
  obtain ⟨p,_,⟨u⟩⟩ := h a (by omega) bd f hf reg
  obtain ⟨j,hp,he⟩ := proofs a (by omega) sm bd f hf reg p u
  apply u.witnesses p.safe.widths hc sm j.toSeries
  change u.Exterior p.safe.widths C (j.pref * exp (j.H ∅ 0).re)
  rw [hp]
  exact exterior u p.safe.widths p he

#print axioms modified_norm
#print axioms exterior
#print axioms uniform_of_expansion
end Saved
end OPAC038.Torus.Iterated.Fitted.Outside

