import QuantRateSeries
import QuantRateSavedAction
import QuantRatePaddedSlices
import QuantTransfer

/-! Pointwise expansion at the central reference. Only the slice estimates
are needed here. No auxiliary joint kernel representation is assumed. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

open ExteriorProduct
variable {R C : ℝ}

namespace Solution
variable (s : Solution a f R) (w : Widths a f R) (x : Circles a)

def expanded (C : ℝ) : Prop :=
  let g := s.geometry w
  ∃ (P : Index a → ℂ) (E : ℂ),
    (∀ i, ‖P i‖ ≤ C * step a.M * (g.records x i).fluct) ∧
    ‖E‖ ≤ C * step a.M * g.fluctTotal x ∧
    action s w x = Formula.referenceAction f s.U +
      s.slope (first a) * (((N a:ℝ) * (g.firstData x).trace:ℝ):ℂ) +
      (((g.Gsq x/2:ℝ):ℂ) + (∑ i, P i) + E)

theorem expanded_bound (hc : 0 < C) (sm : Small a (chargeConstant C))
    (e : s.expanded w x C) :
    let g := s.geometry w
    (action s w x - defect a (g.deleted x) (s.pairLogs w x)).re ≤
      (3/50)*Iterated.price (a:=a) (g.deleted x) + (Formula.referenceAction f s.U).re +
      (g.Gsq x/2 + g.fluctTotal x/2304) := by
  intro g
  obtain ⟨P,E,hP,hE,h⟩ := e
  have q := s.saved_correction w x ((N a:ℝ) * (g.firstData x).trace)
  have r := g.slice_sum x P E
    (fun i => (hP i).trans (Geometry.fluct_coeff hc sm _ (g.records x i).fluct_nn))
    (hE.trans (Geometry.fluct_coeff hc sm _ (g.all_fluct x)))
  rw [Complex.norm_exp,Real.exp_le_exp] at q
  rw [h]
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re] at q ⊢
  unfold g at *
  linarith only [q,r]

theorem modified_le (p : PreparedColumn a f R) (hc : 0 < C) (sm : Small a (chargeConstant C))
    (e : s.expanded w x C) :
    let g := s.geometry w
    ‖modified s w x‖ ≤ exp ((3/50)*Iterated.price (a:=a) (g.deleted x)) *
      (normalization f s.U * g.paddedProduct x) := by
  intro g
  have hp := pref_pos w
  rw [Saved.modified_norm s w p x,← Complex.sub_re]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (s.expanded_bound w x hc sm e))
    (mul_nonneg hp.le (g.retained_nonneg x))).trans ?_
  rw [Real.exp_add,Real.exp_add,normalization]
  convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (g.product_lower x)
    (mul_pos hp (exp_pos (Formula.referenceAction f s.U).re)).le)
    (exp_pos ((3/50)*Iterated.price (a:=a) (g.deleted x))).le using 1
  <;> ring

def suppression : Prop :=
  let g := s.geometry w
  ∀ᵐ y : Circles a, pack a y ∈ g.coreᶜ →
    rawF a f g.D (rank_eq a) (pack a y) ≠ 0 → (∀ i, Function.Injective (y i)) →
    ‖rawF a f g.D (rank_eq a) (pack a y)‖ ≤
      exp (-8*Iterated.price (a:=a) (g.deleted y)) * ‖modified s w y‖

theorem exterior_of_suppression (p : PreparedColumn a f R)
    (e : ∀ y, s.expanded w y C) (h : s.suppression w) :
    s.Exterior w C (normalization f s.U) := by
  unfold Exterior
  unfold suppression at h
  dsimp only at h ⊢
  filter_upwards [h] with y hy
  intro he hz hi
  obtain ⟨P,E,hP,hE,act⟩ := e y
  refine ⟨P,E,hP,hE,(hy he hz hi).trans_eq ?_⟩
  rw [Saved.modified_norm s w p y,act,normalization]
  simp only [Complex.add_re,pure_trace (s.pureSlope _),Complex.ofReal_re]
  rw [show ∀ b q r t u : ℝ, b + 0 + (q+r+t) - u = b + (q+r+t-u) by intros;ring, Real.exp_add]
  ring

end Solution

theorem expansion_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (p : PreparedColumn a f R) (s : Solution a f R),
        ∀ D : ℝ, C ≤ D → ∀ x : Circles a, s.expanded p.safe.widths x D := by
  obtain ⟨L,hL,m,H⟩ := PaddedLog.slices_uniform R hR
  obtain ⟨n,G⟩ := controls_uniform R hR
  obtain ⟨t,T⟩ := fitted_domain (1000*R) (by linarith)
  refine ⟨L,hL,m+n+t,?_⟩
  intro b hm g hg reg p s D le x
  let w := p.safe.widths
  have c := G b (by omega) g hg reg p
  have d := T b (by omega) (Bands.sharp_rank b) g hg reg
  have a₁ := mul_le_mul_of_nonneg_right le (step_range b).1.le
  obtain ⟨P,E,hP,hE,e⟩ := H b (by omega) g hg reg s w x
  refine ⟨P,E,fun i => (hP i).trans (mul_le_mul_of_nonneg_right a₁
    ((s.geometry w).records x i).fluct_nn),
    hE.trans (mul_le_mul_of_nonneg_right a₁ ((s.geometry w).all_fluct x)),?_⟩
  rw [Formula.saved_action s w c d x,e]

#print axioms Solution.expanded_bound
#print axioms Solution.modified_le
#print axioms Solution.exterior_of_suppression
#print axioms expansion_uniform
end OPAC038.Torus.Iterated.Fitted.Outside

