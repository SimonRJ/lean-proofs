import QuantSavedKernel
import QuantDefect
import QuantExteriorIdentity
import FittedConstruction

/-! The exterior comparison after the change of list. The retained
Vandermonde may vanish. All comparisons are multiplicative, including
the case of an empty retained set in any number of blocks. -/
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
variable {R C : ℝ} {g : Geometry a} {x : Circles a}

theorem Kernels.real_bound {H : Finset (Index a) → ℂ}
    (d : Kernels g x (C * step a.M) H) (hc : 0 < C) (sm : Small a (chargeConstant C)) :
    (H univ - H ∅).re ≤ g.fluctTotal x / 2304 := by
  obtain ⟨h,k⟩ := d.slices
  let P := fun i => H {i} - H ∅
  have b := g.slice_sum x P (H univ - H ∅ - ∑ i, P i)
    (fun i => (h i).trans (Geometry.fluct_coeff hc sm _ (g.records x i).fluct_nn))
    (k.trans (Geometry.fluct_coeff hc sm _ (g.all_fluct x)))
  rw [Complex.sub_re (H univ - H ∅) _] at b
  linarith only [b]

variable (s : Solution a f R) (w : Widths a f R) (x : Circles a)

/-- A masked action with its affine and trace-square terms removed.
Only the difference between the two endpoints matters. -/
def Expansion (b : ℝ) (base : ℂ) : Prop :=
  let g := s.geometry w
  ∃ (t : ℝ) (H : Finset (Index a) → ℂ),
    action s w x = base + s.slope (first a)*t + ((g.Gsq x/2:ℝ):ℂ) + (H univ - H ∅) ∧
    Nonempty (Kernels g x b H)

theorem action_bound {base : ℂ} (hc : 0 < C) (sm : Small a (chargeConstant C))
    (e : Expansion s w x (C * step a.M) base) :
    let g := s.geometry w
    (action s w x - defect a (g.deleted x) (s.pairLogs w x)).re ≤
      (3/50)*Iterated.price (a:=a) (g.deleted x) + base.re +
      (g.Gsq x/2 + g.fluctTotal x/2304) := by
  intro g
  obtain ⟨t,H,h,⟨d⟩⟩ := e
  have q := s.saved_correction w x t
  rw [Complex.norm_exp,Real.exp_le_exp] at q
  rw [h]
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re] at q ⊢
  have r := d.real_bound hc sm
  rw [Complex.sub_re] at r
  unfold g
  linarith only [q,r]

theorem modified_bound (p : PreparedColumn a f R) {base : ℂ}
    (hc : 0 < C) (sm : Small a (chargeConstant C))
    (e : Expansion s w x (C * step a.M) base) :
    let g := s.geometry w
    ‖modified s w x‖ ≤ exp ((3/50)*Iterated.price (a:=a) (g.deleted x)) *
      (pref a f * exp base.re * g.paddedProduct x) := by
  intro g
  have hp := pref_pos w
  rw [modified_identity s w x p.safe p.cost,norm_mul,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,
    abs_of_nonneg (g.retained_nonneg x),Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (action_bound s w x hc sm e))
    (mul_nonneg hp.le (g.retained_nonneg x))).trans ?_
  rw [Real.exp_add,Real.exp_add]
  convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (g.product_lower x)
    (mul_pos hp (exp_pos base.re)).le)
    (exp_pos ((3/50)*Iterated.price (a:=a) (g.deleted x))).le using 1
  <;> ring

/-- Equation (29) at a point. The precise deleted-coordinate cost permits
a loss coefficient 353/50 on the raw product. -/
theorem pointwise (p : PreparedColumn a f R) {base : ℂ}
    (hc : 0 < C) (sm : Small a (chargeConstant C))
    (e : Expansion s w x (C * step a.M) base)
    (loss : let g := s.geometry w
            ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
              exp (-(353/50)*Iterated.price (a:=a) (g.deleted x)) * ‖modified s w x‖) :
    let g := s.geometry w
    ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
      exp (-7*Iterated.price (a:=a) (g.deleted x)) * (pref a f * exp base.re * g.paddedProduct x) := by
  intro g
  refine loss.trans ((mul_le_mul_of_nonneg_left (modified_bound s w x p hc sm e)
    (exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc,← Real.exp_add,show ∀ b : ℝ, -(353/50)*b+3/50*b = -7*b by intro b;ring]

#print axioms Kernels.real_bound
#print axioms action_bound
#print axioms modified_bound
#print axioms pointwise
end Saved
end OPAC038.Torus.Iterated.Fitted.Outside

