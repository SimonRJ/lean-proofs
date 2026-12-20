import OutsideScale
import OutsideTopScale
import OutsideLaterScale

/-! All Jacobians for changing real coordinates are discharged by the
scale floors. The only Jacobian in the remaining comparison is the
complex contour derivative already present in rawF. -/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Tilt Tilt.Sweep Tilt.Growth WindowLaw
variable {a : Sample} {f : ℕ → ℕ} {c C : ℝ}

namespace Geometry
variable (g : Geometry a)

def unscaled (J : Deleted a) : Marginal a :=
  Fin.cons (α:=fun i : Fin (a.tail.length+1) => T (width a i) → ℝ)
    (rawTopChoice g.D g.L g.t (1/2304) J)
    (fun i => rawLaterChoice a g.L (g.s i) (1/2304) J i)

def paddedProduct (x : Circles a) := ∏ i, g.unscaled (g.deleted x) i (x i)

def Floors : Prop :=
  1/(a.M:ℝ)^3 ≤ g.t ∧ ∀ i, 1/(a.M:ℝ)^3 ≤ g.s i

theorem unscaled_nn (J : Deleted a) (i : Index a) (x : T (width a i)) :
    0 ≤ g.unscaled J i x := by
  induction i using Fin.cases with
  | zero => exact rawTopChoice_nn g.D g.L g.t (1/2304) J x
  | succ i => exact rawLaterChoice_nonneg a g.L (g.s i) (1/2304) J i x

theorem unscaled_bound (lb : g.Floors) (J : Deleted a) (i : Index a) (x : T (width a i)) :
    g.unscaled J i x ≤ exp (fee a J i) * g.fullScale i * g.factors J i x := by
  induction i using Fin.cases with
  | zero =>
    have low := scale_floor a (List.get_mem a.fittedPlan.ks (first a)) lb.1
    exact rawTopChoice_le g.D J g.ht low x
  | succ i =>
    have hk : laterDim a i ∈ a.fittedPlan.ks :=
      (suffix_size a i).symm ▸ List.get_mem a.fittedPlan.ks i.succ
    exact rawLaterChoice_le (a:=a) J i (g.hs i) (scale_floor a hk (lb.2 i)) x

theorem volume_cost (lb : g.Floors) (hc : 0 ≤ c) (x : Circles a) :
    c * g.paddedProduct x ≤ exp (Iterated.price (a:=a) (g.deleted x)) * g.scale c * g.reference x :=
  g.pay_volume (g.deleted x) x c hc _ (fun i => g.unscaled_nn _ i (x i))
    (fun i => g.unscaled_bound lb _ i (x i))

def Padded (f : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
    ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
      exp (-7 * Iterated.price (a:=a) (g.deleted x)) * (c * g.paddedProduct x)

theorem saving (lb : g.Floors) (hc : 0 ≤ c) (h : g.Padded f c) : g.Saving f c := by
  filter_upwards [h] with x hx
  intro he
  refine (hx he).trans ((mul_le_mul_of_nonneg_left (g.volume_cost lb hc x) (exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc,← mul_assoc,← exp_add,show ∀ w : ℝ, -7*w+w = -6*w by intro w;ring]

/-- Pointwise hypotheses separately comparing the original and padded
densities. The auxiliary value can be chosen independently at each point.
Neither logarithms at zeros nor positive lower bounds on the padded weight
are required. -/
def TwoBounds (f : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
    let w := Iterated.price (a:=a) (g.deleted x)
    ∃ A : ℝ, ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤ exp (-8*w) * A ∧
      A ≤ exp w * (c * g.paddedProduct x)

theorem padded (h : g.TwoBounds f c) : g.Padded f c := by
  filter_upwards [h] with x hx
  intro he
  obtain ⟨A,l,r⟩ := hx he
  refine l.trans ((mul_le_mul_of_nonneg_left r (exp_pos _).le).trans_eq ?_)
  rw [← mul_assoc,← exp_add,show ∀ w : ℝ, -8*w+w = -7*w by intro w;ring]

theorem integrated_padded {p : Pieces a} (sl : Slices f g.D C g.L g.t c g.scales p)
    (sm : Small a (chargeConstant C)) (lb : g.Floors) (h : g.Padded f c) :
    (∫ z in g.coreᶜ, ‖rawF a f g.D (rank_eq a) z‖) ≤
      2/(a.M:ℝ)^2 * g.mass (sliceScale c g.L p) :=
  g.uncentred_tail sl sm (g.saving lb sl.scale.le h)

end Geometry

/-- Purely local equalities and inequalities on cofinal fitted samples.
This is an outstanding hypothesis, not a construction. -/
def PaddedEstimates : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ b q : ℕ, ∃ a : Sample, b ≤ a.n ∧ q ≤ a.u ∧
    ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∃ (g : Geometry a) (c : ℝ) (p : Pieces a), g.Floors ∧ g.D.Small ∧
        Tied g.D g.scales ∧ Slices f g.D C g.L g.t c g.scales p ∧ g.Padded f c

theorem reduce_padded (h : PaddedEstimates) : LocalEstimates := by
  obtain ⟨C,hc,choose⟩ := h
  refine ⟨C,hc,?_⟩
  intro b q
  obtain ⟨a,n,u,F⟩ := choose b q
  refine ⟨a,n,u,?_⟩
  intro f hf reg
  obtain ⟨g,c,p,lb,small,tie,sl,h⟩ := F f hf reg
  exact ⟨g,c,p,small,tie,sl,g.saving lb sl.scale.le h⟩

theorem winning_of_padded (h : PaddedEstimates) :
    (∀ b : ℕ, ∃ n ≥ b, OPAC038.Schur.Winning n) ∧ ¬Reduction.EventualMaximum :=
  winning_of_local_estimates (reduce_padded h)
#print axioms Geometry.unscaled_bound
#print axioms Geometry.volume_cost
#print axioms Geometry.padded
#print axioms Geometry.integrated_padded
#print axioms winning_of_padded

end OPAC038.Torus.Iterated.Fitted.Outside

