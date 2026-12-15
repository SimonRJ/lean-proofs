import OutsideDefect
import SpinIntegralPair
import SpinTelescope

/-!
# A sufficient analytic statement and the cofinal quantifiers

The input below is an explicit obligation, not an axiom. No result in
this file supplies an inhabitant of UniformContour. A single cutoff M₀
and a single constant C must work before selecting the fitted sample.
-/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
open scoped ComplexConjugate
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {c C : ℝ}

/-- Inputs at a nonzero exterior point. β is the affine slope of
the top variation. The reflection identity is needed at ±1 only. -/
def Geometry.AnalyticAt (g : Geometry a) (f : ℕ → ℕ) (c : ℝ) (x : Circles a) : Prop :=
  ∃ (L : LogPairs a) (P : Index a → ℂ) (E β z : ℂ) (t A : ℝ),
    (∀ i v w, v ∈ deletedIn a (g.deleted x) i ∨ w ∈ deletedIn a (g.deleted x) i →
       ‖L i v w‖ ≤ 1/2) ∧
    (∀ i, ‖P i‖ ≤ (g.records x i).fluct / 4608) ∧
    ‖E‖ ≤ g.fluctTotal x / 4608 ∧
    z - β = conj (z + β) ∧
    ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
      exp (-8 * Iterated.price (a:=a) (g.deleted x)) * A ∧
    A = c * g.Wret x *
      ‖Complex.exp (β*t + ((g.Gsq x/2:ℝ):ℂ) + (∑ i, P i) + E - defect a (g.deleted x) L)‖

def Geometry.AnalyticOutside (g : Geometry a) (f : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
    rawF a f g.D (rank_eq a) (pack a x) ≠ 0 →
    (∀ i, Function.Injective (x i)) → g.AnalyticAt f c x

theorem Geometry.padded_of_analytic (g : Geometry a)
    (tie : Tied g.D g.scales) (hc : 0 < c) (h : g.AnalyticOutside f c) :
    g.Padded f c := by
  apply g.padded_of_distinct tie hc.le
  unfold Geometry.AnalyticOutside at h
  filter_upwards [h] with x hx
  intro he hz hi
  obtain ⟨L,P,E,β,z,t,A,hL,hP,hE,hzβ,loss,idA⟩ := hx he hz hi
  exact g.equation29 x hc.le L hL P E β t hP hE (Spin.Rectangle.reflection hzβ).2 A loss idA

/-- This sufficient condition asks only about fitted samples beyond
one threshold and only profiles regular for the sample already chosen.
The sample bounds match calibrated_samples. -/
def UniformContour : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M →
    Small a (chargeConstant C) → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
    ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∃ (g : Geometry a) (c : ℝ) (p : Pieces a), g.Floors ∧ g.D.Small ∧
        Tied g.D g.scales ∧ Slices f g.D C g.L g.t c g.scales p ∧ g.AnalyticOutside f c

theorem padded_of_uniform (h : UniformContour) : PaddedEstimates := by
  obtain ⟨C,hC,m,H⟩ := h
  refine ⟨C,hC,?_⟩
  intro b q
  obtain ⟨a,hn,hu,_,_,sm,bd⟩ :=
    calibrated_samples (chargeConstant C) (charge_pos hC) (max b (m*m+m+1)) q
  have hm : m ≤ a.M := by
    by_contra! bad
    have hs := a.S.toSampling.upperSquare
    have ht := Nat.mul_le_mul bad.le bad.le
    omega
  refine ⟨a,(le_max_left _ _).trans hn,hu,?_⟩
  intro f hf reg
  obtain ⟨g,c,p,lb,size,tie,sl,out⟩ := H a hm sm bd f hf reg
  exact ⟨g,c,p,lb,size,tie,sl,g.padded_of_analytic tie sl.scale out⟩

theorem winning_of_uniform (h : UniformContour) :
    (∀ b : ℕ, ∃ n ≥ b, OPAC038.Schur.Winning n) ∧ ¬Reduction.EventualMaximum :=
  winning_of_padded (padded_of_uniform h)

#print UniformContour
#print winning_of_uniform
#print axioms Geometry.padded_of_analytic
#print axioms padded_of_uniform
#print axioms winning_of_uniform
end OPAC038.Torus.Iterated.Fitted.Outside

