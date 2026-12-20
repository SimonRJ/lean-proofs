import QuantSeriesLaw

/-! Concrete hypotheses using the empirical integral of a bounded holomorphic
    kernel, with no coefficient or power series assumption. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus
open scoped ComplexConjugate
namespace OPAC038.Torus.Iterated.Fitted.Spin
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
open PhaseSum Compact.Slice Tilt.Growth

variable {a : Sample} {D : Angles a} {s : Fin (tail a) → ℝ} {C L t : ℝ} {f : ℕ → ℕ}

open Empirical QuantSeries

def Paired (L K : ℝ) (i j : Block a) (x : Coord a i) (y : Coord a j) (u : ℂ) : Prop :=
  ∃ F : ℂ × ℂ → ℂ, QuantSeries.Disk L (4*K) F ∧ u = pairing L F i j x y

theorem Paired.represented {K : ℝ} {i j : Block a} {x : Coord a i} {y : Coord a j} {u : ℂ}
    (h : Paired L K i j x y u) (hl : 1 ≤ L) : Empirical.Represented L K i j x y u := by
  obtain ⟨F,hF,rfl⟩ := h
  exact hF.represented hl i j x y

structure AnalyticJet (f : ℕ → ℕ) (D : Angles a) (C L t : ℝ) (s : Fin (tail a) → ℝ) where
  H : Functional a
  pref : ℝ
  positive : 0 < pref
  width : 1 ≤ L
  cont : ∀ i, i ≠ first a → ContinuousOn (H {i}) (domain a L)
  reflect : ∀ I z, H I (-z) = conj (H I z)
  top : ∀ z, active D L t z →
    Paired L (C * step a.M ^ 2) (first a) (first a) (z (first a)) (z (first a))
      (H {first a} (single (first a) (z (first a))) - H ∅ 0)
  later : ∀ i, i ≠ first a → ∀ x ∈ cube (dim a i) L,
    Paired L (C * step a.M) i i x x (H {i} (single i x) - H ∅ 0)
  K : ℝ
  nn : 0 ≤ K
  rate : ((blocks a : ℝ)-1) * K/2 ≤ C * step a.M ^ 2
  pair : ∀ z, active D L t z → ∀ (i j : Block a) (I : Finset (Block a)),
    i ≠ j → i ∉ I → j ∉ I →
      Paired L K i j (z i) (z j)
        (Rectangle.inc (masked H z) i (insert j I) - Rectangle.inc (masked H z) i I)
  formula : ∀ z, active D L t z → ∃ d : Fin (topDim a+1) → ℂ,
    (∀ i, ‖d i‖ ≤ C * step a.M ^ 2 / 2) ∧
    quotient f D t s (coords a (byBlock a) z).2 (coords a (byBlock a) z).1 =
      (pref : ℂ) * Complex.exp (H univ z) * Empirical.jac d

namespace AnalyticJet
variable (j : AnalyticJet f D C L t s)

def toSeries : SeriesJet f D C L t s where
  H := j.H
  pref := j.pref
  positive := j.positive
  width := j.width
  cont := j.cont
  reflect := j.reflect
  top z hz := (j.top z hz).represented j.width
  later i hi x hx := (j.later i hi x hx).represented j.width
  K := j.K
  nn := j.nn
  rate := j.rate
  pair z hz i k I hne hi hk := (j.pair z hz i k I hne hi hk).represented j.width
  formula := j.formula

def scalar : ℝ := j.toSeries.scalar
def pieces : Pieces a := j.toSeries.pieces

theorem slices (hc : 0 < C) (sm : Small a (chargeConstant C)) :
    Slices f D C L t j.scalar s j.pieces :=
  j.toSeries.slices hc sm

#print axioms Paired.represented
#print axioms slices
end AnalyticJet
end OPAC038.Torus.Iterated.Fitted.Spin

