import EmpiricalSlices

/-!
# From bivariate series on the actual block lists to Spin.Slices

The leading axes of a kernel need no estimates. Both moments have
mass zero. At the first block the missing coordinate is restored with
trace zero before computing moments and the reference law.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
open scoped ComplexConjugate
namespace OPAC038.Torus.Iterated.Fitted.Spin
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
open PhaseSum Compact.Slice Tilt.Growth

variable {a : Sample} {D : Angles a} {s : Fin (tail a) → ℝ} {C L t : ℝ} {f : ℕ → ℕ}

namespace Empirical

def fluctAt (a : Sample) (L : ℝ) (i : Block a) (x : Coord a i) : ℕ → ℂ :=
  if i = first a then
    KernelPair.fluct (Compact.Powers.gaussian (dim a i + 1) (3*L)) L (restorePair (0,x))
  else KernelPair.fluct (Compact.Powers.gaussian (dim a i) (3*L)) L x

theorem fluctAt_zero (a : Sample) (L : ℝ) (i : Block a) (x : Coord a i) :
    fluctAt a L i x 0 = 0 := by
  unfold fluctAt
  split <;> rfl

theorem fluct_norm {n : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) (x : Fin n → ℝ) :
    let A := KernelPair.fluct (Compact.Powers.gaussian n (3*L)) L x
    Summable (KernelPair.mass L A) ∧
      KernelPair.Y L A = Real.sqrt (1152 * PhaseSum.envelope n L x) := by
  haveI := rank_probability hn hL hn
  have hz := Compact.Powers.gaussian_pos hn (by linarith : 1 ≤ 3*L) n
  have hl : 0 < L := by linarith
  let A := KernelPair.fluct (Compact.Powers.gaussian n (3*L)) L x
  refine ⟨KernelPair.fluct_summable hz hl x,?_⟩
  change KernelPair.Y L A = _
  unfold PhaseSum.envelope
  rw [← KernelPair.fluct_Y hz hl x]
  change KernelPair.Y L A = Real.sqrt (1152 * ((KernelPair.Y L A)^2/1152))
  rw [show 1152 * ((KernelPair.Y L A)^2/1152) = KernelPair.Y L A ^ 2 by ring]
  exact (Real.sqrt_sq (tsum_nonneg (KernelPair.mass_nonneg hl A))).symm

theorem fluctAt_norm (hL : 1 ≤ L) (i : Block a) (x : Coord a i) :
    Summable (KernelPair.mass L (fluctAt a L i x)) ∧
      KernelPair.Y L (fluctAt a L i x) = Real.sqrt (Ysq a L i x) := by
  unfold fluctAt Ysq coordinateEnvelope
  by_cases h : i = first a
  · rw [if_pos h, if_pos h]
    exact fluct_norm (Nat.succ_pos _) hL (restorePair (0,x))
  · rw [if_neg h, if_neg h]
    exact fluct_norm (dim_pos a i h) hL x

/-- A single difference is represented by a bivariate kernel against
the two indicated moment fluctuations. The parameters may depend
on the location and on the subset of other blocks already changed. -/
def Represented (L K : ℝ) (i j : Block a) (x : Coord a i) (y : Coord a j) (u : ℂ) : Prop :=
  ∃ c : ℕ → ℕ → ℂ, (∀ p q, 0 < p → 0 < q → ‖c p q‖ ≤ 4*K/(4*L)^(p+q)) ∧
    u = ∑' pq, KernelPair.term c (fluctAt a L i x) (fluctAt a L j y) pq

variable {K : ℝ} {i j : Block a} {x : Coord a i} {y : Coord a j} {u : ℂ}

theorem Represented.bound (h : Represented L K i j x y u) (hL : 1 ≤ L) (hK : 0 ≤ K) :
    ‖u‖ ≤ K * (Real.sqrt (Ysq a L i x) * Real.sqrt (Ysq a L j y)) := by
  obtain ⟨c,hc,rfl⟩ := h
  obtain ⟨sa,ea⟩ := fluctAt_norm hL i x
  obtain ⟨sb,eb⟩ := fluctAt_norm hL j y
  have h := (KernelPair.bound (by linarith : 0 < L) (by positivity : 0 ≤ 4*K)
    (fluctAt_zero a L i x) (fluctAt_zero a L j y) sa sb hc).2
  rw [ea,eb,show 4*K/4 = K by ring] at h
  exact h

theorem Represented.diagonal (h : Represented L K i i x x u) (hL : 1 ≤ L) (hK : 0 ≤ K) :
    ‖u‖ ≤ K * Ysq a L i x := by
  have b := h.bound hL hK
  rw [← sq,Real.sq_sqrt (Ysq_nonneg _ _ _ _)] at b
  exact b
end Empirical

open Empirical

/-- Local series identities and the raw quotient identity. The hypotheses
contain neither estimates on the norm of a summed series nor any global
mixed-error estimate. -/
structure SeriesJet (f : ℕ → ℕ) (D : Angles a) (C L t : ℝ) (s : Fin (tail a) → ℝ) where
  H : Functional a
  pref : ℝ
  positive : 0 < pref
  width : 1 ≤ L
  cont : ∀ i, i ≠ first a → ContinuousOn (H {i}) (domain a L)
  reflect : ∀ I z, H I (-z) = conj (H I z)
  top : ∀ z, active D L t z →
    Represented L (C * step a.M ^ 2) (first a) (first a) (z (first a)) (z (first a))
      (H {first a} (single (first a) (z (first a))) - H ∅ 0)
  later : ∀ i, i ≠ first a → ∀ x ∈ cube (dim a i) L,
    Represented L (C * step a.M) i i x x (H {i} (single i x) - H ∅ 0)
  K : ℝ
  nn : 0 ≤ K
  rate : ((blocks a : ℝ)-1) * K/2 ≤ C * step a.M ^ 2
  pair : ∀ z, active D L t z → ∀ (i j : Block a) (I : Finset (Block a)),
    i ≠ j → i ∉ I → j ∉ I →
      Represented L K i j (z i) (z j)
        (Rectangle.inc (masked H z) i (insert j I) - Rectangle.inc (masked H z) i I)
  formula : ∀ z, active D L t z → ∃ d : Fin (topDim a+1) → ℂ,
    (∀ i, ‖d i‖ ≤ C * step a.M ^ 2 / 2) ∧
    quotient f D t s (coords a (byBlock a) z).2 (coords a (byBlock a) z).1 =
      (pref : ℂ) * Complex.exp (H univ z) * Empirical.jac d

namespace SeriesJet
variable (j : SeriesJet f D C L t s)

def toJet (hc : 0 < C) : EmpiricalJet f D C L t s where
  H := j.H
  pref := j.pref
  positive := j.positive
  width := le_trans zero_le_one j.width
  cont := j.cont
  reflect := j.reflect
  top z hz := (j.top z hz).diagonal j.width (by positivity)
  later i hi x hx := (j.later i hi x hx).diagonal j.width
    (mul_nonneg hc.le (step_small (Tilt.Saddle.initial a.h) a.S.toSampling).1.le)
  K := j.K
  nn := j.nn
  rate := j.rate
  pair z hz i k I hne hi hk := (j.pair z hz i k I hne hi hk).bound j.width j.nn
  formula := j.formula

def scalar : ℝ := j.pref * Real.exp (j.H ∅ 0).re
def pieces : Pieces a := fun i x => j.H {i} (single i x) - j.H ∅ 0

theorem slices (hc : 0 < C) (sm : Small a (chargeConstant C)) :
    Slices f D C L t j.scalar s j.pieces :=
  (j.toJet hc).slices hc sm

#print axioms Empirical.fluctAt_norm
#print axioms Empirical.Represented.bound
#print axioms Empirical.Represented.diagonal
#print axioms slices
end SeriesJet
end OPAC038.Torus.Iterated.Fitted.Spin

