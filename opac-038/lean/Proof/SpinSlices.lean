import SpinCenter

/-!
# From uncentred slices to the logarithmic comparison

The input consists of the exact uncentred identity and the four sizes
from the local Taylor estimates. The top slice is absorbed in the
residual. A single constant works across all blocks and samples. The
Jacobian correction is only assumed to be close to one.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
open scoped ComplexConjugate
namespace OPAC038.Torus.Iterated.Fitted.Spin
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
open PhaseSum Compact.Slice Tilt.Growth

variable {a : Sample} {D : Angles a} {s : Fin (tail a) → ℝ} {C L t c : ℝ}
variable {p : Pieces a} {f : ℕ → ℕ}

def Ysq (a : Sample) (L : ℝ) (i : Fin (blocks a)) (x : Coord a i) : ℝ :=
  1152 * coordinateEnvelope (dim a) (first a) L i x

theorem Ysq_nonneg (a : Sample) (L : ℝ) (i : Fin (blocks a)) (x : Coord a i) :
    0 ≤ Ysq a L i x := by
  unfold Ysq coordinateEnvelope
  apply mul_nonneg (by norm_num)
  split <;> exact envelope_nonneg _ _ _

def chargeConstant (C : ℝ) := 500000*1152*C

theorem charge_pos (hc : 0 < C) : 0 < chargeConstant C := by
  unfold chargeConstant
  positivity

def sliceScale (c L : ℝ) (p : Pieces a) : ℝ :=
  c * Real.exp (laterMean L p)

theorem sliceScale_pos (p : Pieces a) (L : ℝ) (hc : 0 < c) :
    0 < sliceScale c L p := mul_pos hc (Real.exp_pos _)

theorem laterOnly_bound (hc : 0 < C) (hp : ∀ i, i ≠ first a →
    ∀ x ∈ cube (dim a i) L, ‖p i x‖ ≤ C * step a.M * Ysq a L i x)
    (i : Fin (blocks a)) (x : Coord a i) :
    ‖laterOnly L p i x‖ ≤ u a (chargeConstant C) * coordinateEnvelope (dim a) (first a) L i x := by
  have sp := (step_small (Tilt.Saddle.initial a.h) a.S.toSampling).1
  have rhs : 0 ≤ u a (chargeConstant C) * coordinateEnvelope (dim a) (first a) L i x := by
    apply mul_nonneg (mul_pos (charge_pos hc) sp).le
    unfold coordinateEnvelope
    split <;> exact envelope_nonneg _ _ _
  by_cases h : i = first a
  · simpa only [laterOnly,if_pos h, Pi.zero_apply, norm_zero] using rhs
  by_cases b : x ∈ cube (dim a i) L
  · rw [laterOnly, if_neg h, Set.indicator_of_mem b]
    refine (hp i h x b).trans ?_
    have d := mul_nonneg (mul_pos hc sp).le (Ysq_nonneg a L i x)
    unfold u chargeConstant Ysq at *
    linarith only [d]
  · simpa only [laterOnly,if_neg h,Set.indicator_of_not_mem b,norm_zero] using rhs

theorem budget_lower (hc : 0 < C) (a : Sample) (L : ℝ) (z : Product a) :
    500000 * (C * step a.M ^ 2) * (1 + ∑ i, Ysq a L i (z i)) ≤
      budget a (chargeConstant C) L z := by
  have b : 1 ≤ blocks a := Nat.succ_le_of_lt
    (lt_of_le_of_lt (Nat.zero_le _) (first a).isLt)
  have count : (1:ℝ) ≤ blocks a := by exact_mod_cast b
  have r := mul_le_mul_of_nonneg_left count (show 0 ≤ C * step a.M ^ 2 by positivity)
  unfold budget err chargeConstant Ysq
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [r,show 0 ≤ C * step a.M ^ 2 by positivity]

theorem paid_slices (hc : 0 < C) (z : Product a) {X E e : ℂ}
    (top : ‖X‖ ≤ C * step a.M ^ 2 * Ysq a L (first a) (z (first a)))
    (mixed : ‖E‖ ≤ C * step a.M ^ 2 * ∑ i, Ysq a L i (z i))
    (jac : ‖e‖ ≤ C * step a.M ^ 2) :
    100001 * ‖X+E‖ + 150002 * ‖e‖ ≤ budget a (chargeConstant C) L z := by
  have h := mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f:=fun i => Ysq a L i (z i)) (fun i _ => Ysq_nonneg a L i (z i))
      (mem_univ (first a))) (show 0 ≤ C * step a.M ^ 2 by positivity)
  apply le_trans _ (budget_lower hc a L z)
  linarith only [norm_add_le X E, top, mixed, jac, h, norm_nonneg e, norm_nonneg E]


/-- All equalities are before centring and taking logarithms of the residual.
    The scalar c contains the aligned density, the exponential at the reference
    laws and the powers of the within-block angular scales. -/
structure Slices (f : ℕ → ℕ) (D : Angles a) (C L t c : ℝ)
    (s : Fin (tail a) → ℝ) (p : Pieces a) : Prop where
  positive : 0 < C
  scale : 0 < c
  small : C * step a.M ^ 2 ≤ 1/2
  cont : ∀ i, i ≠ first a → ContinuousOn (p i) (cube (dim a i) L)
  reflection : ∀ i, i ≠ first a →
    ∀ x ∈ cube (dim a i) L, p i (-x) = conj (p i x)
  later : ∀ i, i ≠ first a →
    ∀ x ∈ cube (dim a i) L, ‖p i x‖ ≤ C * step a.M * Ysq a L i x
  split : ∀ z, active D L t z → ∃ X E e : ℂ,
    quotient f D t s (coords a (byBlock a) z).2 (coords a (byBlock a) z).1 =
        (c:ℂ) * Complex.exp (laterSum p z + X + E) * (1+e) ∧
    ‖X‖ ≤ C * step a.M ^ 2 * Ysq a L (first a) (z (first a)) ∧
    ‖E‖ ≤ C * step a.M ^ 2 * ∑ i, Ysq a L i (z i) ∧
    ‖e‖ ≤ C * step a.M ^ 2

theorem Slices.logEstimate (h : Slices f D C L t c s p) :
    LogEstimate f D (chargeConstant C) L t (sliceScale c L p) s (laterOnly L p) := by
  apply of_lifts (laterOnly_meas h.cont) (laterOnly_bound h.positive h.later)
  intro z hz
  obtain ⟨X,E,e,split,hX,hE,he⟩ := h.split z hz
  apply lifted_remainder (w:=X+E) (e:=e) _ (he.trans h.small) (paid_slices h.positive z hX hE he)
  simp only [diff, add_sub_cancel, split, meanPart_later h.reflection hz,
    sliceScale, Complex.ofReal_mul, Complex.ofReal_exp]
  have hc : (c:ℂ) ≠ 0 := by exact_mod_cast h.scale.ne'
  rw [mul_assoc (c:ℂ) (Complex.exp (laterMean L p : ℂ)),
      ← Complex.exp_add, add_sub_cancel,
      add_assoc (laterSum p z), Complex.exp_add (laterSum p z)]
  field_simp
  ring

#print axioms budget_lower
#print axioms paid_slices
#print axioms Slices.logEstimate
end OPAC038.Torus.Iterated.Fitted.Spin
