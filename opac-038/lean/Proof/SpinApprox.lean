import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import SpinFactor

/-!
# A relative estimate suffices for the exact complex factorisation

On the open core divide the regularised density by the proposed centred
exponential. A small relative error on this quotient has a canonical
logarithm; no choice of argument or continuity across a collision is
required. The logarithmic correction is set to zero elsewhere.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Spin
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character Reflection EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {r n : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}

open PhaseSum

variable {a : Sample} {D : Angles a} {s : Fin (tail a) → ℝ} {B L t c : ℝ}

abbrev Pieces (a : Sample) := (i : Fin (blocks a)) → Coord a i → ℂ

def meanPart (D : Angles a) (L t : ℝ) (p : Pieces a) (z : Product a) : ℂ :=
  ∑ i, centre (coordinateLaw (dim a) (first a) (traceRegion D t) L i) (p i) (z i)

theorem mean_measurable (D : Angles a) (L t : ℝ) {p : Pieces a}
    (hp : ∀ i, Measurable (p i)) : Measurable (meanPart D L t p) := by
  unfold meanPart centre
  exact Finset.measurable_sum _ (fun i _ => ((hp i).comp (measurable_pi_apply i)).sub
    measurable_const)

def budget (a : Sample) (B L : ℝ) (z : Product a) :=
  ∑ i, err a B * (coordinateEnvelope (dim a) (first a) L i (z i) + 180)

theorem budget_nonneg (a : Sample) (hb : 0 < B) (L : ℝ) (z : Product a) :
    0 ≤ budget a B L z := by
  apply Finset.sum_nonneg
  intro i _
  have e : 0 ≤ err a B := by unfold err; positivity
  apply mul_nonneg e
  apply add_nonneg _ (by norm_num)
  unfold coordinateEnvelope
  split <;> exact envelope_nonneg _ _ _

def active (D : Angles a) (L t : ℝ) (z : Product a) :=
  let xy := coords a (byBlock a) z
  (∀ k, |xy.2 k| < L) ∧ xy.1 ∈ traceRegion D t ∧ vand a z ≠ 0

def diff (f : ℕ → ℕ) (D : Angles a) (L t c : ℝ) (s : Fin (tail a) → ℝ)
    (p : Pieces a) (z : Product a) : ℂ :=
  let xy := coords a (byBlock a) z
  quotient f D t s xy.2 xy.1 / ((c:ℂ) * Complex.exp (meanPart D L t p z)) - 1

def relError (f : ℕ → ℕ) (D : Angles a) (L t c : ℝ) (s : Fin (tail a) → ℝ)
    (p : Pieces a) : Product a → ℂ :=
  {z | active D L t z}.indicator (diff f D L t c s p)

structure Estimate (f : ℕ → ℕ) (D : Angles a) (B L t c : ℝ)
    (s : Fin (tail a) → ℝ) (p : Pieces a) : Prop where
  meas : ∀ i, Measurable (p i)
  measurable : Measurable (relError f D L t c s p)
  local_error : ∀ i x, ‖p i x‖ ≤ u a B * coordinateEnvelope (dim a) (first a) L i x
  relative : ∀ z, active D L t z → ‖diff f D L t c s p z‖ ≤ 1/2 ∧
    150002 * ‖diff f D L t c s p z‖ ≤ budget a B L z

variable {p : Pieces a}

theorem Estimate.control (h : Estimate f D B L t c s p) (hb : 0 < B) (z : Product a) :
    ‖relError f D L t c s p z‖ ≤ 1/2 ∧
    150002 * ‖relError f D L t c s p z‖ ≤ budget a B L z := by
  by_cases hz : active D L t z
  · rw [relError,Set.indicator_of_mem (show z ∈ {z | active D L t z} from hz)]
    exact h.relative z hz
  · rw [relError,Set.indicator_of_not_mem (show z ∉ {z | active D L t z} from hz),
      norm_zero,mul_zero]
    exact ⟨by norm_num,budget_nonneg a hb L z⟩

def Estimate.canonical (h : Estimate f D B L t c s p) (hb : 0 < B) (big : 10^6 ≤ L) :
    LocalLog a B L (traceRegion D t) where
  large := big
  slice := p
  Z := fun z => meanPart D L t p z + Complex.log (1 + relError f D L t c s p z)
  meas := h.meas
  measZ := (mean_measurable D L t h.meas).add (measurable_const.add h.measurable).clog
  local_error := h.local_error
  residual := by
    intro z
    change 100001 * ‖meanPart D L t p z + Complex.log (1 + relError f D L t c s p z)
      - meanPart D L t p z‖ ≤ budget a B L z
    rw [add_sub_cancel_left]
    obtain ⟨small,paid⟩ := h.control hb z
    linarith only [Complex.norm_log_one_add_half_le_self small,paid,
      norm_nonneg (relError f D L t c s p z)]

theorem Estimate.factors (h : Estimate f D B L t c s p) (hb : 0 < B)
    (big : 10^6 ≤ L) (hc : 0 < c) (tie : Tied D s)
    (hf : Profile a.n f) (h1 : 1 ≤ f 1) :
    Factors f D t s c (byBlock a) (h.canonical hb big) := by
  apply (factors_iff tie hf h1 _).mpr
  intro y hy x hx hv
  let z := sourceAt a x y
  have ez : coords a (byBlock a) z = (x,y) := (coords a (byBlock a)).apply_symm_apply _
  have hz : active D L t z := by
    unfold active
    rw [ez]
    exact ⟨hy,hx,hv⟩
  have n : 1 + relError f D L t c s p z ≠ 0 := by
    intro he
    have he' := (h.control hb z).1
    rw [show relError f D L t c s p z = -1 by linear_combination he,norm_neg,norm_one] at he'
    norm_num at he'
  have den : (c:ℂ) * Complex.exp (meanPart D L t p z) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hc.ne') (Complex.exp_ne_zero _)
  change _ = (c:ℂ) * Complex.exp (meanPart D L t p z +
    Complex.log (1 + relError f D L t c s p z))
  rw [Complex.exp_add,Complex.exp_log n,relError,
    Set.indicator_of_mem (show z ∈ {z | active D L t z} from hz),
    diff,ez,add_sub_cancel,← mul_assoc,mul_div_cancel₀ _ den]


open Tilt Tilt.Sweep Tilt.Growth

set_option maxHeartbeats 900000 in
theorem Estimate.test (h : Estimate f D B L t c s p) (hb : 0 < B)
    (big : 10^6 ≤ L) (hc : 0 < c) (tie : Tied D s)
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (sm : Small a B) (ht : 0 < t) (hs : ∀ i, 0 < s i)
    (db : D.b = t * L) (ds : D.Small) (dn : D.b ≤ 1/2000)
    (hw : ∀ i, s i * L ≤ 1/2000)
    (ext : remaining a (D.core (fun i => s i * L))
      (massScale a t s c * partitionProduct a (traceRegion D t) L) (residual_at a f D (rank_eq a))) :
    coordinateTest a f B (N a) (tail a) :=
  pointwise_test f D t s c (byBlock a) (h.canonical hb big) hb sm ht hs hc db ds dn hw
    (h.factors hb big hc tie hf reg.singleton.1) ext

#print axioms Estimate.test
#print axioms mean_measurable
#print axioms Estimate.canonical
#print axioms Estimate.factors
end OPAC038.Torus.Iterated.Fitted.Spin
