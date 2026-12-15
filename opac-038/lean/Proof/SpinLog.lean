import SpinApprox

/-!
# A logarithmic error criterion without a uniform relative cutoff

The witness on each active point may be any logarithm, with arbitrary
branch jumps. The principal logarithm of the residual ratio is a
measurable choice with no larger norm. The resulting correction can
be large wherever the coordinate envelopes allow it.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Spin
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character Reflection EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {r n : ℕ} {row ks : List ℕ} {f : ℕ → ℕ}

open PhaseSum

variable {a : Sample} {D : Angles a} {s : Fin (tail a) → ℝ} {B L t c : ℝ}
variable {p : Pieces a}

theorem principal_le (w : ℂ) : ‖Complex.log (Complex.exp w)‖ ≤ ‖w‖ := by
  by_cases h : |w.im| < Real.pi
  · rw [Complex.log_exp (abs_lt.mp h).1 (abs_lt.mp h).2.le]
  have m := (Complex.abs_arg_le_pi (Complex.exp w)).trans (le_of_not_gt h)
  have b := pow_le_pow_left₀ (abs_nonneg _) m 2
  rw [sq_abs,sq_abs] at b
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.log_re,Complex.norm_exp,
    Real.log_exp,Complex.log_im,← sq]
  exact add_le_add le_rfl b

/-- No measurability of the lift itself is required. -/
def HasLift (q : ℂ) (d : ℝ) :=
  ∃ w : ℂ, Complex.exp w = q ∧ 100001 * ‖w‖ ≤ d

theorem lift_iff (q : ℂ) (d : ℝ) :
    HasLift q d ↔ q ≠ 0 ∧ 100001 * ‖Complex.log q‖ ≤ d := by
  constructor
  · rintro ⟨w,rfl,h⟩
    exact ⟨Complex.exp_ne_zero _,(mul_le_mul_of_nonneg_left (principal_le w)
      (by norm_num : (0 : ℝ) ≤ 100001)).trans h⟩
  · rintro ⟨n,h⟩
    exact ⟨_,Complex.exp_log n,h⟩

theorem lifted_remainder {q w e : ℂ} {d : ℝ} (factor : q = Complex.exp w * (1+e))
    (small : ‖e‖ ≤ 1/2) (paid : 100001 * ‖w‖ + 150002 * ‖e‖ ≤ d) :
    HasLift q d := by
  have n : 1 + e ≠ 0 := by
    intro he
    rw [show e = -1 by linear_combination he,norm_neg,norm_one] at small
    norm_num at small
  refine ⟨w + Complex.log (1+e),?_,?_⟩
  · rw [factor,Complex.exp_add,Complex.exp_log n]
  · linarith only [norm_add_le w (Complex.log (1+e)),Complex.norm_log_one_add_half_le_self small,
      norm_nonneg e,paid]

theorem lifted_small {e : ℂ} {d : ℝ} (small : ‖e‖ ≤ 1/2)
    (paid : 150002 * ‖e‖ ≤ d) : HasLift (1+e) d :=
  lifted_remainder (w:=0) (by rw [Complex.exp_zero,one_mul]) small (by simpa using paid)

theorem lifted_mul {q₁ q₂ : ℂ} {d₁ d₂ : ℝ} (h₁ : HasLift q₁ d₁) (h₂ : HasLift q₂ d₂) :
    HasLift (q₁*q₂) (d₁+d₂) := by
  obtain ⟨x,rfl,hx⟩ := h₁
  obtain ⟨y,rfl,hy⟩ := h₂
  exact ⟨x+y,Complex.exp_add _ _,by linarith only [hx,hy,norm_add_le x y]⟩

theorem lifted_prod {ι : Type} (S : Finset ι) (q : ι → ℂ) (d : ι → ℝ)
    (h : ∀ i ∈ S, HasLift (q i) (d i)) : HasLift (∏ i ∈ S, q i) (∑ i ∈ S, d i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty]
    exact ⟨0,Complex.exp_zero,by simp⟩
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact lifted_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

structure LogEstimate (f : ℕ → ℕ) (D : Angles a) (B L t c : ℝ)
    (s : Fin (tail a) → ℝ) (p : Pieces a) : Prop where
  meas : ∀ i, Measurable (p i)
  measurable : Measurable (relError f D L t c s p)
  local_error : ∀ i x, ‖p i x‖ ≤ u a B * coordinateEnvelope (dim a) (first a) L i x
  lift : ∀ z, active D L t z → HasLift (1 + diff f D L t c s p z) (budget a B L z)

theorem Estimate.toLog (h : Estimate f D B L t c s p) : LogEstimate f D B L t c s p where
  meas := h.meas
  measurable := h.measurable
  local_error := h.local_error
  lift z hz := lifted_small (h.relative z hz).1 (h.relative z hz).2

theorem LogEstimate.control (h : LogEstimate f D B L t c s p) (hb : 0 < B)
    (z : Product a) : 1 + relError f D L t c s p z ≠ 0 ∧
      100001 * ‖Complex.log (1 + relError f D L t c s p z)‖ ≤ budget a B L z := by
  by_cases hz : active D L t z
  · rw [relError,Set.indicator_of_mem (show z ∈ {z | active D L t z} from hz)]
    exact (lift_iff _ _).mp (h.lift z hz)
  · rw [relError,Set.indicator_of_not_mem (show z ∉ {z | active D L t z} from hz),
      add_zero,Complex.log_one,norm_zero,mul_zero]
    exact ⟨one_ne_zero,budget_nonneg a hb L z⟩

def LogEstimate.canonical (h : LogEstimate f D B L t c s p) (hb : 0 < B) (big : 10^6 ≤ L) :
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
    exact (h.control hb z).2

theorem LogEstimate.factors (h : LogEstimate f D B L t c s p) (hb : 0 < B)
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
  have den : (c:ℂ) * Complex.exp (meanPart D L t p z) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hc.ne') (Complex.exp_ne_zero _)
  change _ = (c:ℂ) * Complex.exp (meanPart D L t p z +
    Complex.log (1 + relError f D L t c s p z))
  rw [Complex.exp_add,Complex.exp_log (h.control hb z).1,relError,
    Set.indicator_of_mem (show z ∈ {z | active D L t z} from hz),
    diff,ez,add_sub_cancel,← mul_assoc,mul_div_cancel₀ _ den]


open Tilt Tilt.Sweep Tilt.Growth

set_option maxHeartbeats 900000 in
theorem LogEstimate.test (h : LogEstimate f D B L t c s p) (hb : 0 < B)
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

#print axioms LogEstimate.test

#print axioms principal_le
#print axioms lift_iff
#print axioms lifted_remainder
#print axioms lifted_prod
#print axioms Estimate.toLog
#print axioms LogEstimate.canonical
#print axioms LogEstimate.factors
end OPAC038.Torus.Iterated.Fitted.Spin
