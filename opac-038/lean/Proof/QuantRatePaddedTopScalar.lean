import QuantLogTopBound
import QuantRateTopBase

/-! The top amplitude on the padded list retains its first-order term.
The error in replacing the whole amplitude by its aligned linear part
is quadratic in the step on the high band. -/
noncomputable section
open MeasureTheory Finset Metric Real
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Spin QuantLog Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled TopKernel

variable {a : Sample} {f : ℕ → ℕ} {R C : ℝ}

def linearTop (p : Labels a f) (x : ℂ) : ℂ :=
  Complex.I * (phase p:ℂ) * x / (N a:ℂ)

def scaleTop (p : Labels a f) (R C : ℝ) : ℝ := phase p * (40*R+C) / (N a:ℝ)

theorem clean_tight (hR : 1 ≤ R) (U : Fields a R) (p : Labels a f)
    (hp : 0 < phase p) (hs : phase p * (40*R) ≤ step a.M ^ 2)
    {x : ℂ} (hx : x ∈ closedBall (0:ℂ) (4*R))
    (hu : ‖U.u (first a)‖ ≤ C * step a.M^2) :
    ‖clean f U p x‖ ≤ scaleTop p R C * step a.M^2 := by
  let y := FiniteSource.node U.u (first a) x
  let Z := Complex.I * (phase p:ℂ) * y
  have h := node_small hR U (first a) hx
  have b : ‖Z‖ ≤ phase p * (40*R) := (norm_phase hp y).trans_le (mul_le_mul_of_nonneg_left h hp.le)
  obtain ⟨sp,sm⟩ := step_small (Saddle.initial a.h) a.S.toSampling
  have s2 : step a.M^2 ≤ 1 := by linarith only [pow_le_pow_left₀ sp.le sm 2]
  have q := Complex.norm_exp_sub_one_sub_id_le (b.trans (hs.trans s2))
  rw [sq] at q
  have q₁ := q.trans (mul_le_mul b (b.trans hs) (norm_nonneg _) ((norm_nonneg _).trans b))
  have q₂ := (norm_phase hp _).trans_le
    (mul_le_mul_of_nonneg_left ((Coupled.ext_norm _ x).trans hu) hp.le)
  have id : clean f U p x = (TopKernel.ratio p:ℂ) * (Complex.exp Z - 1 - Z +
      Complex.I * (phase p:ℂ) * Coupled.ext (U.u (first a)) x) / (N a:ℂ) := by
    rw [clean,amp,QuantLog.slope,top_A,show a.fittedPlan.ks.get (first a) = N a from rfl]
    unfold Z y FiniteSource.node
    ring
  rw [id,norm_div,Complex.norm_natCast,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (ratio_bounds p).1,scaleTop,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (mul_le_of_le_one_left (norm_nonneg _) (ratio_bounds p).2).trans ?_
  exact (norm_add_le _ _).trans ((add_le_add q₁ q₂).trans_eq (by ring))

theorem amp_linear (hR : 1 ≤ R) (hc : 0 < C) (U : Fields a R) (p : Labels a f)
    (hp : 0 < phase p) (hs : phase p * (40*R) ≤ step a.M ^ 2)
    {x : ℂ} (hx : x ∈ closedBall (0:ℂ) (4*R))
    (hu : ‖U.u (first a)‖ ≤ C * step a.M^2) :
    ‖linearTop p x‖ ≤ scaleTop p R C ∧
    ‖amp f U (first a) p x‖ ≤ 2 * scaleTop p R C ∧
    (|TopKernel.ratio p - 1| ≤ step a.M^2 * phase p →
      ‖amp f U (first a) p x - linearTop p x‖ ≤ 2 * scaleTop p R C * step a.M^2) := by
  let Q := scaleTop p R C
  have l : ‖linearTop p x‖ ≤ Q := by
    rw [linearTop,norm_div,Complex.norm_natCast,norm_phase hp]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [mem_closedBall_zero_iff.mp hx,hR,hc]) hp.le)
      (Nat.cast_nonneg _)
  have qp : 0 ≤ Q := (norm_nonneg _).trans l
  obtain ⟨sp,sm⟩ := step_small (Saddle.initial a.h) a.S.toSampling
  have s2 : step a.M^2 ≤ 1 := by linarith only [pow_le_pow_left₀ sp.le sm 2]
  have p1 : phase p ≤ 1 :=
    (le_mul_of_one_le_right hp.le (by linarith : 1 ≤ 40*R)).trans (hs.trans s2)
  have z := clean_tight hR U p hp hs hx hu
  have e : amp f U (first a) p x = clean f U p x + (TopKernel.ratio p:ℂ) * linearTop p x := by
    unfold clean QuantLog.slope linearTop
    ring
  refine ⟨l,?_,?_⟩
  · rw [e]
    have h : ‖(TopKernel.ratio p:ℂ) * linearTop p x‖ ≤ Q := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ratio_bounds p).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ratio_bounds p).2).trans l
    exact (norm_add_le _ _).trans ((add_le_add (z.trans (mul_le_of_le_one_right qp s2)) h).trans_eq
      (two_mul _).symm)
  · intro r
    rw [e,show clean f U p x + (TopKernel.ratio p:ℂ)*linearTop p x - linearTop p x =
      clean f U p x + ((TopKernel.ratio p-1:ℝ):ℂ) * linearTop p x by push_cast; ring]
    have h : ‖((TopKernel.ratio p-1:ℝ):ℂ) * linearTop p x‖ ≤ Q * step a.M^2 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm Q]
      exact mul_le_mul (r.trans (mul_le_of_le_one_right (sq_nonneg _) p1)) l
        (norm_nonneg _) (sq_nonneg _)
    exact (norm_add_le _ _).trans ((add_le_add z h).trans_eq (by unfold Q; ring))

theorem align_scalar {D A B X Y : ℂ} {Q v : ℝ}
    (hq : 0 ≤ Q) (hv : 0 ≤ v) (hD : ‖D + 1/2‖ ≤ 100*v)
    (ha : ‖A‖ ≤ 2*Q) (hb : ‖B‖ ≤ 2*Q) (hx : ‖X‖ ≤ Q)
    (ea : ‖A-X‖ ≤ 2*Q*v) (eb : ‖B-Y‖ ≤ 2*Q*v) :
    ‖D*A*B + X*Y/2‖ ≤ 403*Q^2*v := by
  have h1 : ‖(D+1/2)*A*B‖ ≤ 100*v*(2*Q)*(2*Q) := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul hD ha (norm_nonneg _) (by positivity)) hb
      (norm_nonneg _) (by positivity)
  have h2 : ‖(A-X)*B + X*(B-Y)‖ ≤ 2*Q*v*(2*Q) + Q*(2*Q*v) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul ea hb (norm_nonneg _) (by positivity))
      (mul_le_mul hx eb (norm_nonneg _) hq)
  rw [show D*A*B + X*Y/2 = (D+1/2)*A*B - ((A-X)*B + X*(B-Y))/2 by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,Complex.norm_ofNat]
  linarith only [h1,h2]

#print axioms amp_linear
#print axioms align_scalar
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog

