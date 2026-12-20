import QuantCrossA
import SpinDecay

/-! An absolute bound for the power contribution to the exact secant.
A single positive depth in a mixed pair supplies the decay. The
normalisation is by the square of the differentiated block size. -/
noncomputable section
open Real Finset MeasureTheory
namespace OPAC038.Coupled.FiniteSource
open OPAC038.Torus.Iterated.Fitted.Spin
variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ]
variable (s : FiniteSource ι κ) {R : ℝ}
variable (μ : ι → Measure ℂ) (u v : ι → Disk R)

omit [LinearOrder ι] [Fintype κ] in
theorem sec_term (p : κ) (i : ι) (z : ℂ) (j : ι) (y : ℂ)
    (ni : 0 < (s.size i:ℝ))
    (pu : 1/2 ≤ ‖s.P μ u p‖) (pv : 1/2 ≤ ‖s.P μ v p‖) :
    (s.size i:ℝ)^2 * ‖s.coeff μ u v p i z * s.A p j y‖ ≤
      4 * (s.multiplicity p:ℝ) * (‖s.A p i z‖ * ‖s.A p j y‖) := by
  have b := mul_le_mul pu pv (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/2).trans pu)
  rw [norm_mul,coeff,norm_neg,norm_div,norm_mul,num,norm_div,norm_mul,
    norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  have r : ((s.multiplicity p:ℝ)*‖s.A p i z‖/(s.size i:ℝ)^2) /
      (‖s.P μ u p‖ * ‖s.P μ v p‖) ≤
      ((s.multiplicity p:ℝ)*‖s.A p i z‖/(s.size i:ℝ)^2) / (1/2 * (1/2)) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) b
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r (norm_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

omit [LinearOrder ι] in
theorem sec_sum {d H C : ℝ} (hd : 0 < d) (hh : 0 ≤ H)
    (inj : Function.Injective s.frequency)
    (cap : ∀ p, (s.frequency p:ℝ)*s.multiplicity p ≤ H)
    (i : ι) (z : ℂ) (j : ι) (y : ℂ) (ni : 0 < (s.size i:ℝ))
    (pu : ∀ p, 1/2 ≤ ‖s.P μ u p‖) (pv : ∀ p, 1/2 ≤ ‖s.P μ v p‖)
    (pair : ∀ p, ‖s.A p i z‖ * ‖s.A p j y‖ ≤
      C^2 * |s.width i| * |s.width j| * (s.frequency p:ℝ)^2 *
        exp (-(s.frequency p:ℝ)*d/4)) :
    (s.size i:ℝ)^2 * ‖∑ p, s.coeff μ u v p i z * s.A p j y‖ ≤
      256 * H * C^2 * |s.width i| * |s.width j| / d^2 := by
  let Q := 4 * H * C^2 * |s.width i| * |s.width j|
  have hp : 0 ≤ Q := by unfold Q; positivity
  have pt (p : κ) :
      (s.size i:ℝ)^2 * ‖s.coeff μ u v p i z * s.A p j y‖ ≤
        Q * ((s.frequency p:ℝ) * exp (-(s.frequency p:ℝ)*(d/2)/2)) := by
    refine (s.sec_term μ u v p i z j y ni (pu p) (pv p)).trans ?_
    refine (mul_le_mul_of_nonneg_left (pair p)
      (by positivity : 0 ≤ 4 * (s.multiplicity p:ℝ))).trans ?_
    rw [show -(s.frequency p:ℝ)*(d/2)/2 = -(s.frequency p:ℝ)*d/4 by ring]
    have h := mul_le_mul_of_nonneg_right (cap p)
      (by positivity : 0 ≤ 4*C^2*|s.width i| * |s.width j| * (s.frequency p:ℝ)*
        exp (-(s.frequency p:ℝ)*d/4))
    unfold Q
    convert h using 1 <;> ring
  have decay := decay_series (univ.image s.frequency) (by positivity : 0 < d/2)
  rw [sum_image inj.injOn] at decay
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg (s.size i:ℝ))).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (fun p _ => pt p)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left decay hp).trans_eq ?_
  unfold Q
  field_simp
  ring

#print axioms sec_term
#print axioms sec_sum
end OPAC038.Coupled.FiniteSource

