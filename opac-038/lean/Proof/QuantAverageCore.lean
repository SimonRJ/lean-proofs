import QuantCross
import QuantLater

/-! The correction 1/P − 1 is a sum of block averages. Control each
average before summing the frequencies. This also works for a block
with very small total relative mass. -/
noncomputable section
open Real Finset MeasureTheory
namespace OPAC038.Coupled.FiniteSource
open OPAC038.Torus.Iterated.Fitted.Spin
variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ]
variable (s : FiniteSource ι κ) {R : ℝ}
variable (μ : ι → Measure ℂ) (u : ι → Disk R)


def avgA (p : κ) (j : ι) : ℂ := ∫ y, s.A p j y ∂μ j

def priced (p : κ) (i : ι) (z : ℂ) (j : ι) : ℂ :=
  -(s.num p i z / s.P μ u p) * s.avgA μ p j

omit [LinearOrder ι] [Fintype κ] in
theorem avgA_le [∀ i, IsProbabilityMeasure (μ i)] (p : κ) (j : ι) {B : ℝ}
    (hs : ∀ᵐ y ∂μ j, ‖y‖ ≤ B) {c : ℝ} (h : ∀ y : ℂ, ‖y‖ ≤ B → ‖s.A p j y‖ ≤ c) :
    ‖s.avgA μ p j‖ ≤ c := by
  simpa [avgA] using
    norm_integral_le_of_norm_le_const (μ:=μ j) (f:=s.A p j)
      (hs.mono (fun y hy => h y hy))

omit [LinearOrder ι] in
theorem priced_sum (i : ι) (z : ℂ) (nz : ∀ k, s.P μ (0 : ι → Disk R) k ≠ 0) :
    (∑ k, s.num k i z / s.P μ (0 : ι → Disk R) k) - (∑ k, s.num k i z) =
      ∑ j, ∑ k, s.priced μ (0 : ι → Disk R) k i z j := by
  rw [← Finset.sum_sub_distrib,Finset.sum_comm]
  refine sum_congr rfl fun p _ => ?_
  unfold priced
  rw [← Finset.mul_sum,show (∑ j, s.avgA μ p j) = s.P μ (0 : ι → Disk R) p - 1 by
    simp only [avgA,P,node,Pi.zero_apply,Coupled.ext_zero,add_zero,add_sub_cancel_left]]
  generalize h : s.P μ (0 : ι → Disk R) p = x
  have hn : x ≠ 0 := h ▸ nz p
  field_simp
  <;> ring

omit [LinearOrder ι] [Fintype κ] in
theorem priced_term (p : κ) (i : ι) (z : ℂ) (j : ι)
    (ni : 0 < (s.size i:ℝ))
    (pu : 1/2 ≤ ‖s.P μ u p‖) :
    (s.size i:ℝ)^2 * ‖s.priced μ u p i z j‖ ≤
      4 * (s.multiplicity p:ℝ) * (‖s.A p i z‖ * ‖s.avgA μ p j‖) := by
  have b : 1/2 * (1/2:ℝ) ≤ ‖s.P μ u p‖ := by linarith only [pu]
  rw [priced,norm_mul,norm_neg,norm_div,num,norm_div,norm_mul,
    norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  have r : ((s.multiplicity p:ℝ)*‖s.A p i z‖/(s.size i:ℝ)^2) /
      ‖s.P μ u p‖ ≤
      ((s.multiplicity p:ℝ)*‖s.A p i z‖/(s.size i:ℝ)^2) / (1/2 * (1/2)) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) b
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r (norm_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

omit [LinearOrder ι] in
theorem priced_cross {d H C : ℝ} (hd : 0 < d) (hh : 0 ≤ H)
    (inj : Function.Injective s.frequency)
    (cap : ∀ p, (s.frequency p:ℝ)*s.multiplicity p ≤ H)
    (i : ι) (z : ℂ) (j : ι) (ni : 0 < (s.size i:ℝ))
    (pu : ∀ p, 1/2 ≤ ‖s.P μ u p‖)
    (pair : ∀ p, ‖s.A p i z‖ * ‖s.avgA μ p j‖ ≤
      C^2 * |s.width i| * |s.width j| * (s.frequency p:ℝ)^2 *
        exp (-(s.frequency p:ℝ)*d/4)) :
    (s.size i:ℝ)^2 * ‖∑ p, s.priced μ u p i z j‖ ≤
      256 * H * C^2 * |s.width i| * |s.width j| / d^2 := by
  let Q := 4 * H * C^2 * |s.width i| * |s.width j|
  have hp : 0 ≤ Q := by unfold Q; positivity
  have pt (p : κ) :
      (s.size i:ℝ)^2 * ‖s.priced μ u p i z j‖ ≤
        Q * ((s.frequency p:ℝ) * exp (-(s.frequency p:ℝ)*(d/2)/2)) := by
    refine (s.priced_term μ u p i z j ni (pu p)).trans ?_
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

#print axioms priced_sum
#print axioms priced_term
#print axioms priced_cross
end OPAC038.Coupled.FiniteSource
