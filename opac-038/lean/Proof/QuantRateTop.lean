import QuantRateTopBase

/-! At zero displacement the low frequencies need only a fixed bound on
the reciprocal of the trace. Their whole first moment already costs a
square of the step. The high frequencies use the centred second-order
trace estimate, with the leading linear term left exact. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference

namespace TopKernel

theorem gradient_rate {a : Sample} {f : ℕ → ℕ} {R B : ℝ}
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (hR : 1 ≤ R) (hb : R^2 ≤ B)
    (hs : ∀ p : ↥(powers a f), phase p * B ≤ step a.M^2)
    (near : ∀ p : ↥(powers a f), standard a.M < p.val → |ratio p - 1| ≤ step a.M^2 * phase p)
    (hu : ∀ p, ‖(fittedSource a f).P (laws a R) (0 : Index a → Disk R) p - 1‖ ≤ 1/2)
    {z : ℂ} (hz : ‖z‖ ≤ B) :
    ‖(∑ p : ↥(powers a f), gradientTerm p z R) -
      (Complex.I * (topBand a f:ℂ) * (topTau a f:ℂ) * z /
        (N a:ℂ)^2 - z^2/2)‖ ≤ (27*B^2 + 4*B)*step a.M^2 := by
  have rb := (le_self_pow₀ hR (by decide : 2 ≠ 0)).trans hb
  have bp : 0 < B := by linarith only [hR,rb]
  have hh := hR.trans rb
  obtain ⟨sp,sm⟩ := step_small (Saddle.initial a.h) a.S.toSampling
  have small : 3*step a.M^2 ≤ 1/2 := by
    linarith only [pow_le_pow_left₀ sp.le sm 2]
  have weak : step a.M^2 ≤ 3*step a.M^2 := by linarith only [sq_nonneg (step a.M)]
  let A := fun p : ↥(powers a f) => if standard a.M < p.val then topMass a f p else (0:ℝ)
  let L := fun p : ↥(powers a f) => if standard a.M < p.val then (0:ℝ) else firstMass p
  have hi : ∑ p, A p = 1 := topMass_high hf reg
  have lo : ∑ p, L p ≤ step a.M^2 := first_low_rate hf reg
  have c (p : ↥(powers a f)) :
      ‖gradientTerm p z R - (if standard a.M < p.val then mainTerm p z else 0)‖ ≤
      A p * (9*(3*step a.M^2)*B^2) + L p * (4*B) := by
    by_cases h : standard a.M < p.val
    · simp only [A,L,if_pos h,zero_mul,add_zero]
      have pp := phase_pos hf reg p
      have q := near p h
      have n := mul_le_mul_of_nonneg_right weak pp.le
      refine grad_high hf reg hh hz small p ((hs p).trans weak) (q.trans n) ?_
      have x := (mul_le_mul_of_nonneg_left rb pp.le).trans (hs p)
      have y := (mul_le_mul_of_nonneg_left hb pp.le).trans (hs p)
      apply (trace_zero_decomp hR p pp (by linarith only [x,weak,small])).trans
      linarith only [mul_le_mul_of_nonneg_right y pp.le,(abs_le.mp q).1]
    · simp only [A,L,if_neg h,zero_mul,zero_add,sub_zero]
      exact grad_low hf reg hz le_rfl p ((hs p).trans (weak.trans small)) (hu p)
  unfold topBand
  rw [← leading_sum hf reg z,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun p _ => c p)).trans ?_)
  rw [sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,hi,one_mul]
  linarith only [mul_le_mul_of_nonneg_right lo (by positivity : 0 ≤ 4*B)]

end TopKernel

theorem top_power_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M →
      200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ z : ℂ, ‖z‖ ≤ 40*R →
      let s := fittedSource a f
      ‖(∑ k, s.num k (first a) z / s.P (laws a R) (0 : Index a → Disk R) k) -
        (Complex.I * (topBand a f:ℂ) * (topTau a f:ℂ) * z / (N a:ℂ)^2 - z^2/2)‖ ≤
      C * step a.M ^ 2 := by
  let B := R^2
  have hr : 1 ≤ R := by linarith
  have hb : 40*R ≤ B := by
    rw [show B = R*R by unfold B; ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hR]) (by linarith only [hr])
  have bp : 1 ≤ B := by linarith only [hr,hb]
  obtain ⟨m₀,H₀⟩ := trace_close hr (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨m₁,H₁⟩ := Spin.QuantLog.phase_step_sq B bp
  obtain ⟨m₂,H₂⟩ := TopKernel.high_near_rate
  have b0 : 0 < B := by linarith only [bp]
  refine ⟨27*B^2 + 4*B, by positivity, m₀+m₁+m₂,?_⟩
  intro a hm bd f hf reg z hz
  exact TopKernel.gradient_rate hf reg hr (show R^2 ≤ B from le_rfl)
    (H₁ a (by omega) f hf reg) (H₂ a (by omega) f hf reg)
    (H₀ a (by omega) bd f hf reg (0 : Index a → Disk R) (by simp)) (hz.trans hb)

#print axioms TopKernel.gradient_rate
#print axioms top_power_rate
end OPAC038.Torus.Iterated.Fitted.Outside
