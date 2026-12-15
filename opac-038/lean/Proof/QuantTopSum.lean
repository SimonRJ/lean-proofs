import QuantTopLead

/-! Combining the high Taylor residual and the absolute low first
moment. No division by an individual trace difference is needed. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside.TopKernel
open Shift Tilt Tilt.Sweep WindowLaw Coupled FittedReference

theorem gradient_budget {a : Sample} {f : ℕ → ℕ} {R B e : ℝ}
    (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (lo : ∑ p : ↥(powers a f), (if standard a.M < p.val then (0:ℝ) else firstMass p) ≤ e)
    (near : ∀ p : ↥(powers a f), standard a.M < p.val → |ratio p - 1| ≤ e * phase p)
    (hb : 1 ≤ B) (he : e ≤ 1/2)
    (hphase : (Moments.cutoff (index a.u):ℝ) * (|topTau a f| * (B+1)) ≤ e)
    (hu : ∀ p, ‖(fittedSource a f).P (laws a R) (0 : Index a → Disk R) p - 1‖ ≤ e)
    (hh : ∀ p : ↥(powers a f), standard a.M < p.val →
      ‖(fittedSource a f).P (laws a R) (0 : Index a → Disk R) p - 1‖ ≤ e * phase p)
    {z : ℂ} (hz : ‖z‖ ≤ B) :
    ‖(∑ p : ↥(powers a f), gradientTerm p z R) -
      (Complex.I * ((∑ p : ↥(powers a f), if standard a.M < p.val then
      Sweep.cycles f p.val * p.val else 0 : ℕ):ℂ) * (topTau a f:ℂ) * z /
        (N a:ℂ)^2 - z^2/2)‖ ≤ 9*e*B^2 + e*(4*B) := by
  have bp : 0 < B := by linarith only [hb]
  let A := fun p : ↥(powers a f) => if standard a.M < p.val then topMass a f p else (0:ℝ)
  let L := fun p : ↥(powers a f) => if standard a.M < p.val then (0:ℝ) else firstMass p
  have hi : ∑ p, A p = 1 := topMass_high hf reg
  have c (p : ↥(powers a f)) :
      ‖gradientTerm p z R - (if standard a.M < p.val then mainTerm p z else 0)‖ ≤
      A p * (9*e*B^2) + L p * (4*B) := by
    by_cases h : standard a.M < p.val
    · simp only [A,L,if_pos h,zero_mul,add_zero]
      exact grad_high hf reg hb hz he p (phase_short bp hphase p) (near p h) (hh p h)
    · simp only [A,L,if_neg h,zero_mul,zero_add,sub_zero]
      exact grad_low hf reg hz he p (phase_short bp hphase p) (hu p)
  rw [← leading_sum hf reg z,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun p _ => c p)).trans ?_)
  rw [sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,hi,one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right lo (by positivity))

#print axioms gradient_budget
end OPAC038.Torus.Iterated.Fitted.Outside.TopKernel

