import QuantRateLaterLinear
import QuantRateLaterTaylor
import QuantRateCrossPair
import QuantRatePower

/- Cubic approximation of the actual later gradient at the zero field.
All thresholds and bounds are simultaneous over admissible profiles and blocks. -/
noncomputable section
open Real Finset MeasureTheory
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference

private theorem gradient_assembly_rate {z h H p j P c l C x b₁ b₂ : ℂ} {s A T : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hA : 0 < A)
    (hh : ‖h-H‖ ≤ s) (hp : ‖p-j-b₁*x^3‖ ≤ A*s) (hj : ‖j-P‖ ≤ 1/32*s)
    (hc : ‖c-l‖ ≤ s^2/32) (hl : ‖l-C-b₂*x^3‖ ≤ T*s) (eq : z+H+P+C = 0) :
    ‖z+h+p+c-(b₁+b₂)*x^3‖ ≤ (2*A+1000002+T)*s := by
  have d : z+h+p+c-(b₁+b₂)*x^3 = h-H + ((p-j-b₁*x^3)+(j-P)) + ((c-l)+(l-C-b₂*x^3)) := by
    linear_combination eq
  rw [d]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add hh ((norm_add_le _ _).trans (add_le_add hp hj))))
    ((norm_add_le _ _).trans (add_le_add hc hl))).trans ?_)
  linarith only [hs,mul_pos hA hs,mul_le_mul_of_nonneg_right hs' hs.le]

private theorem gradient_coeff_rate {x y : ℂ} {s A T : ℝ}
    (hs : 0 < s) (hT : 0 ≤ T) (hx : ‖x‖^2 ≤ A*s) (hy : ‖y‖^2 ≤ 500000*s) :
    ‖x+y‖^2 ≤ (2*A+1000002+T)*s := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  linarith only [hs,hx,hy,sq_nonneg (‖x‖-‖y‖),mul_nonneg hT hs.le]

theorem fitted_gradient_later_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M →
      200*(WindowLaw.rank a.row)^2 ≤ 129*a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ i : Fin a.tail.length,
      ∃ c : ℂ, ‖c‖^2 ≤ C * step a.M ∧ ∀ z : ℂ, ‖z‖ ≤ 40*R →
        ‖(fittedSource a f).gradient (laws a R) (0 : Index a → Disk R) i.succ z - c*z^3‖ ≤
          C * step a.M := by
  obtain ⟨m₁,h₁⟩ := fitted_height_cost_rate R hR
  obtain ⟨A,hA,m₂,h₂⟩ := power_cubic R hR
  obtain ⟨m₃,h₃⟩ := scalar_to_jet_rate R hR
  obtain ⟨m₄,h₄⟩ := fitted_pair_gradient_rate R hR
  obtain ⟨m₅,h₅⟩ := fitted_pair_taylor_rate R hR
  refine ⟨2*A+1000002+5000*(40*R)^4,by positivity,m₁+m₂+m₃+m₄+m₅,?_⟩
  intro a am bd f hf reg i
  obtain ⟨b,hb,hp⟩ := h₂ a (by omega) bd f hf reg i
  have hs := step_small (Saddle.initial a.h) a.S.toSampling
  refine ⟨b+pairCubic a i,gradient_coeff_rate hs.1 (by positivity) hb (pairCubic_norm a i),?_⟩
  intro z hz
  have u := gradient_assembly_rate hs.1 (by linarith only [hs.2]) hA (h₁ a (by omega) f i z hz)
    (hp z hz) (h₃ a (by omega) f hf reg i z hz)
    (h₄ a (by omega) bd f hf reg i.succ z hz) (h₅ a (by omega) i z hz)
    (fitted_jet_cancel a f i z)
  unfold FiniteSource.gradient
  simp only [sub_eq_add_neg,neg_mul,neg_div] at u ⊢
  exact u

#print axioms fitted_gradient_later_rate
end OPAC038.Torus.Iterated.Fitted.Outside
