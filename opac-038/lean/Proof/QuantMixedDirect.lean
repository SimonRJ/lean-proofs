import QuantMixedPower
noncomputable section
open Real Finset MeasureTheory
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Moments WindowLaw Coupled Spin FittedReference

theorem fitted_mixed_direct (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        let s := fittedSource a f
        ∀ (W : ↥(powers a f) → ℂ), (∀ k, ‖W k‖ ≤ 4) →
        ∀ i z, ‖z‖ ≤ 40*R → ∀ j y, ‖y‖ ≤ 40*R → i ≠ j →
        ‖∑ k, ((s.multiplicity k:ℂ) * W k) * (s.A k i z / (s.size i:ℂ)) *
          (s.A k j y / (s.size j:ℂ))‖ ≤ 4 * (step a.M ^ 2 / (blocks a:ℝ)) := by
  obtain ⟨m,h⟩ := fitted_mixed_power R hR
  refine ⟨m,?_⟩
  intro a am bd f hf reg s W hw i z hz j y hy ne
  have eq : (∑ k, ((s.multiplicity k:ℂ) * W k) * (s.A k i z / (s.size i:ℂ)) *
          (s.A k j y / (s.size j:ℂ))) = s.mixedPower W i z j y := by
    refine sum_congr rfl (fun _ _ => ?_)
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [eq]
  refine (h a am bd f hf reg W hw i z hz j y hy ne).trans ?_
  rw [mul_comm (16:ℝ), ← div_div]
  linarith only [show 0 ≤ step a.M ^ 2/(blocks a:ℝ) by positivity]

#print axioms fitted_mixed_direct

end OPAC038.Torus.Iterated.Fitted.Outside

