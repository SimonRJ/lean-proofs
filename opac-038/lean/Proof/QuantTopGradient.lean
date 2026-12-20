import QuantTopSum
import QuantTopFirst
import QuantTopTrace
import QuantTrace

/-! Top-gradient contribution from all active powers on the 40R disk.
The retained linear term uses the exact high degree of the fitted
regular column. The quadratic cancellation uses its exact moment. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Coupled FittedReference

theorem top_power_gradient_small {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ z : ℂ, ‖z‖ ≤ 40*R →
      let s := fittedSource a f
      ‖(∑ k, s.num k (first a) z / s.P (laws a R) (0 : Index a → Disk R) k) -
        (Complex.I * ((∑ p : ↥(powers a f), if standard a.M < p.val then
        Sweep.cycles f p.val * p.val else 0 : ℕ):ℂ) * (topTau a f:ℂ) * z /
          (N a:ℂ)^2 - z^2/2)‖ ≤ ε := by
  let B := 40*R
  have hb : 1 ≤ B := by unfold B; linarith
  have bp : 0 < B := by linarith only [hb]
  let e := min (1/2:ℝ) (ε/(9*B^2+4*B))
  have pe : 0 < e := by unfold e; positivity
  have le : 9*e*B^2 + e*(4*B) ≤ ε := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 9*B^2+4*B)).mp
      (show e ≤ ε/(9*B^2+4*B) from min_le_right _ _)
    linarith only [h]
  obtain ⟨m₀,H₀⟩ := trace_close hR pe
  obtain ⟨m₁,H₁⟩ := top_short_any hb pe
  obtain ⟨m₂,H₂⟩ := topFirst_low pe
  obtain ⟨m₃,H₃⟩ := TopKernel.high_near pe
  obtain ⟨m₄,H₄⟩ := trace_zero_high hR pe
  refine ⟨max m₄ (max (max m₀ m₁) (max m₂ m₃)),?_⟩
  intro a hm bd f hf reg z hz
  have h₀ := H₀ a (by omega) bd f hf reg (0 : Index a → Disk R) (by simp)
  have h₁ := H₁ a (by omega) f hf reg
  have h₂ := H₂ a (by omega) f hf reg
  have h₃ := H₃ a (by omega) f hf reg
  have h₄ := H₄ a (by omega) bd f hf reg
  exact (TopKernel.gradient_budget hf reg h₂ h₃ hb (min_le_left _ _) h₁ h₀ h₄ hz).trans le

theorem top_power_gradient (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ z : ℂ, ‖z‖ ≤ 40*R →
      let s := fittedSource a f
      ‖(∑ k, s.num k (first a) z / s.P (laws a R) (0 : Index a → Disk R) k) -
        (Complex.I * ((∑ p : ↥(powers a f), if standard a.M < p.val then
        Sweep.cycles f p.val * p.val else 0 : ℕ):ℂ) * (topTau a f:ℂ) * z /
          (N a:ℂ)^2 - z^2/2)‖ ≤ 1/16 :=
  top_power_gradient_small (by linarith only [hR]) (by norm_num)

#print axioms top_power_gradient_small
#print axioms top_power_gradient
end OPAC038.Torus.Iterated.Fitted.Outside

