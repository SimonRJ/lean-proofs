import QuantTopWeighted
import QuantTopMass
import QuantTopAligned
import QuantTrace

/-! Uniform cancellation of the top-diagonal power term with the
collective trace subtraction. There are no analytic estimates as
assumptions on the fitted profile besides its regularity tests. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Coupled FittedReference

theorem top_secant_power_small {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ u v : Index a → Disk R, ‖u‖ ≤ 1/8 → ‖v‖ ≤ 1/8 →
      ∀ z y : ℂ, ‖z‖ ≤ 40*R → ‖y‖ ≤ 40*R →
        ‖(∑ p, (fittedSource a f).coeff (laws a R) u v p (first a) z *
          (fittedSource a f).A p (first a) y) - z*y‖ ≤ ε := by
  let B := 40*R
  have hb : 1 ≤ B := by unfold B; linarith
  have bp : 0 < B := by linarith only [hb]
  let e := min (1/2:ℝ) (ε/(46*B^2))
  have pe : 0 < e := by unfold e; positivity
  have le : 46*e*B^2 ≤ ε := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 46*B^2)).mp
      (show e ≤ ε/(46*B^2) from min_le_right _ _)
    linarith only [h]
  obtain ⟨m₀,H₀⟩ := trace_close hR pe
  obtain ⟨m₁,H₁⟩ := top_short_any hb pe
  obtain ⟨m₂,H₂⟩ := topMass_low pe
  obtain ⟨m₃,H₃⟩ := top_aligned_near pe
  refine ⟨max (max m₀ m₁) (max m₂ m₃),?_⟩
  intro a hm bd f hf reg u v bu bv z y hz hy
  have h₀ := H₀ a (by omega) bd f hf reg
  have h₁ := H₁ a (by omega) f hf reg
  have h₂ := H₂ a (by omega) f hf reg
  have h₃ := H₃ a (by omega) f hf reg
  have eq (p : ↥(powers a f)) :
      (fittedSource a f).coeff (laws a R) u v p (first a) z *
          (fittedSource a f).A p (first a) y =
      (topMass a f p:ℂ) * TopKernel.combined p u v z y :=
    TopKernel.factor hf reg p u v z y
  simp_rw [eq]
  exact (TopKernel.budget hf reg (topMass a f) topMass_pos (topMass_high hf reg)
      h₂ h₃ bp (min_le_left _ _) h₁ (h₀ u bu) (h₀ v bv) hz hy).trans le

theorem top_secant_power (R : ℝ) (hR : 1 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ u v : Index a → Disk R, ‖u‖ ≤ 1/8 → ‖v‖ ≤ 1/8 →
      ∀ z y : ℂ, ‖z‖ ≤ 40*R → ‖y‖ ≤ 40*R →
        ‖(∑ p, (fittedSource a f).coeff (laws a R) u v p (first a) z *
          (fittedSource a f).A p (first a) y) - z*y‖ ≤ 1/16 :=
  top_secant_power_small hR (by norm_num)

#print axioms top_secant_power_small
#print axioms top_secant_power
end OPAC038.Torus.Iterated.Fitted.Outside

