import QuantRateAverage
import QuantRatePowerJet

/-! Uniform zero-field power gradient of later blocks through cubic order. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference

theorem power_cubic (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M →
      200*(WindowLaw.rank a.row)^2 ≤ 129*a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ i : Fin a.tail.length,
      ∃ c : ℂ, ‖c‖^2 ≤ C * step a.M ∧ ∀ z : ℂ, ‖z‖ ≤ 40*R →
        let s := fittedSource a f
        ‖(∑ k, s.num k i.succ z / s.P (laws a R) (0 : Index a → Disk R) k) -
          powerJet a f i z - c*z^3‖ ≤ C * step a.M := by
  have hp : 0 < 40 * R := by linarith only [hR]
  obtain ⟨m,h⟩ := later_denominator_rate R hR
  obtain ⟨n,v⟩ := laterSigma_small (show 0 < (1/8)/(40*R) by positivity)
  let A := 80000*(40*R+1)^2 + 1
  let B := 1728000000*(40*R)^4
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  refine ⟨20480000000000 + (A+B),by positivity,m+n,?_⟩
  intro a hm bd f hf reg i
  have st := (step_small (Saddle.initial a.h) a.S.toSampling).1
  have hs := ((lt_div_iff₀ hp).mp (v a (by omega) i)).le
  have hs' : laterSigma a widthJ i ≤ 1/8 :=
    (le_mul_of_one_le_right (laterSigma_step a i).1.le (by linarith only [hR] : 1 ≤ 40*R)).trans hs
  refine ⟨powerCubic a f i,(powerCubic_bound reg i hs').trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) st.le),?_⟩
  intro z hz s
  have h₁ := h a (by omega) bd f hf reg i.succ (Fin.succ_ne_zero i) z hz
  have h₂ := powerCubic_remainder reg i hp hz hs
  let W := ∑ k, s.num k i.succ z
  have tri (x y c : ℂ) : ‖x-y-c‖ ≤ ‖x-W‖ + ‖W-y-c‖ := by
    rw [show x-y-c = x-W + (W-y-c) by abel]
    exact norm_add_le _ _
  refine (tri _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) st.le

#print axioms power_cubic
end OPAC038.Torus.Iterated.Fitted.Outside

