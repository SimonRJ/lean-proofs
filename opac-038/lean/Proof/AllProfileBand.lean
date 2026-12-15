import AllProfilePayment
import AllScaleGamma
import AllExactScale
import AllTestsCard
import AllTested

/-! Uniform reciprocal-band estimate for every accepted profile,
together with the gamma-dependent global trace margin. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Chord Arc Comparison Sweep
variable {n K : ℕ} {S : ℕ → ℂ} {f : ℕ → ℕ} {ε d t b R : ℝ}


set_option exponentiation.threshold 5000 in
theorem accepted_band : ∀ᶠ n : ℕ in atTop,
    ∀ f, Profile n f → rejected n f = false →
    ∀ d t : ℝ, (√(n:ℝ))^(-(2:ℝ)/3) ≤ d → d ≤ (√(n:ℝ))^(-(1:ℝ)/3) →
    t ≤ 2*d → ∀ z : Chord.Circle,
    exp (-4)*angleConstant*√(n:ℝ)*(min 1 (‖z.val-1‖/d))^2 ≤
      ∑ k ∈ (Icc 1 (lowEnd n)).filter (fun k : ℕ => 1/d ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2/d),
        (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t)*(D z.val k)^2 := by
  have room := scale_bounds (ι:=fun n => More (Tests n) n) 4200 tests_card
  filter_upwards [angle_band,room] with n h big
  intro f hf ok
  exact h (More (Tests n) n) (checked n) f hf (clean f ok).2
    (chord_cover n) big.2.2.1

theorem small_gap (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2*(√(n:ℝ))^(-(1:ℝ)/3) ≤ ε := by
  have u := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp Limit.grow_sqrt
  filter_upwards [u.eventually (eventually_ge_atTop (2/ε))] with n h
  rw [neg_div,Real.rpow_neg (by positivity),←div_eq_mul_inv]
  change 2/ε ≤ (√(n:ℝ))^((1:ℝ)/3) at h
  have q := lt_of_lt_of_le (by positivity : 0 < 2/ε) h
  exact (div_le_iff₀ q).mpr (by rw [mul_comm]; exact (div_le_iff₀ he).mp h)

def tolerance (γ : ℝ) := (1-γ)/100

theorem trace_range {γ : ℝ} (hg : 0 < γ) (hu : γ < 1)
    (r : ℕ → ℕ) (hr : Tendsto (fun n => (r n:ℝ)^2 / √(n:ℝ)) atTop (𝓝 (γ / Limit.alpha))) :
    ∀ᶠ n : ℕ in atTop, ∀ S : ℕ → ℂ,
      (∀ k : ℕ, 1 ≤ k → k ≤ lowEnd n → 0 < ‖S k‖ ∧
        ‖S k‖ ≤ (1+tolerance γ)*(r n:ℝ)) →
      TraceRange n (tolerance γ) S := by
  filter_upwards [AllScale.gamma_cap hg hu r hr] with n h
  intro S ref k kl ku
  obtain ⟨a,b⟩ := ref k kl ku
  exact ⟨a,(pow_le_pow_left₀ (norm_nonneg _) b 2).trans h⟩

#print axioms accepted_band
#print axioms small_gap
#print axioms trace_range
end OPAC038.Tilt.ExactDegree
