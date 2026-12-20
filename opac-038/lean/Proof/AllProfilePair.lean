import AllProfileBand
import AllSharp

/-! One pair in different blocks, with a fixed positive reserve for every
fixed parameter below one. This applies in all sufficiently large degrees
and simultaneously to all real phase choices, including collisions. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Chord Arc Comparison Sweep
variable {n K : ℕ} {S : ℕ → ℂ} {f : ℕ → ℕ} {ε d t b R : ℝ}

variable {γ : ℝ}

theorem gamma_payment_pos (hu : γ < 1) : 0 < paymentFactor (tolerance γ) :=
  paymentFactor_pos (by unfold tolerance;linarith)

theorem pair_uniform (hg : 0 < γ) (hu : γ < 1)
    (r : ℕ → ℕ) (hr : Tendsto (fun n => (r n:ℝ)^2 / √(n:ℝ)) atTop (𝓝 (γ / Limit.alpha))) :
    ∀ᶠ n : ℕ in atTop, ∀ f, Profile n f → rejected n f = false →
    ∀ d t b R : ℝ, (√(n:ℝ))^(-(2:ℝ)/3) ≤ d → d ≤ (√(n:ℝ))^(-(1:ℝ)/3) →
    d/2 ≤ t → t ≤ 2*d → (1-tolerance γ)*t ≤ b → b ≤ 2*d → 0 < R →
    ∀ S : ℕ → ℂ, (∀ k : ℕ, 1 ≤ k → k ≤ lowEnd n → 0 < ‖S k‖ ∧
      ‖S k‖ ≤ (1+tolerance γ)*(r n:ℝ)) → BandCeiling n d R S →
    ∀ z : Arc.C, weylLog z (exp (-b)) +
      paymentFactor (tolerance γ) * (Sweep.V z d + √(n:ℝ)/R^2 * Sweep.U z d) ≤
      Sweep.deficit z (exp (-t)) f S (lowEnd n) := by
  have he : 0 < tolerance γ := by unfold tolerance;linarith
  have hs : tolerance γ ≤ 1/100 := by unfold tolerance;linarith
  filter_upwards [trace_range hg hu r hr,sharp_arc _ he,accepted_band,
    small_gap he,eventually_gt_atTop (0:ℕ)] with n tr sharp band tiny hn
  intro f hf ok d t b R lo hi td dt sep cap pr S glob localBound z
  have p : 0 < d := lt_of_lt_of_le (by positivity) lo
  have a : (√(n:ℝ))^(-(2:ℝ)/3)/2 ≤ t := by linarith only [lo,td]
  have u : t ≤ 2*(√(n:ℝ))^(-(1:ℝ)/3) := by linarith only [hi,dt]
  exact pair_payment hn he hs (by linarith only [p,td]) (u.trans tiny) sep cap
    (by linarith only [tiny,hs,cap,hi]) pr z (tr S glob) localBound (sharp f ok t a u z)
    (band f hf ok d t lo hi dt z)

#print axioms gamma_payment_pos
#print axioms pair_uniform
end OPAC038.Tilt.ExactDegree
