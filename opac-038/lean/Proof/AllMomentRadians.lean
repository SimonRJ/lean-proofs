import AllMomentRadiansBase
import AllSharp

/-! Every accepted profile satisfies the asymptotically sharp logarithmic
floor of Lemma 3 in radians with the parameter s = √n / α. -/
noncomputable section
open Real Finset Filter Topology
namespace OPAC038.Tilt.ExactDegree

theorem sharp_radians (ε : ℝ) (hε : 0 < ε) (le : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f, rejected n f = false →
    ∀ t : ℝ, (√(n:ℝ))^(-(2:ℝ)/3)/2 ≤ t → t ≤ 2*(√(n:ℝ))^(-(1:ℝ)/3) →
    ∀ u : ℝ, (1-ε)*(√(n:ℝ)/Limit.alpha)/2 * log (1 + ‖Complex.exp ((u:ℂ)*Complex.I)-1‖^2 /
      (4*sinh (t/2)^2)) ≤
    ∑ k ∈ Icc 1 (lowEnd n), (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t)*(1-cos ((k:ℝ)*u)) := by
  filter_upwards [sharp_arc ε hε] with n h
  intro f ok t lo hi u
  exact to_radians le (h f ok t lo hi (phasePoint u))

#print axioms sharp_radians
end OPAC038.Tilt.ExactDegree
