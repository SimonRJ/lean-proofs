import AllMomentCycles
import AllTested
import AllTestsCard
import AllExactScale

/-! The second and fourth high-frequency moments of Lemma 3,
simultaneously for every column passing the one exact-degree family. -/
noncomputable section
open Filter Real Finset
namespace OPAC038.Tilt.ExactDegree

theorem high_moments :
    ∀ᶠ n : ℕ in atTop, ∀ f, Profile n f → rejected n f = false →
    (√(n:ℝ))^3 / 32768 ≤ (∑ k ∈ Ioc (lowEnd n) n, (k:ℝ)^2 * Sweep.cycles f k) ∧
    (∑ k ∈ Ioc (lowEnd n) n, (k:ℝ)^2 * Sweep.cycles f k) ≤ 784 * (√(n:ℝ))^3 ∧
    (∑ k ∈ Ioc (lowEnd n) n, (k:ℝ)^4 * Sweep.cycles f k) ≤ 442432 * (√(n:ℝ))^5 := by
  filter_upwards [scale_bounds (ι:=fun n => More (Tests n) n) 4200 tests_card,
    eventually_gt_atTop (0:ℕ)] with n size hn
  intro f hf ok
  exact cycle_moments hn hf (clean f ok).2 size.2.2.1 size.2.2.2

#print axioms high_moments
end OPAC038.Tilt.ExactDegree
