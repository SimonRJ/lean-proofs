import AllProfileDecayPrefix
import AllProfileDecayTerm

/-! All six damped moments with a common explicit constant. No accuracy,
depth or damping parameter enters the exceptional set. -/
noncomputable section
open Filter Real Finset Topology
namespace OPAC038.Tilt.ExactDegree

def decayConstant (ξ : ℝ) := (1+4/ξ)*(20/ξ+1)

theorem decayConstant_pos {ξ : ℝ} (p : 0 < ξ) : 0 < decayConstant ξ := by
  unfold decayConstant
  positivity

theorem decay :
    ∀ᶠ n : ℕ in atTop, ∀ f, Profile n f → rejected n f = false →
      ∀ a ξ R : ℝ, 0 < a → a ≤ (√(n:ℝ))^(-(1:ℝ)/3) → 0 < ξ → 0 < R →
      ∀ D : ℕ → ℝ, (∀ k : ℕ, 1 ≤ k → k ≤ lowEnd n → R*exp (-(k:ℝ)*ξ*a/4) ≤ D k) →
      ∀ j h : ℕ, 1 ≤ j → j ≤ 2 → h ≤ 2 →
      ∑ k ∈ Icc 1 (lowEnd n), (Sweep.cycles f k:ℝ) * (k:ℝ)^j *
          exp (-(k:ℝ)*ξ*a) / (D k)^h ≤ decayConstant ξ * √(n:ℝ) / (R^h*a^j) := by
  filter_upwards [paper_bounds (ι:=Family) 4200 tests_card, Decay.first 4200] with n b t
  intro f hf ok a ξ R p amax u r D den j h jp jl hh
  obtain ⟨one,pass⟩ := clean f ok
  have q := t f (b (checked n) f hf one pass) a p amax ξ u
  refine (le_div_iff₀ (by positivity)).mpr ?_
  rw [sum_mul,show Icc 1 (lowEnd n) = Ico 1 (lowEnd n + 1) by
    ext k; rw [mem_Ico,mem_Icc]; omega, sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left q
    (by positivity : 0 ≤ (1+4/ξ)*a)).trans_eq ?_)
  · rw [Finset.mul_sum]
    apply sum_le_sum
    intro k hk
    rw [Nat.add_comm 1 k, ← Nat.cast_succ]
    exact Decay.term (Nat.cast_nonneg _) (Nat.cast_nonneg _) p u r
      (den (k+1) (by omega) (mem_range.mp hk)) jp jl hh
  · unfold decayConstant
    field_simp
    ring

#print axioms decayConstant_pos
#print axioms decay
end OPAC038.Tilt.ExactDegree

