import AllProfileMass
import AllProfileStep

/-! Lower partition bound for every integer degree via the exact Euler
recurrence. The exponent of the polynomial need not be sharp for
conditional concentration with a logarithmic test budget. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.Tilt.AllProfile
open Singletons Limit

theorem lower_step {c : ℝ} {n : ℕ} (hc : 0 < c) (hm : 2048 ≤ √(n:ℝ))
    (ih : ∀ j < n, trial c j ≤ p j) : trial c n ≤ p n := by
  let M := √(n:ℝ)
  have np : 0 < (n:ℝ) := (Real.sqrt_pos.mp (by linarith only [hm]))
  have g (i : ℕ) (_ : i ∈ range ⌊M⌋₊) :
      trial c n * mass M (Limit.alpha*((i:ℝ)+1)/M) ≤
        ∑ d ∈ range (n+1), stepMass n (i+1) d := by
    simpa only [Nat.cast_succ] using mass_step hc hm ih (Nat.succ_pos i)
  apply le_of_mul_le_mul_left _ np
  have q := mul_le_mul_of_nonneg_left (mass_sum hm) (trial_pos hc n).le
  rw [Real.sq_sqrt np.le,mul_sum,mul_comm _ (n:ℝ)] at q
  exact q.trans ((sum_le_sum g).trans (rect_lower n _))

theorem partition_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * exp (2*Limit.alpha*√(n:ℝ)) / ((n:ℝ)+1)^4096 ≤
      (Singletons.p n:ℝ) := by
  let c := exp (-(2*Limit.alpha*2048))
  have hc : 0 < c := exp_pos _
  refine ⟨c,hc,?_⟩
  intro n
  change trial c n ≤ p n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_total 2048 (√(n:ℝ)) with h|h
    · exact lower_step hc h ih
    have hp : (1:ℝ) ≤ p n := by
      have q := Limit.positive_p n
      have e : 0 < p n := by exact_mod_cast q
      exact_mod_cast e
    refine le_trans ?_ hp
    rw [trial,div_le_one (by positivity)]
    refine le_trans ?_ (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) n]))
    unfold c
    rw [← Real.exp_add, Real.exp_le_one_iff]
    linarith only [mul_le_mul_of_nonneg_left h Limit.alpha_pos.le]

#print axioms lower_step
#print axioms partition_lower
end OPAC038.Tilt.AllProfile
