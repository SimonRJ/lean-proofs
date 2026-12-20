import AllAngleSize

/-! The prescribed real intermediate interval fits below the cutoff. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Chord
variable {ι : Type} [Fintype ι] {L n : ℕ} {a : ι → Fin n → ℝ} {f : ℕ → ℕ}


theorem intermediate_fit : ∀ᶠ n : ℕ in atTop,
    2 * (√(n:ℝ))^((2:ℝ)/3) ≤ (√(n:ℝ))^((17:ℝ)/20) := by
  filter_upwards [Limit.grow_sqrt.eventually (eventually_ge_atTop (64:ℝ))] with n h
  have h₁ : 1 ≤ √(n:ℝ) := by linarith
  have t : (2:ℝ) ≤ (√(n:ℝ))^((1:ℝ)/6) := by
    apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity),
      show (1:ℝ)/6 * ((6:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
    linarith only [h]
  refine (mul_le_mul_of_nonneg_right t (by positivity :
      0 ≤ (√(n:ℝ))^((2:ℝ)/3))).trans ?_
  rw [← Real.rpow_add (by linarith : 0 < √(n:ℝ))]
  exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)

theorem intermediate_scale {M d : ℝ} (hM : 1 ≤ M)
    (lo : M^(-(2:ℝ)/3) ≤ d) (hi : d ≤ M^(-(1:ℝ)/3)) :
    0 < d ∧ M^((1:ℝ)/3) ≤ 1/d ∧ 1/d ≤ M^((2:ℝ)/3) ∧ 1/d ≤ M := by
  have m : 0 < M := zero_lt_one.trans_le hM
  rw [neg_div,Real.rpow_neg m.le,← one_div] at lo hi
  have h := lt_of_lt_of_le (by positivity) lo
  have g := one_div_le_one_div_of_le h hi
  have b := one_div_le_one_div_of_le (by positivity) lo
  rw [one_div_one_div] at g b
  refine ⟨h,g,b,b.trans ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le hM (by norm_num : (2:ℝ)/3 ≤ 1)).trans_eq
    (Real.rpow_one _)

#print axioms intermediate_fit
#print axioms intermediate_scale
end OPAC038.Tilt.ExactDegree
