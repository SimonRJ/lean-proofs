import GapScales

/-! The cutoff and radial comparisons allow an extra factor
2^(d/100) at the upper end of the old scale bracket. -/
noncomputable section
open Real
namespace OPAC038.Tilt.FlexGap
open Sweep

variable {d L M K : ℕ} {t : ℝ}

theorem bracket (hd : 64 ≤ d) (l : 2^(8*d) ≤ L) (u : L ≤ 2^(8*d+d/100))
    (v : L ≤ 5*M) (w : M ≤ 4*L) : 2^(8*d-3) ≤ M ∧ M ≤ 2^(8*d+2+d/100) := by
  have a : 2^(8*d) = 2^(8*d-3)*2^3 := by
    rw [← pow_add,Nat.sub_add_cancel (by omega : 3 ≤ 8*d)]
  have b : 2^(8*d+2+d/100) = 2^(8*d+d/100)*2^2 := by
    rw [← pow_add,show 8*d+d/100+2 = 8*d+2+d/100 by omega]
  constructor <;> omega

theorem cutoffs (hd : 64 ≤ d) (a : 2^(8*d-3) ≤ M) (b : M ≤ 2^(8*d+2+d/100)) (c : cutoff_range M K) :
    reach d ≤ K ∧ 1000*K ≤ 2^(8*d) := by
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (Nat.zero_le K)
    refine le_trans ?_ ((Nat.pow_le_pow_left a 4).trans c.1)
    unfold reach
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (Nat.zero_le _)
    rw [mul_pow]
    refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left
      (by decide : 1000 ≤ 2^10) 10) (c.2.trans (Nat.pow_le_pow_left b 9))) ?_
    rw [← pow_mul,← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem radial (hd : 64 ≤ d) (a : 2^(8*d-3) ≤ M) (b : M ≤ 2^(8*d+2+d/100)) (c : gap_range M t) : gaps d t := by
  obtain ⟨p,lo,hi⟩ := c
  have u : (M:ℝ) ≤ (2:ℝ)^(8*d+2+d/100) := by exact_mod_cast b
  have l : (2:ℝ)^(8*d-3) ≤ (M:ℝ) := by exact_mod_cast a
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [mul_pow]
    have e : 2^6*(M:ℝ)^2 ≤ ((2:ℝ)^(lowerExp d))^3 := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) u 2) (by positivity : (0:ℝ) ≤ 2^6))
      rw [← pow_mul,← pow_add,← pow_mul]
      exact pow_mono _ _ (by unfold lowerExp;omega)
    linarith only [lo,mul_le_mul_of_nonneg_right e (pow_nonneg p.le 3)]
  · apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [mul_pow,one_pow]
    have e : 2^3*((2:ℝ)^(2*d))^3 ≤ M := by
      rw [← pow_mul,← pow_add]
      exact (pow_mono _ _ (by omega)).trans l
    linarith only [hi,mul_le_mul_of_nonneg_right e (pow_nonneg p.le 3)]


#print axioms bracket
#print axioms cutoffs
#print axioms radial
end OPAC038.Tilt.FlexGap
