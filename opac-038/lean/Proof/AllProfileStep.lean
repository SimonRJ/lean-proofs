import AllProfileKernel
import AllProfileTrial
import AllProfileEuler

/-! Pointwise comparison with a signed geometric minorant. Its sign
outside the Euler rectangle allows summation over the entire half-line. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.Tilt.AllProfile
open Singletons Limit

theorem mass_step {c : ℝ} {n r : ℕ} (hc : 0 < c) (hm : 2048 ≤ √(n:ℝ))
    (ih : ∀ j < n, trial c j ≤ p j) (hr : 0 < r) :
    trial c n * mass (√(n:ℝ)) (Limit.alpha*r/√(n:ℝ)) ≤
      ∑ d ∈ range (n+1), stepMass n r d := by
  let M := √(n:ℝ)
  let t := Limit.alpha*r/M
  have mp : 0 < M := by unfold M;linarith only [hm]
  have ap := Limit.alpha_pos
  have tp : 0 < t := by unfold t;positivity
  have fin : HasSum (stepMass n r) (∑ d ∈ range (n+1), stepMass n r d) := by
    apply hasSum_sum_of_ne_finset_zero
    intro d hd
    rw [mem_range] at hd
    have w : d ≤ r*d := Nat.le_mul_of_pos_left d hr
    rw [stepMass,if_neg (by omega)]
  apply hasSum_le _ ((kernel_sum M tp).mul_left (trial c n)) fin
  intro d
  let x := Limit.alpha*(↑(r*d):ℝ)/M
  have e : t*d = x := by unfold x t;push_cast; ring
  have xp : 0 ≤ x := by unfold x; positivity
  have tr := trial_pos hc n
  rw [e,mul_left_comm]
  by_cases hd : d = 0
  · subst d;simp [stepMass]
  have l : 0 < r*d := Nat.mul_pos hr (Nat.pos_of_ne_zero hd)
  rw [stepMass]
  split
  · rename_i h
    have v := trial_le hc h (by linarith only [hm])
    dsimp only at v
    rw [mul_assoc] at v
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (kernel_le mp xp) tr.le).trans (v.trans (ih _ (by omega))))
      (Nat.cast_nonneg _)
  · rename_i h
    have mx : M ≤ x := by
      unfold x
      rw [le_div_iff₀ mp,← sq,show M^2 = (n:ℝ) from Real.sq_sqrt (by positivity)]
      exact (show (n:ℝ) ≤ (↑(r*d):ℝ) by exact_mod_cast (by omega : n ≤ r*d)).trans
        (le_mul_of_one_le_left (by positivity) a_bounds.1)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos tr.le ((kernel_le mp xp).trans (kernel_cut hm mx)))

#print axioms mass_step
end OPAC038.Tilt.AllProfile
