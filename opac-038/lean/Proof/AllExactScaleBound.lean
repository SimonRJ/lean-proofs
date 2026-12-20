import AllExactScale

/-! Converting the integer tilting estimates to the paper's real scale. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Tilt.ExactDegree
open Limit


def CMT (d n : ℕ) := (256028 + 16*(d:ℝ))*√(n:ℝ)*Real.log (√(n:ℝ))

theorem length_upper {n : ℕ} (hn : 0 < n) :
    (lengthScale n:ℝ) ≤ 2*√(n:ℝ) := by
  have b : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have a : 1 ≤ Limit.alpha := Saddle.alpha_bounds.1
  linarith only [(length_bounds n).2,div_le_self (sqrt_nonneg (n:ℝ)) a,b]

theorem low_le_degree (n : ℕ) : lowEnd n ≤ n := by
  by_cases h : n = 0
  · simp [h,lowEnd,Real.zero_rpow (by norm_num : (17:ℝ)/20 ≠ 0)]
  have b : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have v : (√(n:ℝ))^((17:ℝ)/20) ≤ (n:ℝ) := by
    have e := Real.rpow_le_rpow_of_exponent_le b (by norm_num : (17:ℝ)/20 ≤ 1)
    rw [Real.rpow_one] at e
    exact e.trans ((le_self_pow₀ b (by decide : 2 ≠ 0)).trans_eq (Real.sq_sqrt (Nat.cast_nonneg n)))
  exact_mod_cast ((Nat.floor_le (by positivity : 0 ≤ (√(n:ℝ))^((17:ℝ)/20))).trans v)

theorem cap_log {ι : ℕ → Type} [∀ n,Fintype (ι n)] (d : ℕ)
    (size : ∀ᶠ n in atTop, Fintype.card (ι n) ≤ (n+1)^d) :
    ∀ᶠ n : ℕ in atTop, (lengthScale n:ℝ)*(1 + Tilt.slack (ι n) n) ≤ CMT d n := by
  filter_upwards [slack_log d size,eventually_gt_atTop (0:ℕ)] with n h hn
  have b := slack_nonnegative (ι n) n
  have c : 1 + Tilt.slack (ι n) n ≤ (64007 + 4*(d:ℝ))*log (n:ℝ) := by linarith
  refine (mul_le_mul (length_upper hn) c (by positivity) (by positivity)).trans_eq ?_
  unfold CMT
  rw [Real.log_sqrt (by positivity)]
  ring

theorem prefix_cycles (f : ℕ → ℕ) (one : 1 ≤ f 1) (j : ℕ) (hj : 0 < j) :
    weight j (Sweep.cycles f) + 1 = weight j f := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => simpa [weight,total,Sweep.cycles] using Nat.sub_add_cancel one
    | succ j =>
      have c : Sweep.cycles f (j+1+1) = f (j+1+1) := by unfold Sweep.cycles; split <;> omega
      have t := ih (by omega)
      change weight (j+1) (Sweep.cycles f) + (j+1+1)*Sweep.cycles f (j+1+1) + 1 =
        weight (j+1) f + (j+1+1)*f (j+1+1)
      rw [c,add_right_comm,t]

theorem shift_bound {d n j : ℕ} {f : ℕ → ℕ} (hj : 0 < j)
    (h : |(weight j f:ℝ) - (j:ℝ)*lengthScale n| ≤ CMT d n * √(j:ℝ) + (j:ℝ)^2) :
    |(weight j f:ℝ) - (j:ℝ)*(√(n:ℝ)/Limit.alpha)| ≤ CMT d n * √(j:ℝ) + 2*(j:ℝ)^2 := by
  have q : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have r := (length_bounds n).1
  have t : |(j:ℝ)*lengthScale n - (j:ℝ)*(√(n:ℝ)/Limit.alpha)| ≤ (j:ℝ)^2 := by
    rw [← mul_sub,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr r)),sq]
    exact mul_le_mul_of_nonneg_left (by linarith only [q,(length_bounds n).2]) (Nat.cast_nonneg _)
  exact (abs_sub_le _ _ _).trans ((add_le_add h t).trans_eq (by ring))

#print axioms cap_log
#print axioms prefix_cycles
#print axioms shift_bound
end OPAC038.Tilt.ExactDegree
