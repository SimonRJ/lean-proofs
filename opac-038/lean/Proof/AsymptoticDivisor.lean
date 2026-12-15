import Divisor
import LimitRatio
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ZetaValues

/-!
# Leading term of the summatory divisor function

The finite hyperbola identity is an exact infinite sum of triangular
numbers because the extra summands vanish. Dividing by the triangular
number at n gives a summable majorant 2/k². Tannery's theorem and the
Basel sum evaluate the limit without a partition asymptotic.
-/

noncomputable section
open Topology Filter Real Finset
namespace OPAC038.Limit
open Moment

theorem tri_real (n : ℕ) :
    2 * (tri n : ℝ) = (n : ℝ) * (n + 1 : ℝ) := by
  exact_mod_cast tri_eq n

theorem tri_real_pos {n : ℕ} (hn : 0 < n) : 0 < (tri n : ℝ) := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  have t : 0 < (n : ℝ) * (n + 1 : ℝ) := by positivity
  linarith only [t,tri_real n]

theorem quotient_scale_limit (k : ℕ) :
    Tendsto (fun n : ℕ => ((n/k:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 (1 / (k:ℝ))) := by
  by_cases hk : k = 0
  · simp [hk,tendsto_const_nhds]
  have hkr : 0 < (k:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk)
  have e : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have b := (tendsto_const_nhds (x := 1 / (k:ℝ))).sub e
  rw [sub_zero] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' b tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have low : n ≤ k * (n/k+1) := by
      have a := Nat.mod_add_div n k
      have c := Nat.mod_lt n (Nat.pos_of_ne_zero hk)
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have l : (n:ℝ) ≤ (k:ℝ) * (((n/k:ℕ):ℝ) + 1) := by exact_mod_cast low
    change 1 / (k:ℝ) - 1 / (n:ℝ) ≤ ((n/k:ℕ):ℝ) / (n:ℝ)
    rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hkr hp]
    linarith only [l]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ hp hkr,one_mul,mul_comm]
    exact_mod_cast Nat.mul_div_le n k

def triRatio (n k : ℕ) := (tri (n/k) : ℝ) / (tri n : ℝ)

theorem triRatio_limit (k : ℕ) :
    Tendsto (fun n : ℕ => triRatio n k) atTop (𝓝 (1 / (k:ℝ)^2)) := by
  have a := quotient_scale_limit k
  have e : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (a.mul (a.add e)).div ((tendsto_const_nhds (x := (1:ℝ))).add e)
    (by norm_num)
  rw [add_zero,add_zero,div_one,← sq,div_pow,one_pow] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have t : (tri n:ℝ) = (n:ℝ) * ((n:ℝ)+1) / 2 := by linarith only [tri_real n]
  have u : (tri (n/k):ℝ) = ((n/k:ℕ):ℝ) * (((n/k:ℕ):ℝ)+1) / 2 := by
    linarith only [tri_real (n/k)]
  rw [Pi.div_apply,triRatio,t,u]
  rw [← add_div,show 1 + 1/(n:ℝ) = ((n:ℝ)+1) / n by rw [add_div,div_self hp.ne']]
  field_simp
  ring

theorem triRatio_bound {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ‖triRatio n k‖ ≤ 2 * (1 / (k:ℝ)^2) := by
  by_cases hk : k = 0
  · simp [hk,triRatio,tri,total]
  have kp : 0 < (k:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk)
  have tn := tri_real_pos hn
  rw [triRatio,Real.norm_eq_abs,abs_of_nonneg (by positivity),← mul_div_assoc,mul_one,
    div_le_div_iff₀ tn (by positivity)]
  have upper : (tri (n/k) : ℝ) ≤ ((n/k:ℕ):ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast Divisor.tri_le_square _
  have q : (k:ℝ) * ((n/k:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n k
  have z := pow_le_pow_left₀ (by positivity) q 2
  have b := mul_le_mul_of_nonneg_right upper (sq_nonneg (k:ℝ))
  linarith only [b,z,tri_real n,Nat.cast_nonneg (α:=ℝ) n]

theorem total_to_range (f : ℕ → ℕ) (h : f 0 = 0) (n : ℕ) :
    (total n f : ℝ) = ∑ i ∈ range (n+1), (f i : ℝ) := by
  induction n with
  | zero => simp [total,h]
  | succ n ih => rw [total, Nat.cast_add,ih,sum_range_succ _ (n+1)]

theorem divisor_tsum (n : ℕ) :
    (total n Moment.sigma : ℝ) / (tri n : ℝ) = ∑' k : ℕ, triRatio n k := by
  rw [Divisor.«prefix»,total_to_range _ (by simp [tri,total]),sum_div]
  symm
  apply tsum_eq_sum
  intro k hk
  have lt : n < k := by rw [mem_range] at hk; omega
  simp [triRatio,Nat.div_eq_of_lt lt,tri,total]

theorem divisor_limit :
    Tendsto (fun n : ℕ => (total n Moment.sigma : ℝ) / Moment.tri n) atTop (𝓝 (alpha ^ 2)) := by
  have d : Summable (fun k : ℕ => 2 * (1 / (k:ℝ)^2)) :=
    hasSum_zeta_two.summable.mul_left 2
  have h := tendsto_tsum_of_dominated_convergence (f:=triRatio)
    (g:=fun k : ℕ => 1 / (k:ℝ)^2) (𝓕:=atTop) d triRatio_limit
    (by filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using triRatio_bound hn)
  rw [hasSum_zeta_two.tsum_eq] at h
  simp_rw [divisor_tsum]
  rw [alpha,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  exact h

#print axioms quotient_scale_limit
#print axioms triRatio_limit
#print axioms triRatio_bound
#print axioms divisor_tsum
#print axioms divisor_limit
end OPAC038.Limit
