import AnalyticHeights
import FixedPointLimit

/-! Integer tilting length and cutoff for every large degree. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Tilt.ExactDegree
open Limit

def lengthScale (n : ℕ) := ⌈√(n:ℝ) / Limit.alpha⌉₊

def lowEnd (n : ℕ) := ⌊(√(n:ℝ))^((17:ℝ)/20)⌋₊

theorem length_bounds (n : ℕ) :
    √(n:ℝ) / Limit.alpha ≤ (lengthScale n:ℝ) ∧
    (lengthScale n:ℝ) < √(n:ℝ) / Limit.alpha + 1 := by
  have h := alpha_pos
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩

theorem length_lower (n : ℕ) : √(n:ℝ)/2 ≤ (lengthScale n:ℝ) := by
  have a : Limit.alpha ≤ 36/25 := Saddle.alpha_bounds.2
  exact (div_le_div_of_nonneg_left (by positivity) alpha_pos (by linarith)).trans
    (length_bounds n).1

theorem length_positive {n : ℕ} (hn : 0 < n) : 0 < lengthScale n := by
  have a : 0 < (lengthScale n:ℝ) :=
    lt_of_lt_of_le (by positivity) (length_lower n)
  exact_mod_cast a

theorem length_sq (n : ℕ) : lengthScale n ^ 2 ≤ 16*n := by
  by_cases h : n = 0
  · simp [h,lengthScale]
  have a : 1 ≤ Limit.alpha := Saddle.alpha_bounds.1
  have b : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have c : (lengthScale n:ℝ) ≤ 4*√(n:ℝ) := by
    linarith only [(length_bounds n).2,div_le_self (sqrt_nonneg (n:ℝ)) a,b]
  have d := pow_le_pow_left₀ (by positivity) c 2
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),show (4:ℝ)^2 = 16 by norm_num] at d
  exact_mod_cast d

theorem length_ratio : Tendsto (fun n => (lengthScale n:ℝ) / (√(n:ℝ) / Limit.alpha))
    atTop (𝓝 1) := by
  have ha := alpha_pos
  have h : Tendsto (fun n : ℕ => Limit.alpha / √(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow_sqrt
  have u := h.const_add (1:ℝ)
  rw [add_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (one_le_div (by positivity)).mpr (length_bounds n).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine (div_le_div_of_nonneg_right (length_bounds n).2.le (by positivity)).trans_eq ?_
    rw [add_div,div_self (by positivity), one_div_div]

theorem length_limit : Tendsto (fun n => (lengthScale n:ℝ) / √(n:ℝ))
    atTop (𝓝 (1/Limit.alpha)) := by
  have t := length_ratio.div_const Limit.alpha
  apply t.congr'
  filter_upwards with n
  rw [div_div_eq_mul_div, mul_div_right_comm, mul_div_cancel_right₀ _ alpha_pos.ne']

theorem low_ratio : Tendsto (fun n => (lowEnd n:ℝ) / √(n:ℝ)) atTop (𝓝 0) := by
  let g : ℝ := 1-17/20
  have z : Tendsto (fun n : ℕ => ((√(n:ℝ))^g)⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (by unfold g;norm_num : 0 < g)).comp grow_sqrt).inv_tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
  · filter_upwards with n; positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine (div_le_div_of_nonneg_right (Nat.floor_le (by positivity :
      0 ≤ (√(n:ℝ))^((17:ℝ)/20))) (by positivity)).trans_eq ?_
    rw [show g = 1-17/20 from rfl,Real.rpow_sub (by positivity),Real.rpow_one, inv_div]

theorem low_bound : ∀ᶠ n : ℕ in atTop, 128 * lowEnd n ≤ lengthScale n := by
  filter_upwards [low_ratio.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/256)),
      eventually_gt_atTop (0:ℕ)] with n h hn
  have t := (div_lt_iff₀ (by positivity : 0 < √(n:ℝ))).mp h
  have v : 128 * (lowEnd n:ℝ) ≤ lengthScale n := by linarith only [length_lower n,t]
  exact_mod_cast v

#print axioms length_ratio
#print axioms length_limit
#print axioms low_bound
end OPAC038.Tilt.ExactDegree
