import AllObstructionWindow

/-! The first-crossing rank asymptotic uses only nearest-square bounds,
not a joint selection or the exceptional set. -/
noncomputable section
open Real Filter Topology Finset
namespace OPAC038.Tilt.ExactDegree
open Limit Singletons Moment

private theorem close_scale {M : ℕ → ℕ} (a : ∀ᶠ n in atTop, Obstruction.Nearest n (M n)) :
    Tendsto (fun k => (M k:ℝ)/√(k:ℝ)) atTop (𝓝 1) := by
  have q : Tendsto (fun k : ℕ => 1/√(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Limit.grow_sqrt
  have l := (tendsto_const_nhds (x:=(1:ℝ))).sub q
  have u := (tendsto_const_nhds (x:=(1:ℝ))).add q
  rw [sub_zero] at l
  rw [add_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [a,eventually_gt_atTop 0] with k hk hn
    have p : 0 < √(k:ℝ) := by positivity
    have t := div_le_div_of_nonneg_right (Obstruction.nearest_bounds hk).1 p.le
    rw [sub_div,div_self p.ne'] at t
    exact t
  · filter_upwards [a,eventually_gt_atTop 0] with k hk hn
    have p : 0 < √(k:ℝ) := by positivity
    have t := div_le_div_of_nonneg_right (Obstruction.nearest_bounds hk).2 p.le
    rw [add_div,div_self p.ne'] at t
    exact t

theorem flex_rank (r : ℕ → ℕ)
    (h : ∀ᶠ n in atTop, ∃ M : ℕ, Obstruction.Nearest n M ∧
      16*M ≤ 25*(r n * r n) ∧ (r n : ℝ) ≤ (1+Growth.step M)*(4/5*√(M:ℝ))+1) :
    Tendsto (fun n => (r n:ℝ)^2 / √(n:ℝ)) atTop (𝓝 (16/25:ℝ)) := by
  classical
  let Q (n m : ℕ) := Obstruction.Nearest n m ∧
      16*m ≤ 25*(r n * r n) ∧ (r n : ℝ) ≤ (1+Growth.step m)*(4/5*√(m:ℝ))+1
  let M (n : ℕ) := if u : ∃ m, Q n m then Classical.choose u else 0
  have H : ∀ᶠ n in atTop, Q n (M n) := by
    filter_upwards [h] with n hn
    change ∃ m, Q n m at hn
    rw [show M n = _ from dif_pos hn]
    exact Classical.choose_spec hn
  have N := H.mono fun _ hn => hn.1
  have m : Tendsto (fun n => (M n:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [Limit.grow_sqrt.eventually (eventually_ge_atTop (b+1)),N] with n hn e
    linarith only [hn,(Obstruction.nearest_bounds e).1]
  have t : Tendsto (fun k => Growth.step (M k)) atTop (𝓝 0) := by
    have u := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
      (Real.tendsto_log_atTop.comp m)).inv_tendsto_atTop
    apply u.congr'
    filter_upwards with k
    rw [Growth.step,Real.rpow_neg (Real.log_natCast_nonneg _)]
    rfl
  have q : Tendsto (fun k => 1/√(M k:ℝ)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    apply tendsto_atTop.2
    intro b
    filter_upwards [m.eventually (eventually_ge_atTop (b^2))] with k hk
    exact (le_abs_self b).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hk)
  have w := ((((t.const_add (1:ℝ)).mul_const (4/5)).add q).pow 2)
  norm_num at w
  have z : Tendsto (fun k => (r k:ℝ)^2 / M k) atTop (𝓝 (16/25:ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w
    · filter_upwards [H,m.eventually (eventually_gt_atTop 0)] with k hk pm
      have q : 16*(M k:ℝ) ≤ 25*((r k:ℝ)*r k) := by exact_mod_cast hk.2.1
      rw [le_div_iff₀ pm]
      linarith only [q]
    · filter_upwards [H,m.eventually (eventually_gt_atTop 0)] with k hk pm
      have e := div_le_div_of_nonneg_right hk.2.2 (Real.sqrt_nonneg (M k:ℝ))
      rw [add_div,← mul_assoc,mul_div_cancel_right₀ _ (by positivity)] at e
      have y := pow_le_pow_left₀ (by positivity) e 2
      rwa [div_pow,sq_sqrt pm.le,one_div] at y
  have b := z.mul (close_scale N)
  rw [mul_one] at b
  apply b.congr'
  filter_upwards [m.eventually (eventually_gt_atTop 0)] with k hk
  rw [←mul_div_assoc,div_mul_cancel₀ _ hk.ne']

#print axioms flex_rank
end OPAC038.Tilt.ExactDegree
