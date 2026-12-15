import AllObstructionWindow

/-! The actual limiting rank along any cofinal sequence of the original
fitted samples. The constant upper rank bound 129/200 is not used. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.AllScale
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Saddle WindowLaw
variable {P M : ℕ} {t : List ℕ}

private theorem last_jump {b : ℕ} (sp : 0 < Growth.step M)
    (lo : 25*P^2 < 16*M) (round : (b:ℝ)-1 < Growth.step M * P) :
    (↑(P+b):ℝ) ≤ (1+Growth.step M)*(4/5*√(M:ℝ)) + 1 := by
  have a : (P:ℝ) ≤ 4/5*√(M:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [show 25*(P:ℝ)^2 < 16*M by exact_mod_cast lo]
  rw [Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_left a sp.le,a,round]

private theorem tail_bound (sp : 0 < Growth.step M) (g : Growth.Tail M P t)
    (hi : (P:ℝ) ≤ (1+Growth.step M)*(4/5*√(M:ℝ))+1) :
    (↑(P+t.sum):ℝ) ≤ (1+Growth.step M)*(4/5*√(M:ℝ))+1 := by
  induction g with
  | stop p _ => simpa using hi
  | more p t pre rest ih =>
    rw [List.sum_cons,← Nat.add_assoc]
    exact ih (last_jump sp pre (by
      linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ Growth.step M*p)]))

theorem sample_bound (a : Sample) :
    (rank a.row:ℝ) ≤ (1+Growth.step a.M)*(4/5*√(a.M:ℝ))+1 := by
  let M := a.M
  have sp := (step_small (initial a.h) a.S.toSampling).1
  have lo := (first_bounds (initial a.h) a.S.toSampling).2.2
  have odd := odd_bounds (show 0 < Growth.step a.M * ↑(2^firstIndex a.M : ℕ) by positivity)
  have eq : rank a.row = 2^firstIndex a.M+second a.M+a.L.sum := by
    have ht : Tilt.Layout.counts a.fittedPlan.rest = a.L :=
      (analyticHeights a.h a.S.toSampling a.g).shape
    rw [←a.len,Sample.ks,Sample.tail,ht,List.sum_cons,List.sum_cons,←Nat.add_assoc]
    rfl
  rw [eq]
  exact tail_bound sp a.g.follows (last_jump sp lo odd.2.1)

theorem sample_ratios (a : Sample) :
    16/25 ≤ (rank a.row:ℝ)^2/a.M ∧
    (rank a.row:ℝ)^2/a.M ≤ ((1+Growth.step a.M)*(4/5)+1/√(a.M:ℝ))^2 := by
  have v := big_M a.S.toSampling
  have pm : 0 < (a.M:ℝ) := by exact_mod_cast (show 0 < a.M by omega)
  constructor
  · have q : 16*(a.M:ℝ) ≤ 25*((rank a.row:ℝ)*rank a.row) := by exact_mod_cast a.fit.lower
    rw [le_div_iff₀ pm]
    linarith only [q]
  · have h := div_le_div_of_nonneg_right (sample_bound a) (Real.sqrt_nonneg (a.M:ℝ))
    rw [add_div,← mul_assoc,mul_div_cancel_right₀ _ (by positivity)] at h
    have k := pow_le_pow_left₀ (by positivity) h 2
    rwa [div_pow,sq_sqrt pm.le] at k

variable (a : ℕ → Sample) (ha : Tendsto (fun k => (a k).n) atTop atTop)
include ha

theorem sample_scale : Tendsto (fun k => ((a k).M:ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(Limit.grow_sqrt.comp ha).eventually (eventually_ge_atTop (b+1))] with k h
  change b+1 ≤ √((a k).n:ℝ) at h
  have q : Obstruction.Nearest (a k).n (a k).M := ⟨(a k).S.lowerSquare,(a k).S.upperSquare⟩
  linarith only [h,(Obstruction.nearest_bounds q).1]

theorem sample_M_ratio :
    Tendsto (fun k => ((a k).M:ℝ)/√((a k).n:ℝ)) atTop (𝓝 1) := by
  have q : Tendsto (fun k => 1/√((a k).n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Limit.grow_sqrt.comp ha)
  have l := (tendsto_const_nhds (x:=(1:ℝ))).sub q
  have u := (tendsto_const_nhds (x:=(1:ℝ))).add q
  rw [sub_zero] at l
  rw [add_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
  · filter_upwards [ha.eventually (eventually_gt_atTop 0)] with k hn
    have p : 0 < √((a k).n:ℝ) := by positivity
    have q : Obstruction.Nearest (a k).n (a k).M := ⟨(a k).S.lowerSquare,(a k).S.upperSquare⟩
    have t := div_le_div_of_nonneg_right (Obstruction.nearest_bounds q).1 p.le
    rw [sub_div,div_self p.ne'] at t
    exact t
  · filter_upwards [ha.eventually (eventually_gt_atTop 0)] with k hn
    have p : 0 < √((a k).n:ℝ) := by positivity
    have q : Obstruction.Nearest (a k).n (a k).M := ⟨(a k).S.lowerSquare,(a k).S.upperSquare⟩
    have t := div_le_div_of_nonneg_right (Obstruction.nearest_bounds q).2 p.le
    rw [add_div,div_self p.ne'] at t
    exact t

theorem sample_rank :
    Tendsto (fun k => (rank (a k).row:ℝ)^2 / √((a k).n:ℝ)) atTop (𝓝 (16/25:ℝ)) := by
  have h := sample_scale a ha
  have t : Tendsto (fun k => Growth.step (a k).M) atTop (𝓝 0) := by
    have u := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
      (Real.tendsto_log_atTop.comp h)).inv_tendsto_atTop
    apply u.congr'
    filter_upwards with k
    rw [Growth.step,Real.rpow_neg (Real.log_natCast_nonneg _)]
    rfl
  have q : Tendsto (fun k => 1/√((a k).M:ℝ)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    apply tendsto_atTop.2
    intro b
    filter_upwards [h.eventually (eventually_ge_atTop (b^2))] with k hk
    exact (le_abs_self b).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hk)
  have w := ((((t.const_add (1:ℝ)).mul_const (4/5)).add q).pow 2)
  norm_num at w
  have r : Tendsto (fun k => (rank (a k).row:ℝ)^2 / (a k).M) atTop (𝓝 (16/25:ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w
    · filter_upwards with k
      exact (sample_ratios (a k)).1
    · filter_upwards with k
      simpa only [one_div] using (sample_ratios (a k)).2
  have b := r.mul (sample_M_ratio a ha)
  rw [mul_one] at b
  apply b.congr'
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with k hk
  rw [←mul_div_assoc,div_mul_cancel₀ _ hk.ne']

#print axioms sample_bound
#print axioms sample_rank
end OPAC038.AllScale
