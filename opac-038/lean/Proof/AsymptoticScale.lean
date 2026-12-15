import AsymptoticSlope
import AsymptoticAbel
import AsymptoticCum

/-!
The local scale follows from the Euler convolution without assuming an
asymptotic expansion for p(n). The normalising constant of p cancels.
-/
noncomputable section
open Filter Topology Real
namespace OPAC038.Limit
open Singletons Moment

theorem cum_of_divisor
    (hd : Tendsto (fun n : ℕ => (total n Moment.sigma : ℝ) / Moment.tri n)
        atTop (𝓝 (alpha ^ 2))) :
    Tendsto (fun n : ℕ => √(n:ℝ) * (p n:ℝ) / (Moment.cum n:ℝ)) atTop (𝓝 alpha) := by
  have u := moment_ratio hd
  let L := (alpha^2)⁻¹
  have a2 : Tendsto (fun _ : ℕ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have a1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have ra : Tendsto rate atTop (𝓝 L) := by
    have h := ((a2.mul u).add cum_np_small).div
      ((a2.sub p_cum_small).add (cum_np_small.mul ((a1.sub p_cum_small).pow 2)))
      (by norm_num)
    have eq : ((2:ℝ)*L+0)/(2-0+0*(1-0)^2) = L := by ring
    rw [← eq]
    exact h
  have along : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have main : Tendsto (fun n => topP n / baseP n) atTop (𝓝 L) := by
    apply slope_ratio _ _ _ base_inc base_grow
    simp_rw [rate_eq]
    exact ra.comp along
  have sq : Tendsto (fun n : ℕ => (firstP n + cumP n)/(√(n:ℝ)*cumP n))
      atTop (𝓝 (√L)) := by
    apply main.sqrt.congr'
    filter_upwards with n
    have nn : 0 ≤ firstP n := Nat.cast_nonneg _
    have nc : 0 ≤ cumP n := Nat.cast_nonneg _
    simp only [Function.comp_def,topP,baseP]
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (add_nonneg nn nc),
        Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq nc]
  have d : Tendsto (fun n : ℕ => (firstP n+cumP n)/((n:ℝ)*countP n)) atTop (𝓝 L) := by
    simpa only [add_zero,← add_div] using u.add cum_np_small
  have ha : 0 < alpha := by unfold alpha; positivity
  have lp : 0 < L := by unfold L;positivity
  have eq : √L/L = alpha := by
    unfold L
    rw [Real.sqrt_inv,Real.sqrt_sq ha.le]
    field_simp
    ring
  rw [← eq]
  apply (sq.div d lp.ne').congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have nn : 0 ≤ firstP n := Nat.cast_nonneg _
  have nc : 0 < cumP n := lt_of_lt_of_le zero_lt_one (one_cum n)
  have np : 0 < countP n := lt_of_lt_of_le zero_lt_one (one_p n)
  have ns : 0 < (n:ℝ) := by exact_mod_cast hn
  have sumpos : 0 < firstP n + cumP n := by linarith
  change (firstP n+cumP n)/(√(n:ℝ)*cumP n)/((firstP n+cumP n)/(n*countP n)) =
    √(n:ℝ)*countP n/cumP n
  field_simp
  calc
    _ = (√(n:ℝ))^2 * countP n * cumP n * (firstP n + cumP n) := by rw [Real.sq_sqrt ns.le];ring
    _ = _ := by ring

#print axioms cum_of_divisor
end OPAC038.Limit
