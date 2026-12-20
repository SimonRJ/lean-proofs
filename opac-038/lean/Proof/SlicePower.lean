import CompactClipped

/-!
Translation of the compact clipped-power statistic. Every configuration
uses the same centring constants. The estimates also apply when the
coordinates are first constrained to an affine trace slice.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Compact.Powers
open Ensemble
variable {p : ℕ} {R : ℝ}

/-- The deterministic estimate only needs bounded centring constants.
This follows from the nonnegative squared Vandermonde density whenever
the normalising mass is nonzero. At zero mass the centring constants
in the definition of average vanish. -/
theorem shift_average (μ : Measure ℝ) (p : ℕ) (rp : 0 < R) (j : ℕ) :
    |average μ p (clippedPower R j)| ≤ (p:ℝ)*R^(j+1) := by
  by_cases h : Z μ p = 0
  · simp only [average,h,div_zero,abs_zero]
    positivity
  have pos : 0 < Z μ p := lt_of_le_of_ne
    (integral_nonneg (fun _ => sq_nonneg _)) (Ne.symm h)
  have k : Integrable (fun x => delta x ^ 2) (pm μ p) := by
    by_contra bad
    exact h (integral_undef bad)
  rw [average,abs_div,abs_of_pos pos,div_le_iff₀ pos]
  have a := k.const_mul ((p:ℝ)*R^(j+1))
  unfold Z
  rw [← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le a
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (delta x))]
  exact mul_le_mul_of_nonneg_right (obs_limit rp j x) (sq_nonneg _)

theorem shift_summable (μ : Measure ℝ) (rp : 0 < R) (x : Fin p → ℝ) :
    Summable (fun j : ℕ =>
      |S (clippedPower R j) x - average μ p (clippedPower R j)| / (2*R)^(j+1)) := by
  have b := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (p:ℝ)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ b
  intro j
  rw [div_le_iff₀ (by positivity)]
  apply (abs_sub _ _).trans
  apply (add_le_add (obs_limit rp j x) (shift_average μ p rp j)).trans
  rw [mul_pow,pow_succ (2:ℝ) j,div_pow,one_pow]
  exact le_of_eq (by field_simp; ring)

theorem clipped_compare (μ : Measure ℝ) (rp : 0 < R) (x y : Fin p → ℝ) :
    clipped μ p R x ≤ clipped μ p R y + 2*(∑ i, |x i - y i|)/R := by
  let A := ∑ i, |x i-y i|
  have a := shift_summable μ rp x
  have b := shift_summable μ rp y
  have w := Series.w_sum.mul_right (2*A/R)
  have h := b.hasSum.add w
  apply le_trans _ (show _ ≤ clipped μ p R y + 2*A/R by
    simpa only [one_mul,clipped] using h.tsum_eq.le)
  apply a.tsum_le_tsum _ h.summable
  intro j
  have obs : |S (clippedPower R j) x - S (clippedPower R j) y| ≤ slope R j * A := by
    rw [S,S,← Finset.sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    unfold A
    rw [Finset.mul_sum]
    exact sum_le_sum (fun i _ => power_change rp j _ _)
  have k : slope R j * A / (2*R)^(j+1) = Series.w j * (2*A/R) := by
    rw [slope,Series.w,mul_pow,pow_succ R j,pow_succ (2:ℝ) (j+1)]
    field_simp
    ring
  rw [← k,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have d := abs_sub_le (S (clippedPower R j) x) (S (clippedPower R j) y)
    (average μ p (clippedPower R j))
  linarith only [obs,d]

/-- The statistic is Lipschitz in the sum of the absolute coordinate
changes, including at coincident coordinates and at clipping boundaries. -/
theorem clipped_lipschitz (μ : Measure ℝ) (rp : 0 < R) (x y : Fin p → ℝ) :
    |clipped μ p R x - clipped μ p R y| ≤ 2*(∑ i, |x i - y i|)/R := by
  have b := clipped_compare μ rp y x
  simp_rw [abs_sub_comm (y _) (x _)] at b
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (clipped_compare μ rp x y),
    sub_le_iff_le_add'.mpr b⟩

theorem clipped_shift (μ : Measure ℝ) (rp : 0 < R) (x : Fin p → ℝ) (δ : ℝ) :
    |clipped μ p R (fun i => x i + δ) - clipped μ p R x| ≤ 2 * (p:ℝ) * |δ| / R := by
  simpa only [add_sub_cancel_left,Finset.sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_assoc] using clipped_lipschitz μ rp (fun i => x i + δ) x

theorem clipped_move (μ : Measure ℝ) (rp : 0 < R) (hp : 0 < p) (x : Fin p → ℝ) (s g : ℝ) :
    |clipped μ p R (fun i => x i + (g-s)/(p:ℝ)) - clipped μ p R x| ≤ 2 * |g-s| / R := by
  have a := clipped_shift μ rp x ((g-s)/(p:ℝ))
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp
  rw [abs_div,abs_of_pos pos,mul_assoc,mul_div_cancel₀ _ pos.ne'] at a
  exact a

theorem clipped_center (μ : Measure ℝ) (rp : 0 < R) (hp : 0 < p) (x : Fin p → ℝ) :
    |clipped μ p R (fun i => x i - (∑ j, x j)/(p:ℝ)) - clipped μ p R x| ≤
      2 * |∑ j, x j| / R := by
  simpa only [zero_sub,neg_div,← sub_eq_add_neg,abs_neg] using
    clipped_move μ rp hp x (∑ j, x j) 0

end OPAC038.Compact.Powers
