import ShiftPaid
import ShiftFar

/-!
# Wide high powers with a separate distant-point charge

Use two copies of the angular reserve by weakening 3/320 to 9/1000 in
the wide sum. One pays all the directed factors and the other pays
a charge for every wrapped offset at least 1/M from a minimising pivot.
The original net H² exponent is unchanged. The argument for the doubled
reserve follows ShiftWide and ShiftWidePay.
-/

noncomputable section
open Real Finset UnitAddTorus MeasureTheory
namespace OPAC038.Shift
open Tilt Tilt.Sweep Tilt.Moments Outlier Clipped
variable {N d J M n t : ℕ} {R H u : ℝ} {f : ℕ → ℕ}

theorem double_sum_cost (pn : 0 < N) (hd : 64 ≤ d) (g : Estimates d f) (j : J ≤ scale d)
    (p : 0 < R) (sm : Outlier.Small d R) (X : Fin N → ℝ) (wide : R/16 < rad (turns X)) :
    (∑ k ∈ Outlier.band d J, (f k:ℝ)*wideCost R X (omegaK k)) ≤
      -9 * energy d J f (R/16) / 1000 - 2 * reserve d J f X := by
  have np : 0 < (N:ℝ) := by exact_mod_cast pn
  have sub : Outlier.Small d (R/16) := by
    unfold Outlier.Small at sm ⊢
    linarith only [sm,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (cutoff d)) p.le]
  have low := wide_sum hd g j (by positivity : 0 < R/16) sub X wide
  have nn : 0 ≤ energy d J f (R/16) := sum_nonneg fun _ _ => by positivity
  have e :
      (∑ k ∈ Outlier.band d J, (f k:ℝ)*wideCost R X (omegaK k)) =
      (-(999:ℝ)/1000 * (∑ k ∈ Outlier.band d J, (f k:ℝ)*pairLoss X (omegaK k)) +
        (N:ℝ)^2 * (256 / 45000) * energy d J f (R/16)) / (2 * (N:ℝ)^2) := by
    rw [energy,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,Finset.sum_div]
    apply sum_congr rfl
    intro k _
    unfold wideCost
    ring
  have e2 : 2 * reserve d J f X * (2 * (N:ℝ)^2) =
      4 * ((∑ k ∈ Outlier.band d J, (f k:ℝ)*pairLoss X (omegaK k)) / 100) := by
    rw [reserve, ← Finset.sum_div]
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity), sub_mul, e2]
  linarith only [low,mul_nonneg (sq_nonneg (N:ℝ)) nn]

theorem double_comparison (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    (g : Estimates (index t) f) (pn : 0 < N) (p : 0 < R) (sm : Outlier.Small (index t) R)
    (X : Fin N → ℝ) (wide : R/16 < rad (turns X))
    (s a : ℕ → Fin N → ℝ)
    (hs : ∀ k ∈ Outlier.band (index t) (standard M), ∀ i, |s k i| ≤ omegaK k*R/1000000)
    (ha : ∀ k ∈ Outlier.band (index t) (standard M), ∀ i, |a k i| ≤ omegaK k*R/1000000)
    {r : ℕ} (hr : r ≤ M) (A B : Fin r → ℂ)
    (hA : ∀ i, ‖A i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2)))
    (hB : ∀ i, ‖B i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2))) :
    bandProduct (index t) (standard M) f X s a A ≤
      exp (-9 * energy (index t) (standard M) f (R/16)/1000 - 2 * reserve (index t) (standard M) f X + 1/(M:ℝ)) *
      bandProduct (index t) (standard M) f (0:Fin N → ℝ) 0 0 B := by
  have j : standard M ≤ scale (index t) := by
    have := (cutoffs S (standard_range (big_M S))).2
    omega
  have z := double_sum_cost pn S.big g j p sm X wide
  have b := Perturbed.cycle_error S g (standard M)
  apply le_trans _ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (add_le_add z b))
    (band_nonneg _ _ _ _ _ _ _))
  rw [← sum_add_distrib,Real.exp_sum,bandProduct,bandProduct,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => by positivity)
  intro k hk
  have v : standard M < k := (mem_Ico.mp hk).1
  rw [← mul_add,exp_nat_mul,← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have nn : 0 ≤ Perturbed.tol M := by unfold Perturbed.tol;positivity
  have q := aligned_norm N (omegaK k)
  apply Perturbed.transfer (N:=N) (A:=wave X (wt (s k)) (a k) (omegaK k))
    (B:=wave (0:Fin N → ℝ) (wt 0) 0 (omegaK k))
    (wide_floor pn R X _) (by rw [q];linarith) nn (Perturbed.tol_small S)
  · rw [add_sub_cancel_left]
    exact (Perturbed.summed_later h S v hr A hA).trans
      (le_mul_of_one_le_left nn (by exact_mod_cast pn))
  · simp only [Pi.zero_apply,add_sub_cancel_left]
    exact (Perturbed.summed_later h S v hr B hB).trans
      (le_mul_of_one_le_left nn (by exact_mod_cast pn))
  · rw [q]
    exact wide_cost_exp pn R X _ (wide_square pn (mul_nonneg (freq_nn k) p.le)
      (small_frequency p sm hk) X (s k) (a k) (hs k hk) (ha k hk))

theorem double_charge_product (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    (hf : Profile n f) (g : Sweep.Regular (index t) M f)
    (pos : 0 < H) (size : H ≤ Saddle.T M) (X : Fin (Saddle.startBlock M) → ℝ)
    (w : radius M H/16 < rad (turns X))
    (s a : ℕ → Fin (Saddle.startBlock M) → ℝ)
    (hs : ∀ k ∈ Outlier.band (index t) (standard M), ∀ i,
      |s k i| ≤ omegaK k*radius M H/1000000)
    (ha : ∀ k ∈ Outlier.band (index t) (standard M), ∀ i,
      |a k i| ≤ omegaK k*radius M H/1000000)
    {r : ℕ} (hr : r ≤ M) (A B : Fin r → ℂ)
    (hA : ∀ i, ‖A i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2)))
    (hB : ∀ i, ‖B i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2))) :
    bandProduct (index t) (standard M) f X s a A ≤
      exp (-9*(Saddle.startBlock M:ℝ)^2 * H^2 / 67108864000 -
        2 * reserve (index t) (standard M) f X + 1/(M:ℝ)) *
      bandProduct (index t) (standard M) f (0:Fin (Saddle.startBlock M) → ℝ) 0 0 B := by
  have c := top_cut h S pos size
  have sm := top_small h S pos size
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  apply (double_comparison h S g.estimates pn c.pos sm X w s a hs ha hr A B hA hB).trans
  apply mul_le_mul_of_nonneg_right _ (band_nonneg _ _ _ _ _ _ _)
  apply Real.exp_le_exp.mpr
  rw [← show radius M (H/16) = radius M H /16 by unfold radius;ring]
  linarith only [scale_energy S hf g.estimates (H/16)]

theorem wide_saved (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    (hf : Profile n f) (g : Sweep.Regular (index t) M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T M) (X : Fin (Saddle.startBlock M) → ℝ)
    (w : radius M H/16 < rad (turns X))
    (s a : Fin (Saddle.startBlock M) → ℝ)
    (hs : ∀ i, |s i| ≤ 2*π*radius M H/1000000)
    (ha : ∀ i, |a i| ≤ 2*π*radius M H/1000000)
    {r : ℕ} (hr : r ≤ M) (A B : Fin r → ℂ)
    (hA : ∀ i, ‖A i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2)))
    (hB : ∀ i, ‖B i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2))) :
    touched M X s a ∅ * bandProduct (index t) (standard M) f X (liftShift s) (liftShift a) A ≤
      exp (-((Saddle.startBlock M:ℝ)^2 * H^2) / 10737418240 - reserve (index t) (standard M) f X + 1/(M:ℝ)) *
      bandProduct (index t) (standard M) f (0:Fin (Saddle.startBlock M) → ℝ) 0 0 B := by
  have pos : 0 < H := by linarith only [large]
  have w₁ := wide_weyl h S hf g.estimates large size X s a hs ha
  have w₂ := double_charge_product h S hf g pos size X w (liftShift s) (liftShift a)
    (fun k _ => lift_small hs k) (fun k _ => lift_small ha k) hr A B hA hB
  apply (mul_le_mul w₁ w₂ (band_nonneg _ _ _ _ _ _ _) (exp_pos _).le).trans
  rw [← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (band_nonneg _ _ _ _ _ _ _)
  apply Real.exp_le_exp.mpr
  have pay : H / 10 ≤ H^2 / 100000000000 := by
    linarith only [mul_le_mul_of_nonneg_right large pos.le,pos]
  linarith only [mul_le_mul_of_nonneg_left pay (sq_nonneg (Saddle.startBlock M:ℝ)),
    mul_nonneg (sq_nonneg (Saddle.startBlock M:ℝ)) (sq_nonneg H)]


/-- Real offsets, wrapped around the circle at a specified pivot. -/
def pivotOffsets (X : Fin N → ℝ) (j : Fin N) : Fin N → ℝ :=
  fun i => rel ((X i - X j : ℝ) : UnitAddCircle)

/-- The scale-free squared distance is capped at the frequency scale 1/M. -/
def cappedSquare (M : ℕ) (x : ℝ) := (min 1 ((M : ℝ) * |x|))^2

def pivotScore (M : ℕ) (X : Fin N → ℝ) (j : Fin N) :=
  ∑ i, cappedSquare M (pivotOffsets X j i)

def PivotMinimum (M : ℕ) (X : Fin N → ℝ) (j : Fin N) : Prop :=
  ∀ k, pivotScore M X j ≤ pivotScore M X k

theorem pivot_exists (M : ℕ) (X : Fin N → ℝ) (pn : 0 < N) :
    ∃ j, PivotMinimum M X j := by
  obtain ⟨j,_,e⟩ := Finset.exists_min_image univ (pivotScore M X)
    ⟨⟨0,pn⟩,mem_univ _⟩
  exact ⟨j,fun k => e k (mem_univ _)⟩

theorem cap_to_cost (S : Sampling (index t) n M) (g : Estimates (index t) f)
    {x : ℝ} (turn : |x| ≤ 1/2) :
    M * cappedSquare M x ≤ 1073741824 * cost (index t) (standard M) f x := by
  have j : standard M ≤ scale (index t) := by
    have := (cutoffs S (standard_range (big_M S))).2
    omega
  have b : (M:ℝ) ≤ 4*scale (index t) := by exact_mod_cast S.scaleUpper
  have k : min 1 ((M:ℝ) * |x|) ≤ Chord.level (scale (index t)) (unit x).val := by
    unfold Chord.level
    apply min_le_min le_rfl
    linarith only [mul_le_mul_of_nonneg_right b (abs_nonneg x),
      mul_le_mul_of_nonneg_left (chord_lower turn) (Nat.cast_nonneg (α:=ℝ) (scale (index t)))]
  have a := Outlier.detect S.big g j x
  have h₁ : (M:ℝ) ≤ 4096 * (Chord.amp * scale (index t)) := by
    linarith only [b,mul_le_mul_of_nonneg_right Outlier.amp_floor
      (Nat.cast_nonneg (α:=ℝ) (scale (index t)))]
  have h₂ := mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) k 2)
    (sq_nonneg _) ((Nat.cast_nonneg _).trans h₁)
  unfold cappedSquare
  linarith only [a,h₂]

theorem pivot_far (S : Sampling (index t) n M) (X : Fin N → ℝ) (j : Fin N) :
    ((farSet M (pivotOffsets X j) ∅).card : ℝ) ≤ pivotScore M X j := by
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by have := big_M S;omega)
  calc
    _ = ∑ _i ∈ farSet M (pivotOffsets X j) ∅, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ farSet M (pivotOffsets X j) ∅, cappedSquare M (pivotOffsets X j i) := by
      apply sum_le_sum
      intro i hi
      have k := (div_le_iff₀ mp).mp (mem_filter.mp hi).2
      rw [cappedSquare,min_eq_left (by rw [mul_comm];exact k),one_pow]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)

theorem reserve_pivot (S : Sampling (index t) n M) (g : Estimates (index t) f)
    (X : Fin N → ℝ) (j : Fin N) (best : PivotMinimum M X j) :
    (farSet M (pivotOffsets X j) ∅).card * (M:ℝ) / (107374182400 * N) ≤
      reserve (index t) (standard M) f X := by
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from Nat.zero_lt_of_lt j.isLt)
  have a (k i : Fin N) : M * cappedSquare M (pivotOffsets X k i) ≤
      1073741824 * cost (index t) (standard M) f (X i-X k) := by
    rw [← wrap_cost (index t) (standard M) f (X i-X k)]
    apply cap_to_cost S g
    rw [pivotOffsets,abs_rel]
    simpa using AddCircle.norm_le_half_period 1 (x:=((X i-X k : ℝ) : UnitAddCircle)) one_ne_zero
  have e (k : Fin N) : M * ((farSet M (pivotOffsets X j) ∅).card : ℝ) ≤
      1073741824 * ∑ i, cost (index t) (standard M) f (X i-X k) := by
    apply (mul_le_mul_of_nonneg_left ((pivot_far S X j).trans (best k)) (Nat.cast_nonneg _)).trans
    unfold pivotScore
    rw [Finset.mul_sum, Finset.mul_sum]
    exact sum_le_sum (fun i _ => a k i)
  have b := sum_le_sum (s:=univ) (fun k _ => e k)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,sum_comm] at b
  rw [reserve_eq]
  simp_rw [← Finset.sum_div]
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left b np.le]

/-- The original quadratic wide bound plus an independent far-point reserve
    for any pivot minimising the sum of squared capped distances. -/
theorem wide_paid_far (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    (hf : Profile n f) (g : Sweep.Regular (index t) M f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T M) (X : Fin (Saddle.startBlock M) → ℝ)
    (j : Fin (Saddle.startBlock M)) (best : PivotMinimum M X j)
    (w : radius M H/16 < rad (turns X))
    (s a : Fin (Saddle.startBlock M) → ℝ)
    (hs : ∀ i, |s i| ≤ 2*π*radius M H/1000000)
    (ha : ∀ i, |a i| ≤ 2*π*radius M H/1000000)
    {r : ℕ} (hr : r ≤ M) (A B : Fin r → ℂ)
    (hA : ∀ i, ‖A i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2)))
    (hB : ∀ i, ‖B i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2))) :
    touched M X s a ∅ * bandProduct (index t) (standard M) f X (liftShift s) (liftShift a) A ≤
      exp (-((Saddle.startBlock M:ℝ)^2 * H^2) / 10737418240 -
        (farSet M (pivotOffsets X j) ∅).card * (M:ℝ) / (107374182400 * Saddle.startBlock M) +
        1/(M:ℝ)) *
      bandProduct (index t) (standard M) f (0:Fin (Saddle.startBlock M) → ℝ) 0 0 B := by
  apply (wide_saved h S hf g large size X w s a hs ha hr A B hA hB).trans
  apply mul_le_mul_of_nonneg_right _ (band_nonneg _ _ _ _ _ _ _)
  apply Real.exp_le_exp.mpr
  linarith only [reserve_pivot S g.estimates X j best]

#print axioms double_sum_cost
#print axioms wide_saved
#print axioms pivot_exists
#print axioms cap_to_cost
#print axioms pivot_far
#print axioms reserve_pivot
#print axioms wide_paid_far

end OPAC038.Shift
