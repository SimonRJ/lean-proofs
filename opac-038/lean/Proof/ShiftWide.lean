import ShiftBand
import ShiftPair

/-!
# Wide high frequencies with complex top shifts

The angular radius used to limit the shifts is R. The separation used
in the counting argument is only R/16. The resulting loss of 256 in
the energy is included explicitly. Both radial centres have already
been removed, and their Laurent factors belong to the full density.
-/

noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Shift
open Tilt Tilt.Sweep Tilt.Moments Outlier Clipped
variable {N d J M n t : ℕ} {R H u : ℝ} {f : ℕ → ℕ}

/-- A bound for the logarithmic ratio to alignment. Defined even at
a zero of the actual power sum. -/
def wideCost (R : ℝ) (X : Fin N → ℝ) (u : ℝ) :=
  (-(999:ℝ)/1000 * pairLoss X u + (N:ℝ)^2*(u*R)^2/45000)/(2*(N:ℝ)^2)

theorem wide_floor (pn : 0 < N) (R : ℝ) (X : Fin N → ℝ) (u : ℝ) :
    -(1:ℝ)/2 ≤ wideCost R X u := by
  have np : 0 < (N:ℝ) := by exact_mod_cast pn
  rw [wideCost,le_div_iff₀ (by positivity),pair_exact]
  linarith only [sq_nonneg ‖waveSum X u‖,sq_nonneg (N:ℝ),
    mul_nonneg (sq_nonneg (N:ℝ)) (sq_nonneg (u*R))]

/-- The part of the angular deficit retained for Weyl factors. -/
def reserve (d J : ℕ) (f : ℕ → ℕ) (X : Fin N → ℝ) :=
  (∑ k ∈ Outlier.band d J, (f k:ℝ)*pairLoss X (omegaK k)/100)/(N:ℝ)^2

theorem reserve_nonneg (d J : ℕ) (f : ℕ → ℕ) (X : Fin N → ℝ) :
    0 ≤ reserve d J f X := by
  apply div_nonneg _ (sq_nonneg _)
  exact sum_nonneg fun _ _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Outlier.nonneg _)) (by norm_num)

theorem wide_sum_cost (pn : 0 < N) (hd : 64 ≤ d) (g : Estimates d f) (j : J ≤ scale d)
    (p : 0 < R) (sm : Outlier.Small d R) (X : Fin N → ℝ) (wide : R/16 < rad (turns X)) :
    (∑ k ∈ Outlier.band d J, (f k:ℝ)*wideCost R X (omegaK k)) ≤
      -3 * energy d J f (R/16) / 320 - reserve d J f X := by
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
  rw [e,reserve,← Finset.sum_div,div_le_iff₀ (by positivity),sub_mul,
    mul_left_comm _ (2:ℝ),mul_left_comm _ (2:ℝ),div_mul_cancel₀ _ (by positivity : (N:ℝ)^2 ≠ 0)]
  linarith only [low,mul_nonneg (sq_nonneg (N:ℝ)) nn]

theorem wide_cost_exp (pn : 0 < N) (R : ℝ) (X : Fin N → ℝ) (u : ℝ)
    {A : ℂ} (b : ‖A‖^2 ≤ (N:ℝ)^2 - (999:ℝ)/1000*pairLoss X u +
      (N:ℝ)^2*(u*R)^2/45000) : ‖A‖ ≤ exp (wideCost R X u) * N := by
  have np : 0 < (N:ℝ) := by exact_mod_cast pn
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow,← Real.exp_nat_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (sq_nonneg _))
  apply b.trans
  exact le_of_eq (by unfold wideCost; push_cast; field_simp; ring)

/-- With different complex shifts at every label, the square still
retains 999/1000 of the pair loss, up to a quadratic error. -/
theorem wide_square (pn : 0 < N) (p : 0 ≤ u*R) (v : u*R ≤ 1/100)
    (X s a : Fin N → ℝ)
    (hs : ∀ i, |s i| ≤ u*R/1000000) (ha : ∀ i, |a i| ≤ u*R/1000000) :
    ‖wave X (wt s) a u‖^2 ≤ (N:ℝ)^2 - (999:ℝ)/1000*pairLoss X u +
      (N:ℝ)^2*(u*R)^2/45000 := by
  have hz (i : Fin N) : |(0:Fin N → ℝ) i| ≤ u*R/1000000 := by
    simp only [Pi.zero_apply, abs_zero]
    exact div_nonneg p (by norm_num)
  have c := (abs_le.mp (radial (I:=∅) pn p v hs hz (by simp))).2
  have e (i : Fin N) : wt (0:Fin N → ℝ) i = 1 := by simp [wt,avg]
  simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    compl_empty] at c
  have z (i j : Fin N) :
      9999/10000 * loss (u*(X i-X j)) - (u*R)^2/50000 ≤ deficit X (wt s) a u i j := by
    have b := (abs_le.mp (pair_error (x:=u*(X i-X j)) p v
      (weight_near pn p v hs i j) (ha i) (ha j))).1
    unfold deficit
    linarith only [b]
  have t := sum_le_sum (s:=Finset.univ) (fun i _ =>
    sum_le_sum (s:=Finset.univ) (fun j _ => z i j))
  simp only [sum_sub_distrib,← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at t
  have lo : 0 ≤ pairLoss X u := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Outlier.nonneg _
  rw [wave_square,pairLoss]
  unfold pairLoss at lo
  linarith only [c,t,lo,mul_nonneg (sq_nonneg (N:ℝ)) (sq_nonneg (u*R))]

theorem aligned_norm (N : ℕ) (u : ℝ) :
    ‖wave (0:Fin N → ℝ) (wt 0) 0 u‖ = (N:ℝ) := by
  simp [wave,wt,avg]

/-- The wide tail retains at least three quarters of the original
exponential saving. Each of the two later lists may be chosen separately. -/
theorem wide_comparison (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    (g : Estimates (index t) f) (pn : 0 < N) (p : 0 < R) (sm : Outlier.Small (index t) R)
    (X : Fin N → ℝ) (wide : R/16 < rad (turns X))
    (s a : ℕ → Fin N → ℝ)
    (hs : ∀ k ∈ Outlier.band (index t) (standard M), ∀ i, |s k i| ≤ omegaK k*R/1000000)
    (ha : ∀ k ∈ Outlier.band (index t) (standard M), ∀ i, |a k i| ≤ omegaK k*R/1000000)
    {r : ℕ} (hr : r ≤ M) (A B : Fin r → ℂ)
    (hA : ∀ i, ‖A i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2)))
    (hB : ∀ i, ‖B i‖ ≤ exp (-((M:ℝ)^(-(2:ℝ)/3)/2))) :
    bandProduct (index t) (standard M) f X s a A ≤
      exp (-3 * energy (index t) (standard M) f (R/16)/320 - reserve (index t) (standard M) f X + 1/(M:ℝ)) *
      bandProduct (index t) (standard M) f (0:Fin N → ℝ) 0 0 B := by
  have j : standard M ≤ scale (index t) := by
    have := (cutoffs S (standard_range (big_M S))).2
    omega
  have z := wide_sum_cost pn S.big g j p sm X wide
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

theorem wide_charge_product (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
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
      exp (-3*(Saddle.startBlock M:ℝ)^2 * H^2 / 21474836480 -
        reserve (index t) (standard M) f X + 1/(M:ℝ)) *
      bandProduct (index t) (standard M) f (0:Fin (Saddle.startBlock M) → ℝ) 0 0 B := by
  have c := top_cut h S pos size
  have sm := top_small h S pos size
  have pn : 0 < Saddle.startBlock M := by unfold Saddle.startBlock;positivity
  apply (wide_comparison h S g.estimates pn c.pos sm X w s a hs ha hr A B hA hB).trans
  apply mul_le_mul_of_nonneg_right _ (band_nonneg _ _ _ _ _ _ _)
  apply Real.exp_le_exp.mpr
  rw [← show radius M (H/16) = radius M H /16 by unfold radius;ring]
  linarith only [scale_energy S hf g.estimates (H/16)]

theorem wide_product (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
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
      exp (-3*(Saddle.startBlock M:ℝ)^2 * H^2 / 21474836480 + 1/(M:ℝ)) *
      bandProduct (index t) (standard M) f (0:Fin (Saddle.startBlock M) → ℝ) 0 0 B := by
  apply (wide_charge_product h S hf g pos size X w s a hs ha hr A B hA hB).trans
  apply mul_le_mul_of_nonneg_right _ (band_nonneg _ _ _ _ _ _ _)
  apply Real.exp_le_exp.mpr
  linarith only [reserve_nonneg (index t) (standard M) f X]

end OPAC038.Shift

