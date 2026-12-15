import ShiftWide
import ShiftWeyl

/-!
# Absorbing the directed top Weyl product on the wide region

Every wrapped pair receives a share of the high-frequency deficit.
Short pairs only use an additive allowance H/10 per ordered pair.
The long ones retain their logarithmic price at their actual separation.
-/
noncomputable section
open Real Finset UnitAddTorus MeasureTheory
namespace OPAC038.Shift
open Tilt Tilt.Sweep Tilt.Moments Outlier Clipped
variable {N d J M n t : ℕ} {H : ℝ} {f : ℕ → ℕ}

theorem reserve_eq (d J : ℕ) (f : ℕ → ℕ) (X : Fin N → ℝ) :
    reserve d J f X =
      ∑ i, ∑ j, cost d J f (X i - X j)/100/(N:ℝ)^2 := by
  have e : (∑ i, ∑ j, cost d J f (X i-X j)) =
      ∑ k ∈ Outlier.band d J, (f k:ℝ)*pairLoss X (omegaK k) := by
    unfold cost pairLoss
    simp_rw [Finset.mul_sum]
    rw [sum_comm (s:=Outlier.band d J)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  unfold reserve
  simp_rw [← Finset.sum_div,e]

set_option maxHeartbeats 500000 in
theorem wide_log_price (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    (hf : Profile n f) (g : Estimates (index t) f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T M) (x : ℝ) :
    64*(|rel (x:UnitAddCircle)|+radius M H)/radius M 1 ≤
      exp (H/10 + cost (index t) (standard M) f x/100/(Saddle.startBlock M:ℝ)^2) := by
  let y := rel (x:UnitAddCircle)
  have turn : |y| ≤ 1/2 := by
    unfold y
    rw [abs_rel]
    simpa using (AddCircle.norm_le_half_period 1 (x:=(x:UnitAddCircle)) one_ne_zero)
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by have := big_M S;omega)
  have np : 0 < (Saddle.startBlock M:ℝ) := by unfold Saddle.startBlock;positivity
  have hp : 0 < H := by linarith only [large]
  have hq : 0 ≤ scaled M y := by unfold scaled;positivity
  have e : 64*(|y| + radius M H) / radius M 1 = 64*(scaled M y + H) := by
    unfold radius scaled
    field_simp
    ring
  rw [← wrap_cost (index t) (standard M) f x,e]
  rcases le_total H (scaled M y) with k|k
  · have b := log_cost h S hf g (by linarith only [large] : 10^9 ≤ H) size
      ((radius_le_iff S).mpr k) turn
    have a : log (1+2*scaled M y) ≤
        cost (index t) (standard M) f y/100/(Saddle.startBlock M:ℝ)^2 :=
      (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact b)
    apply le_trans _ (Real.exp_le_exp.mpr (add_le_add_left a (H/10)))
    rw [Real.exp_add,Real.exp_log (by positivity)]
    have d : 64 ≤ exp (H/10) := by linarith only [large,Real.add_one_le_exp (H/10)]
    linarith only [k,hq,mul_le_mul_of_nonneg_right d
      (show 0 ≤ 1+2*scaled M y by positivity)]
  · have c : 0 ≤ cost (index t) (standard M) f y/100/(Saddle.startBlock M:ℝ)^2 :=
      div_nonneg (div_nonneg (cost_nn _ _ _ _) (by norm_num)) (sq_nonneg _)
    apply le_trans _ (Real.exp_le_exp.mpr (le_add_of_nonneg_right c))
    rw [show H/10 = H/20 + H/20 by ring,Real.exp_add]
    have e : 2560 ≤ exp (H/20) := by linarith only [large,Real.add_one_le_exp (H/20)]
    have b : H/20 ≤ exp (H/20) := by linarith only [Real.add_one_le_exp (H/20)]
    linarith only [k,mul_le_mul e b (by positivity) (exp_pos _).le]

theorem wide_weyl (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
    (hf : Profile n f) (g : Estimates (index t) f)
    (large : 10^10 ≤ H) (size : H ≤ Saddle.T M) (X s a : Fin (Saddle.startBlock M) → ℝ)
    (hs : ∀ i, |s i| ≤ 2*π*radius M H/1000000)
    (ha : ∀ i, |a i| ≤ 2*π*radius M H/1000000) :
    touched M X s a ∅ ≤ exp ((Saddle.startBlock M:ℝ)^2 * (H/10) +
      reserve (index t) (standard M) f X) := by
  have pos : 0 < H := by linarith only [large]
  have r : 0 ≤ radius M 1 := by unfold radius;positivity
  have e : (Saddle.startBlock M:ℝ)^2 * (H/10) =
      ∑ _i : Fin (Saddle.startBlock M), ∑ _j : Fin (Saddle.startBlock M), H/10 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [touched,e,reserve_eq,← sum_add_distrib,Real.exp_sum]
  apply prod_le_prod (fun _ _ => prod_nonneg fun _ _ => by split <;> positivity)
  intro i _
  rw [← sum_add_distrib,Real.exp_sum]
  apply prod_le_prod (fun _ _ => by split <;> positivity)
  intro j _
  split
  · exact (div_le_div_of_nonneg_right (node_pair_wrap h S pos size X s a hs ha i j) r).trans
      (wide_log_price h S hf g large size (X i-X j))
  · exact Real.one_le_exp_iff.mpr (add_nonneg (by positivity)
      (div_nonneg (div_nonneg (cost_nn _ _ _ _) (by norm_num)) (sq_nonneg _)))

/-- The band loss pays all directed Weyl factors after normalisation by
one top length per ordered pair. No top node separation is required. -/
theorem wide_paid (h : Saddle.threshold ≤ t) (S : Sampling (index t) n M)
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
      exp (-((Saddle.startBlock M:ℝ)^2 * H^2) / 10737418240 + 1/(M:ℝ)) *
      bandProduct (index t) (standard M) f (0:Fin (Saddle.startBlock M) → ℝ) 0 0 B := by
  have pos : 0 < H := by linarith only [large]
  have w₁ := wide_weyl h S hf g.estimates large size X s a hs ha
  have w₂ := wide_charge_product h S hf g pos size X w (liftShift s) (liftShift a)
    (fun k _ => lift_small hs k) (fun k _ => lift_small ha k) hr A B hA hB
  apply (mul_le_mul w₁ w₂ (band_nonneg _ _ _ _ _ _ _) (exp_pos _).le).trans
  rw [← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (band_nonneg _ _ _ _ _ _ _)
  apply Real.exp_le_exp.mpr
  have pay : H / 10 ≤ H^2 / 21474836480 := by
    linarith only [mul_le_mul_of_nonneg_right large pos.le,pos]
  linarith only [mul_le_mul_of_nonneg_left pay (sq_nonneg (Saddle.startBlock M:ℝ))]

end OPAC038.Shift

