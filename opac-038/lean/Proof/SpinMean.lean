import SpinSlices
import OutsideNormalise

/-!
# Comparing the uncentred and centred normalization constants

Only the later cubes contribute to the deterministic exponent. Their
total contribution fits within the price of any nonempty deletion.
-/
noncomputable section
open MeasureTheory Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Spin
open Shift WindowLaw Stage.ClippedProduct Stage.Volume Clipped Character EqualBlock
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
open PhaseSum Compact.Slice Tilt.Growth

variable {a : Sample} {D : Angles a} {s : Fin (tail a) → ℝ} {C L t c : ℝ}
variable {p : Pieces a} {f : ℕ → ℕ}

theorem Slices.block_mean (h : Slices f D C L t c s p) (big : 10^6 ≤ L)
    (i : Fin (blocks a)) (hi : i ≠ first a) :
    ‖∫ x, laterOnly L p i x ∂blockLaw (dim a i) L‖ ≤
      C * step a.M * 1152 * 180 := by
  have law := block_reference big (dim_pos a i hi)
  let k := C * step a.M * 1152
  have sp := (step_small (Tilt.Saddle.initial a.h) a.S.toSampling).1
  have kp : 0 ≤ k := by unfold k; have := h.positive; positivity
  have b (x : Coord a i) :
      ‖laterOnly L p i x‖ ≤ k * Real.exp (envelope (dim a i) L x) := by
    rw [laterOnly, if_neg hi]
    by_cases hx : x ∈ cube (dim a i) L
    · rw [Set.indicator_of_mem hx]
      have z := h.later i hi x hx
      rw [Ysq, coordinateEnvelope, if_neg hi, ← mul_assoc] at z
      exact z.trans (mul_le_mul_of_nonneg_left
        (by linarith only [Real.add_one_le_exp (envelope (dim a i) L x)]) kp)
    · rw [Set.indicator_of_not_mem hx, norm_zero]
      exact mul_nonneg kp (Real.exp_pos _).le
  have fi : Integrable (laterOnly L p i) (blockLaw (dim a i) L) :=
    (law.integrable.const_mul k).mono' (laterOnly_meas h.cont i).aestronglyMeasurable
      (Filter.Eventually.of_forall b)
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono fi.norm (law.integrable.const_mul k) b).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left law.bound kp

theorem Slices.mean_bound (h : Slices f D C L t c s p) (big : 10^6 ≤ L) :
    |laterMean L p| ≤ ((blocks a - 1 : ℕ) : ℝ) * (C * step a.M * 1152 * 180) := by
  unfold laterMean
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have b := Finset.sum_le_sum (s:=univ.erase (first a))
    (fun i hi => (Complex.abs_re_le_norm _).trans (h.block_mean big i (mem_erase.mp hi).1))
  simpa only [Finset.sum_const, Finset.card_erase_of_mem (mem_univ (first a)),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using b

theorem Slices.mean_small (h : Slices f D C L t c s p) (big : 10^6 ≤ L)
    (sm : Small a (chargeConstant C)) : |laterMean L p| ≤ blocks a := by
  have r : 0 ≤ err a (chargeConstant C) := mul_nonneg (charge_pos h.positive).le (sq_nonneg _)
  have k : C * step a.M * 1152 * 180 ≤ 1 := by
    have q := sm.local_bound
    have sp := (step_small (Tilt.Saddle.initial a.h) a.S.toSampling).1
    have lower : u a (chargeConstant C) ≤ 1 := by
      linarith only [q, r]
    refine le_trans ?_ lower
    unfold u chargeConstant
    calc
      _ = (180:ℝ) * 1152 * C * step a.M := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) h.positive.le) sp.le
  apply (h.mean_bound big).trans
  apply (mul_le_of_le_one_right (Nat.cast_nonneg _) k).trans
  exact_mod_cast Nat.sub_le (blocks a) 1

theorem blocks_le_half_price {J : Deleted a}
    (hj : J ∈ Labels.choices (Labels.Label a.fittedPlan.ks)) :
    (blocks a : ℝ) ≤ Iterated.price (a:=a) J / 2 := by
  have lo : Real.exp 1 ≤ 180 := by
    have r : Real.exp (1/2) ≤ 2 :=
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    have u := pow_le_pow_left₀ (Real.exp_pos _).le r 2
    rw [← Real.exp_nat_mul] at u
    norm_num at u
    linarith only [u]
  have b := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le lo (blocks a))
    (Real.exp_pos _).le).trans (Outside.moment_overhead (a:=a) hj)
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp] at b
  linarith only [b]

theorem Slices.price_bound (h : Slices f D C L t c s p) (big : 10^6 ≤ L)
    (sm : Small a (chargeConstant C)) {J : Deleted a}
    (hj : J ∈ Labels.choices (Labels.Label a.fittedPlan.ks)) :
    Real.exp (-(Iterated.price (a:=a) J)/2) * c ≤ sliceScale c L p := by
  have b := (h.mean_small big sm).trans (blocks_le_half_price (a:=a) hj)
  rw [sliceScale, mul_comm c]
  apply mul_le_mul_of_nonneg_right _ h.scale.le
  rw [Real.exp_le_exp]
  linarith only [(abs_le.mp b).1]

#print axioms Slices.block_mean
#print axioms Slices.mean_bound
#print axioms Slices.mean_small
#print axioms blocks_le_half_price
#print axioms Slices.price_bound
end OPAC038.Torus.Iterated.Fitted.Spin
