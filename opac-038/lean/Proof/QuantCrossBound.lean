import QuantCrossA
import QuantGap
import FittedTight
import FittedReference

/-!
# Scalar bounds for mixed powers of fitted samples
-/
noncomputable section
open Real Finset MeasureTheory
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Moments WindowLaw Coupled Spin FittedReference

variable {a : Sample} {f : ℕ → ℕ} {B : ℝ}

/-- Price of the mixed term. All losses are paid by degree 14
in the logarithm of M. The factor 16*b is the desired budget
denominator including the number of blocks. -/
theorem sec_price {M T n b C x y d H r : ℝ}
    (mp : 0 ≤ M) (tp : 0 ≤ T) (np : 0 < n) (bp : 0 < b) (dp : 0 < d)
    (xp : 0 ≤ x) (yp : 0 ≤ y)
    (ht : H ≤ 650*M*T) (bt : b ≤ T) (sn : √M ≤ n*T^6)
    (gap : 4096*650*C^2*T^14*x ≤ d) (wy : y ≤ d)
    (num : n^2 * r ≤ 256 * H * C^2 * x * y / d^2) :
    r ≤ 1/(16*b) := by
  have mm := pow_le_pow_left₀ (Real.sqrt_nonneg _) sn 2
  rw [Real.sq_sqrt mp] at mm
  have cut : H*b ≤ 650*(n*T^6)^2*T*T :=
    (mul_le_mul ht bt bp.le (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left mm (by norm_num : (0:ℝ) ≤ 650)) tp) tp)
  have e := mul_le_mul_of_nonneg_right cut (by positivity : 0 ≤ 4096 * C^2 * x * y)
  have gh := mul_le_mul_of_nonneg_left (mul_le_mul gap wy yp dp.le) (sq_nonneg n)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < n^2)
  refine num.trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [e,gh]

theorem fitted_A (h : (fittedSource a f).Hierarchy B)
    (p : ↥(powers a f)) (i : Index a) {z : ℂ} (hz : ‖z‖ ≤ B) :
    let s := fittedSource a f
    ‖s.A p i z‖ ≤ 2*(B+1) * |s.width i| * (s.frequency p:ℝ) *
      Real.exp (-(s.frequency p:ℝ)*s.depth i/4) := by
  let s := fittedSource a f
  have bp := h.nonneg
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero =>
    change ‖s.A p s.top z‖ ≤ 2*(B+1) * |s.width s.top| * (s.frequency p:ℝ) *
      Real.exp (-(s.frequency p:ℝ)*s.depth s.top/4)
    rw [h.topZero,mul_zero,zero_div,Real.exp_zero,mul_one]
    exact h.A_top p hz
  | succ j =>
    have ne : j.succ ≠ s.top := Fin.succ_ne_zero _
    have eq : s.previous j.succ = (laterBefore a j : ℝ) := fitted_previous a j
    have le : (s.size j.succ : ℝ) / s.previous j.succ ≤ 2 := by
      rw [eq]
      change (a.tail.get j:ℝ) / laterBefore a j ≤ 2
      rw [← suffix_size]
      exact (laterRatio_bounds a j).2.trans (by
        linarith only [(step_small (Saddle.initial a.h) a.S.toSampling).2])
    refine (h.A_later p j.succ ne hz).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (by positivity)) (abs_nonneg _))
      (Nat.cast_nonneg _)) (Real.exp_pos _).le

theorem fitted_A_pair (h : (fittedSource a f).Hierarchy B)
    (i : Index a) (z : ℂ) (hz : ‖z‖ ≤ B) (j : Index a) (y : ℂ) (hy : ‖y‖ ≤ B)
    (p : ↥(powers a f)) :
    let s := fittedSource a f
    ‖s.A p i z‖ * ‖s.A p j y‖ ≤ (2*(B+1))^2 * |s.width i| * |s.width j| *
      (s.frequency p:ℝ)^2 * Real.exp (-(s.frequency p:ℝ)*s.depth (max i j)/4) := by
  let s := fittedSource a f
  have dp (k : Index a) : 0 ≤ s.depth k := by
    by_cases hk : k = s.top
    · rw [hk,h.topZero]
    exact (h.depth k hk).le
  have de : s.depth (max i j) ≤ s.depth i + s.depth j := by
    rcases le_total i j with a|b
    · rw [max_eq_right a];exact le_add_of_nonneg_left (dp i)
    rw [max_eq_left b];exact le_add_of_nonneg_right (dp j)
  have k := Nat.cast_nonneg (α:=ℝ) (s.frequency p)
  have be := h.nonneg
  have ex : Real.exp (-(s.frequency p:ℝ)*s.depth i/4) *
      Real.exp (-(s.frequency p:ℝ)*s.depth j/4) ≤
      Real.exp (-(s.frequency p:ℝ)*s.depth (max i j)/4) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left de k]
  dsimp only
  refine (mul_le_mul (fitted_A h p i hz) (fitted_A h p j hy) (norm_nonneg _)
    ((norm_nonneg _).trans (fitted_A h p i hz))).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left ex (by positivity :
    0 ≤ (2*(B+1))^2 * |s.width i| * |s.width j| * (s.frequency p:ℝ)^2))
  exact le_of_eq (by dsimp only [s]; ring)

#print axioms sec_price
#print axioms fitted_A
#print axioms fitted_A_pair
end OPAC038.Torus.Iterated.Fitted.Outside

