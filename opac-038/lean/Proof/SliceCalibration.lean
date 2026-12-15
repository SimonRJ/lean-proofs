import SliceSeries
import AnalyticHeights

/-!
Calibration at the cutoff actually used in the sampling tests. The
bound is uniform in the selected profile. There is no limit hypothesis.
-/
noncomputable section
open Real Finset
namespace OPAC038.Tilt.Sweep.ScaleSum
open Singletons

theorem elementary_cut (d : ℕ) :
    20 * (scale d)^3 * (1+(82+48*d)) < 2^(82+48*d) := by
  have h : 1+(82+48*d) ≤ 2^(d+7) := by
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [show d+1+7 = (d+7)+1 by omega,pow_succ]
      omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ h)
  unfold scale
  rw [← pow_mul, mul_assoc, ← pow_add]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 20 < 2^5) (by positivity))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cutoff_penalty (d : ℕ) :
    2*(scale d:ℝ)*penalty (scale d) (Moments.cutoff d) < 1/(8*(scale d:ℝ)+2) := by
  let L := (scale d:ℝ)
  let a := 82+48*d
  have hL : 1 ≤ L := by
    unfold L scale
    push_cast
    exact one_le_pow₀ (by norm_num)
  have p : 0 < L := by linarith only [hL]
  have t : (Moments.cutoff d:ℝ) = L*(a:ℝ) := by
    unfold Moments.cutoff L a;push_cast;ring
  have h : 20*L^3*(1+(a:ℝ)) < exp (a:ℝ) := by
    have j : 20*L^3*(1+(a:ℝ)) < (2:ℝ)^a := by
      unfold L a
      exact_mod_cast elementary_cut d
    apply j.trans_le
    rw [← mul_one (a:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
  change 2*L*(exp (-((Moments.cutoff d:ℝ)/L))*(L+Moments.cutoff d)) < 1/(8*L+2)
  rw [t,mul_div_cancel_left₀ _ p.ne',Real.exp_neg,lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (exp_pos (a:ℝ)).le
  rw [mul_one]
  apply lt_of_le_of_lt _ h
  have q := mul_le_mul_of_nonneg_left (by linarith only [hL] : 8*L+2 ≤ 10*L)
    (by positivity : 0 ≤ 2*L*(L+L*(a:ℝ)))
  calc
    _ = 2*L*(L+L*(a:ℝ))*(8*L+2) := by field_simp
    _ ≤ _ := q
    _ = _ := by ring

theorem geometric_calibration (d : ℕ) :
    0 ≤ (scale d:ℝ)*(π^2/6) - partialMean (scale d) (Moments.cutoff d) ∧
    (scale d:ℝ)*(π^2/6) - partialMean (scale d) (Moments.cutoff d) < 1 := by
  have p : 0 < scale d := by unfold scale;positivity
  refine ⟨sub_nonneg.mpr (mean_le _ p),?_⟩
  have h := mean_lower (Moments.cutoff d) (2*scale d) p (by omega)
  push_cast at h
  have e : (scale d:ℝ)/(2*(scale d:ℝ)+1/2) + 2*(scale d:ℝ)*(1/(4*(scale d:ℝ)))
      + 1/(8*(scale d:ℝ)+2) = 1 := by
    field_simp
    ring
  linarith only [h,e,cutoff_penalty d]

def errorBound (d M : ℕ) :=
  ((M:ℝ) + Moments.error d + scale d) /
    (Saddle.alpha * ((M:ℝ) + Saddle.alpha * scale d))

theorem fitted_calibration {d n M : ℕ} {f : ℕ → ℕ} (S : Sampling d n M)
    (hf : Profile n f) (g : Estimates d f) :
    |(scale d:ℝ) - M/Saddle.alpha| < errorBound d M := by
  have p : 0 < scale d := by unfold scale;positivity
  have a : 0 < Saddle.alpha := by linarith only [Saddle.alpha_bounds.1]
  have b : Saddle.alpha^2 = π^2/6 := by
    rw [Saddle.alpha,div_pow,Real.sq_sqrt (by norm_num)]
  obtain ⟨l,u⟩ := geometric_calibration d
  have t := mul_lt_mul_of_pos_left u (by positivity : (0:ℝ) < scale d)
  have q := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (scale d)) l
  have w := abs_le.mp (Moments.calibrated S hf g)
  have h : |(Saddle.alpha * (scale d:ℝ))^2 - (M:ℝ)^2| <
      (M:ℝ)+Moments.error d+scale d := by
    rw [mul_pow,b,abs_lt]
    constructor <;> linarith only [q,t,w.1,w.2,show (0:ℝ) < scale d by positivity]
  rw [errorBound,lt_div_iff₀ (by positivity),← abs_of_pos
    (by positivity : 0 < Saddle.alpha * ((M:ℝ)+Saddle.alpha*scale d)),← abs_mul]
  rw [show ((scale d:ℝ)-M/Saddle.alpha)*(Saddle.alpha*((M:ℝ)+Saddle.alpha*scale d)) =
    (Saddle.alpha * (scale d:ℝ))^2 - (M:ℝ)^2 by field_simp;ring]
  exact h

end OPAC038.Tilt.Sweep.ScaleSum
