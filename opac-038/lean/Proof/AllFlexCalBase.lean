import SliceCalibration
import AllFlexMomentBase

/-!
Calibration at the cutoff for variable scales between logarithmic blocks. The
bound is uniform in the selected profile. There is no limit hypothesis.
-/
noncomputable section
open Real Finset
namespace OPAC038.Tilt.Flex.Sweep.ScaleSum
open OPAC038.Tilt.Sweep.ScaleSum (penalty mean_le mean_lower)
open Singletons

theorem elementary_cut (σ : ScaleData) (d : ℕ) :
    20 * (σ.scale d)^3 * (1+(82+48*d)) < 2^(82+48*d) := by
  have h : 1+(82+48*d) ≤ 2^(d+7) := by
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [show d+1+7 = (d+7)+1 by omega,pow_succ]
      omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ h)
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20
    (Nat.pow_le_pow_left (σ.high d) 3))) ?_
  rw [← pow_mul, mul_assoc, ← pow_add]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 20 < 2^5) (by positivity))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cutoff_penalty (σ : ScaleData) (d : ℕ) :
    2*(σ.scale d:ℝ)*penalty (σ.scale d) (Moments.cutoff σ d) < 1/(8*(σ.scale d:ℝ)+2) := by
  let L := (σ.scale d:ℝ)
  let a := 82+48*d
  have hL : 1 ≤ L := by
    unfold L
    exact_mod_cast (show 1 ≤ σ.scale d from σ.pos d)
  have p : 0 < L := by linarith only [hL]
  have t : (Moments.cutoff σ d:ℝ) = L*(a:ℝ) := by
    unfold Moments.cutoff L a;push_cast;ring
  have h : 20*L^3*(1+(a:ℝ)) < exp (a:ℝ) := by
    have j : 20*L^3*(1+(a:ℝ)) < (2:ℝ)^a := by
      unfold L a
      exact_mod_cast elementary_cut σ d
    apply j.trans_le
    rw [← mul_one (a:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
  change 2*L*(exp (-((Moments.cutoff σ d:ℝ)/L))*(L+Moments.cutoff σ d)) < 1/(8*L+2)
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

theorem geometric_calibration (σ : ScaleData) (d : ℕ) :
    0 ≤ (σ.scale d:ℝ)*(π^2/6) - partialMean (σ.scale d) (Moments.cutoff σ d) ∧
    (σ.scale d:ℝ)*(π^2/6) - partialMean (σ.scale d) (Moments.cutoff σ d) < 1 := by
  have p : 0 < σ.scale d := σ.pos d
  refine ⟨sub_nonneg.mpr (mean_le _ p),?_⟩
  have h := mean_lower (Moments.cutoff σ d) (2*σ.scale d) p (by omega)
  push_cast at h
  have e : (σ.scale d:ℝ)/(2*(σ.scale d:ℝ)+1/2) + 2*(σ.scale d:ℝ)*(1/(4*(σ.scale d:ℝ)))
      + 1/(8*(σ.scale d:ℝ)+2) = 1 := by
    field_simp
    ring
  linarith only [h,e,cutoff_penalty σ d]

def errorBound (σ : ScaleData) (d M : ℕ) :=
  ((M:ℝ) + Moments.error σ d + σ.scale d) /
    (Saddle.alpha * ((M:ℝ) + Saddle.alpha * σ.scale d))

#print axioms elementary_cut
#print axioms cutoff_penalty
#print axioms geometric_calibration
end OPAC038.Tilt.Flex.Sweep.ScaleSum
