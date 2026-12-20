import AllFlexCalBase
import AllFlexMoment

/-! The actual scale and geometric moment fit the calibrated height
on every variable-scale sample. -/
noncomputable section
open Real Finset
namespace OPAC038.Tilt.Flex.Sweep.ScaleSum
open Singletons
variable (σ : ScaleData) {d n M : ℕ}

theorem fitted_calibration {f : ℕ → ℕ} (S : Sampling σ d n M)
    (hf : Profile n f) (g : Estimates σ d f) :
    |(σ.scale d:ℝ) - M/Saddle.alpha| < errorBound σ d M := by
  have p : 0 < σ.scale d := σ.pos d
  have a : 0 < Saddle.alpha := by linarith only [Saddle.alpha_bounds.1]
  have b : Saddle.alpha^2 = π^2/6 := by
    rw [Saddle.alpha,div_pow,Real.sq_sqrt (by norm_num)]
  obtain ⟨l,u⟩ := geometric_calibration σ d
  have t := mul_lt_mul_of_pos_left u (by positivity : (0:ℝ) < σ.scale d)
  have q := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (σ.scale d)) l
  have w := abs_le.mp (Moments.calibrated σ S hf g)
  have h : |(Saddle.alpha * (σ.scale d:ℝ))^2 - (M:ℝ)^2| <
      (M:ℝ)+Moments.error σ d+σ.scale d := by
    rw [mul_pow,b,abs_lt]
    constructor <;> linarith only [q,t,w.1,w.2,show (0:ℝ) < σ.scale d by positivity]
  rw [errorBound,lt_div_iff₀ (by positivity),← abs_of_pos
    (by positivity : 0 < Saddle.alpha * ((M:ℝ)+Saddle.alpha*σ.scale d)),← abs_mul]
  rw [show ((σ.scale d:ℝ)-M/Saddle.alpha)*(Saddle.alpha*((M:ℝ)+Saddle.alpha*σ.scale d)) =
    (Saddle.alpha * (σ.scale d:ℝ))^2 - (M:ℝ)^2 by field_simp;ring]
  exact h

theorem error_rate (S : Sampling σ d n M) :
    errorBound σ d M * 2^d ≤ 2*(σ.scale d:ℝ) := by
  have h := S.big
  have p : 0 < (σ.scale d:ℝ) := by exact_mod_cast (σ.pos d)
  have a : 0 < Saddle.alpha := by linarith only [Saddle.alpha_bounds.1]
  have low : (σ.scale d:ℝ) ≤ Saddle.alpha * ((M:ℝ)+Saddle.alpha * σ.scale d) := by
    have q := mul_le_mul_of_nonneg_right Saddle.alpha_bounds.1 p.le
    have k := mul_le_mul_of_nonneg_right Saddle.alpha_bounds.1
      (by positivity : 0 ≤ (M:ℝ)+Saddle.alpha * σ.scale d)
    linarith only [q,k,Nat.cast_nonneg (α:=ℝ) M]
  have v := Moments.small_power_error σ h (m:=0) (by decide)
  norm_num at v
  have t : (5:ℝ)*2^d ≤ σ.scale d := by
    have z : 5 * 2^d ≤ σ.scale d := by
      apply (Nat.mul_le_mul_right (2^d) (by decide : 5 ≤ 2^3)).trans
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide) (by omega : 3+d ≤ 8*d)).trans (σ.low d)
    exact_mod_cast z
  have upper : (M:ℝ) ≤ 4*(σ.scale d:ℝ) := by exact_mod_cast S.scaleUpper
  rw [errorBound,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 2*(σ.scale d:ℝ)))
  linarith only [v,mul_le_mul_of_nonneg_right t p.le,
    mul_le_mul_of_nonneg_right upper (by positivity : (0:ℝ) ≤ 2^d)]

#print axioms fitted_calibration
#print axioms error_rate
end OPAC038.Tilt.Flex.Sweep.ScaleSum
