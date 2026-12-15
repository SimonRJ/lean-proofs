import CompactCoordinates
import CompactDeletion
import CompactClipped
import CompactCondition

/-!
Box estimates for the actual probability law of the compact Gaussian
Vandermonde ensemble. The Gaussian scale stays fixed as the number of
coordinates decreases. The same moment control survives a tilt of the
law restricted to a box containing the small cube.
-/
noncomputable section
open MeasureTheory Real Finset
namespace OPAC038.Compact.Powers
open Ensemble
variable {N d : ℕ} {R : ℝ}

theorem box_scalar (big : 10^6 ≤ R) (dn : d+1 ≤ N) :
    (↑(d+1):ℝ) * ((2*(3*R))^(2*d)*(2*(3*R))*exp (-(N:ℝ)*(R/64)^2/2)) ≤
      exp (-(N:ℝ)) * exp (-5*(N:ℝ)) := by
  have rp : 0 < R := by linarith
  have a : (↑(d+1):ℝ) ≤ N := by exact_mod_cast dn
  have b : (↑(2*d):ℝ) + 1 ≤ 2*(N:ℝ) := by
    push_cast at a ⊢
    linarith
  have w : (2*(3*R))^(2*d)*(2*(3*R)) ≤ exp (2*(N:ℝ)*(6*R)) := by
    have le : 2*(3*R) ≤ exp (6*R) := by linarith only [Real.add_one_le_exp (6*R)]
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) le (2*d)) le (by positivity)
      (by positivity)).trans
    rw [← Real.exp_nat_mul,← Real.exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right b rp.le]
  have e : (↑(d+1):ℝ) ≤ exp (N:ℝ) := by linarith only [a,Real.add_one_le_exp (N:ℝ)]
  apply (mul_le_mul e (mul_le_mul_of_nonneg_right w (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  have k : 12*R+7 ≤ (R/64)^2/2 := by
    linarith only [big,mul_le_mul_of_nonneg_right big rp.le]
  linarith only [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α:=ℝ) N)]

theorem escape_integral (big : 10^6 ≤ R) (dn : d+1 ≤ N) :
    (∫ x in escaped (d+1) (R/64), delta x ^ 2 ∂pm (gaussian N (3*R)) (d+1)) ≤
      exp (-(N:ℝ)) * Z (gaussian N (3*R)) (d+1) := by
  have pn : 1 ≤ N := by omega
  have hd : 1 ≤ 3*R := by linarith only [big]
  have z := gaussian_pos pn hd d
  have v := first_tail (d:=d) (N:=N) (by linarith : 0 ≤ 3*R) (by linarith : 0 ≤ R/64)
  apply (all_tail _ (box_mass_integrable (gaussian_support N (3*R)) (d+1))).trans
  apply (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _)).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (box_scalar big dn) z.le).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (deletion pn hd (by omega)) (exp_pos _).le

theorem escaped_measurable (n : ℕ) (a : ℝ) : MeasurableSet (escaped n a) := by
  rw [show escaped n a = ⋃ i, {x : Fin n → ℝ | a ≤ |x i|} by ext x;simp [escaped]]
  exact MeasurableSet.iUnion fun i => (isClosed_le continuous_const (continuous_apply i).abs).measurableSet

theorem escape_probability (big : 10^6 ≤ R) (dn : d+1 ≤ N) :
    (law (gaussian N (3*R)) (d+1) (escaped (d+1) (R/64))).toReal ≤ exp (-(N:ℝ)) := by
  let μ := gaussian N (3*R)
  let A := escaped (d+1) (R/64)
  have z : 0 < Z μ (d+1) := gaussian_pos (by omega) (by linarith) _
  have a := escaped_measurable (d+1) (R/64)
  have eq := law_integral z (A.indicator (fun _ => (1:ℝ)))
  rw [integral_indicator a,setIntegral_const,smul_eq_mul,mul_one,measureReal_def] at eq
  have e (x : Fin (d+1) → ℝ) : delta x ^ 2 * A.indicator (fun _ => (1:ℝ)) x =
      A.indicator (fun y => delta y ^ 2) x := by
    by_cases h : x ∈ A <;> simp [h]
  simp_rw [e] at eq
  rw [integral_indicator a] at eq
  rw [eq,div_le_iff₀ z]
  exact escape_integral big dn

end OPAC038.Compact.Powers
