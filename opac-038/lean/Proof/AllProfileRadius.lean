import AllProfileLambert
import AngularSurplus

/-! Uniform radius comparison with arbitrary tolerance. The logarithm
is handled without dividing by the angular deficit, which can vanish. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Chord Arc Comparison Sweep
variable {n K : ℕ} {S : ℕ → ℂ} {f : ℕ → ℕ} {ε d t b R : ℝ}

theorem scale_log {A B c : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : c ≤ 1) (h : c*A ≤ B) :
    c * log (1+A) ≤ log (1+B) := by
  have g := log_le_sub_one_of_pos (by positivity : (0:ℝ)<(1+A)/(1+B))
  rw [log_div (by positivity) (by positivity)] at g
  have k := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 1+B)
  rw [mul_sub (1+B) ((1+A)/(1+B)) 1,mul_div_cancel₀ _ (by positivity)] at k
  by_cases v : 0 ≤ c
  · have lb : B ≤ (1+B)*log (1+B) := by
      have e := log_le_sub_one_of_pos (by positivity : (0:ℝ)<(1+B)⁻¹)
      rw [log_inv] at e
      have r := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 1+B)
      rw [mul_sub,mul_inv_cancel₀ (by positivity)] at r
      linarith only [r]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+B)
    linarith only [mul_le_mul_of_nonneg_left k v, mul_le_mul_of_nonneg_left lb (sub_nonneg.mpr hc), h]
  · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp v).le
      (log_nonneg (by linarith))).trans (log_nonneg (by linarith))

theorem angle_ratio (he : 0 < ε) (hs : ε ≤ 1/100)
    (ht : 0 < t) (hts : t ≤ ε) (sep : (1-ε)*t ≤ b) :
    (1-3*ε)*AllProfile.geom b ≤ AllProfile.geom t := by
  have l : 0 < 1-ε := by linarith
  have bp := lt_of_lt_of_le (mul_pos l ht) sep
  have q : (1-3*ε)*t^2 ≤ (1-t^2)*b^2 := by
    have a := pow_le_pow_left₀ (mul_pos l ht).le sep 2
    rw [mul_pow] at a
    have w : 1-3*ε ≤ (1-t^2)*(1-ε)^2 := by
      have h1 : (1-ε)^2 ≤ 1 := by nlinarith
      have h2 : t^2 ≤ ε := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg t),h2,sq_nonneg ε]
    exact (mul_le_mul_of_nonneg_right w (sq_nonneg t)).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left a (by nlinarith)))
  refine (mul_le_mul_of_nonneg_left (AllProfile.geom_bounds bp).2
    (by linarith : 0 ≤ 1-3*ε)).trans (le_trans ?_ (AllProfile.geom_bounds ht).1)
  rw [←mul_div_assoc,mul_one,show 1/t^2-1=(1-t^2)/t^2 by
    rw [sub_div,div_self (by positivity)],div_le_div_iff₀ (by positivity) (by positivity)]
  exact q

theorem gain_ratio (he : 0 < ε) (hs : ε ≤ 1/100)
    (ht : 0 < t) (hts : t ≤ ε) (sep : (1-ε)*t ≤ b) (z : Arc.C) :
    (1-3*ε)*Kernel.gain z (exp (-b)) ≤ Kernel.gain z (exp (-t)) := by
  unfold Kernel.gain
  have l := Kernel.nonneg z 1
  exact scale_log (by positivity) (by positivity) (by linarith)
    ((mul_assoc _ _ _).symm.le.trans
      (mul_le_mul_of_nonneg_right (angle_ratio he hs ht hts sep) l))

#print axioms scale_log
#print axioms angle_ratio
#print axioms gain_ratio
end OPAC038.Tilt.ExactDegree
