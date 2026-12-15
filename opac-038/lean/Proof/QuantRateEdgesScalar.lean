import QuantRateExteriorPay
import QuantSevereEnergy

/-! A chord is paid by the two terms of the angular surplus. The
logarithmic part pays large separations and the quadratic part pays
the loss from the fitted width. -/
noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth WindowLaw Spin Character Reflection EqualBlock
open Stage.ClippedProduct Stage.Volume Coupled
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace EdgePayment

theorem chord_scalar {A B M σ t : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hm : 0 < M) (hs : 0 < σ) (ht : 0 ≤ t)
    (gap : 16*10^16*B ≤ A) (low : A*B/M ≤ σ^2) :
    t / σ ≤ 10^18 * exp (A/(16*B) *
      ((log (1+t^2) + M/A^2 * min 1 (t^2))/10^16)) := by
  let q := A/(16*B)/10^16
  have hq : 1 ≤ q := by
    unfold q
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 10^16),le_div_iff₀ (by positivity : 0 < 16*B)]
    linarith only [gap]
  have w : 1/σ^2 ≤ 10^18 * (q * (M/A^2)) := by
    refine le_trans (one_div_le_one_div_of_le (by positivity : 0 < A*B/M) low) ?_
    unfold q
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 0 < A^2*B*M by positivity]
  have b (u : ℝ) (_hu : 0 ≤ u) :
      u / σ ≤ 10^18 * exp (q * (M/A^2) * u^2) := by
    have g : (u / σ)^2 ≤ 10^18 * (q * (M/A^2) * u^2) := by
      rw [div_pow]
      rw [← mul_assoc,show u ^ 2 / σ ^ 2 = (1 / σ ^ 2) * u ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right w (sq_nonneg u)
    linarith only [g,sq_nonneg (u/σ - 1/2),Real.add_one_le_exp (q * (M/A^2) * u^2)]
  have h : 1+t^2 ≤ exp (q * log (1+t^2)) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    exact le_mul_of_one_le_left (Real.log_nonneg (by nlinarith only [sq_nonneg t])) hq
  rw [show A/(16*B) * ((log (1+t^2) + M/A^2 * min 1 (t^2))/10^16) =
      q*log (1+t^2) + q * (M/A^2) * min 1 (t^2) by unfold q; ring,
    Real.exp_add,mul_left_comm]
  by_cases e : t^2 ≤ 1
  · rw [min_eq_right e]
    exact (b t ht).trans (le_mul_of_one_le_left (by positivity)
      ((le_add_of_nonneg_right (sq_nonneg t)).trans h))
  · rw [min_eq_left (le_of_not_ge e),mul_one]
    have b1 := b 1 zero_le_one
    rw [one_pow,mul_one] at b1
    rw [show t / σ = t * (1/σ) by ring]
    exact mul_le_mul ((show t ≤ 1+t^2 by nlinarith only [sq_nonneg (t-1)]).trans h)
      b1 (by positivity) (exp_pos _).le

theorem coeff_large (a : Sample) (i : Fin a.tail.length)
    (small : (32:ℝ)*10^16*Growth.step a.M ≤ 1) :
    16*10^16*(laterDim a i:ℝ) ≤ laterBefore a i := by
  have ap : 0 < (laterBefore a i:ℝ) := by exact_mod_cast (laterRank a i).1
  have b := (div_le_iff₀ ap).mp (laterRatio_bounds a i).2
  linarith only [b,mul_le_mul_of_nonneg_right small ap.le]

theorem large_constant : (10:ℝ)^18 ≤ exp 100000 := by
  have e : (10:ℝ) ≤ exp 10 := by linarith only [Real.add_one_le_exp 10]
  refine (pow_le_pow_left₀ (by norm_num) e 18).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  norm_num

theorem chord_radial {r s w : ℝ} {u v : ℂ}
    (hr : |r-s| ≤ w) (hw : w ≤ 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖1 - (exp (-r):ℂ) * u / ((exp (-s):ℂ) * v)‖ ≤
      2*w + ‖u-v‖ := by
  have h : ‖(exp (s-r):ℂ) - 1‖ ≤ 2*w := by
    have t : ‖((s-r:ℝ):ℂ)‖ ≤ w := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]; exact hr
    rw [Complex.ofReal_exp]
    exact (Complex.norm_exp_sub_one_le (t.trans hw)).trans
      (mul_le_mul_of_nonneg_left t (by norm_num))
  rw [show (exp (-r):ℂ) * u / ((exp (-s):ℂ) * v) =
      (exp (s-r):ℂ)*u/v by
        rw [mul_div_mul_comm,← Complex.ofReal_div,← Real.exp_sub,neg_sub_neg,mul_div_assoc]]
  have ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv];norm_num)
  rw [norm_sub_rev,div_sub_one ne,norm_div,hv,div_one]
  refine (norm_sub_le_norm_sub_add_norm_sub _ u _).trans (add_le_add ?_ le_rfl)
  rw [← sub_one_mul,norm_mul,hu,mul_one]
  exact h

theorem merge {u v g h q t : ℝ}
    (hu : u ≤ 8 * exp 100000 * exp (q*g))
    (hv : v ≤ 8 * exp 100000 * exp (q*h))
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hq : 0 ≤ q)
    (ht : t ≤ 2 + u + v) :
    t ≤ exp (500000 + q * (g+h)) := by
  let E := exp (q*(g+h))
  have e : 1 ≤ E := Real.one_le_exp_iff.mpr (mul_nonneg hq (add_nonneg hg hh))
  have b : 2 ≤ 2 * (exp 100000 * E) := le_mul_of_one_le_right (by norm_num)
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by norm_num)) e)
  have a : u ≤ 8 * exp 100000 * E := hu.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh) hq)) (by positivity))
  have c : v ≤ 8 * exp 100000 * E := hv.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hg) hq)) (by positivity))
  rw [Real.exp_add]
  have d : 18 * exp 100000 ≤ exp 500000 := by
    rw [show (500000:ℝ) = 400000+100000 by norm_num, Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp 400000]) (exp_pos _).le
  exact le_trans (by linarith only [a,b,c,ht] : t ≤ 18 * exp 100000 * E)
    (mul_le_mul_of_nonneg_right d (exp_pos _).le)

#print axioms chord_scalar
#print axioms chord_radial
end EdgePayment
end OPAC038.Torus.Iterated.Fitted.Outside
