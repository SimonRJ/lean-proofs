import QuantTopScalar

/-! First-order scaling errors are controlled relative to t, so the
second physical moment suffices for the top-gradient estimate. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside.TopKernel

variable {t B w e : ℝ} {P z : ℂ}

theorem exp_cubic {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.exp x - 1 - (x+x^2/2)‖ ≤ ‖x‖^3 := by
  calc
    _ = ‖Complex.exp x - ∑ m ∈ range 3, x ^ m / m.factorial‖ := by
      simp [sum_range_succ,Nat.factorial]
      <;> congr 1 <;> ring
    _ ≤ ‖x‖^3 * ((Nat.succ 3 : ℝ) * (Nat.factorial 3 * (3 : ℕ) : ℝ)⁻¹) :=
      Complex.exp_bound hx (by decide)
    _ ≤ ‖x‖^3 * 1 := by gcongr; norm_num [Nat.factorial]
    _ = _ := mul_one _

def oneTerm (t w : ℝ) (z P : ℂ) :=
  (w:ℂ) * (Complex.exp (Complex.I * (t:ℂ) * z) - 1) / P

theorem oneTerm_bound (ht : 0 < t) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (he : e ≤ 1/2) (hs : t*B ≤ e) (hz : ‖z‖ ≤ B) (hp : ‖P - 1‖ ≤ e) :
    ‖oneTerm t w z P‖ ≤ 4*t*B := by
  have h := denom he hp
  have hb := (norm_nonneg _).trans hz
  have hZ : ‖Complex.I * (t:ℂ)*z‖ ≤ t*B :=
    (norm_phase ht _).trans_le (mul_le_mul_of_nonneg_left hz ht.le)
  have small := hZ.trans (hs.trans (he.trans (by norm_num : (1:ℝ)/2 ≤ 1)))
  rw [oneTerm,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,
    div_le_iff₀ (by linarith only [h] : 0 < ‖P‖)]
  refine (mul_le_of_le_one_left (norm_nonneg _) hw1).trans
    ((Complex.norm_exp_sub_one_le small).trans ?_)
  linarith only [hZ,mul_le_mul_of_nonneg_left h (mul_nonneg ht.le hb)]

theorem oneTerm_close (ht : 0 < t) (hb : 1 ≤ B) (he : e ≤ 1/2)
    (hs : t*B ≤ e) (hz : ‖z‖ ≤ B) (hw : |w-1| ≤ e*t) (hp : ‖P - 1‖ ≤ e*t) :
    ‖oneTerm t w z P - (Complex.I * (t:ℂ) * z - (t:ℂ)^2*z^2/2)‖ ≤ 9*e*t^2*B^2 := by
  have hb0 : 0 < B := by linarith
  have h0 := mul_pos ht hb0
  have ep := h0.trans_le hs
  have t1 : t ≤ 1 := by linarith only [le_mul_of_one_le_right ht.le hb,hs,he]
  have pp := denom he (hp.trans (mul_le_of_le_one_right ep.le t1))
  have pn : P ≠ 0 := norm_pos_iff.mp (by linarith only [pp])
  let Z := Complex.I * (t:ℂ) * z
  let S := Complex.exp Z - 1
  have zz : ‖Z‖ ≤ t*B := (norm_phase ht _).trans_le (mul_le_mul_of_nonneg_left hz ht.le)
  have sm : ‖Z‖ ≤ 1 := zz.trans (hs.trans (he.trans (by norm_num)))
  have h1 : ‖S‖ ≤ 2*(t*B) := (Complex.norm_exp_sub_one_le sm).trans
    (mul_le_mul_of_nonneg_left zz (by norm_num))
  have h2 : ‖(w:ℂ) - P‖ ≤ 2*(e*t) := by
    have hw' : ‖(w:ℂ) - 1‖ ≤ e*t := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact hw
    rw [show (w:ℂ) - P = ((w:ℂ)-1) - (P-1) by ring]
    exact (norm_sub_le _ _).trans (by linarith only [hw',hp])
  have dp : ‖oneTerm t w z P - S‖ ≤ 8*e*t^2*B^2 := by
    change ‖(w:ℂ)*S/P-S‖ ≤ _
    rw [div_sub' pn,← sub_mul,norm_div,norm_mul,div_le_iff₀ (by linarith only [pp] : 0 < ‖P‖)]
    refine (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left pp (show 0 ≤ e*t^2*B^2 by positivity),
      mul_le_mul_of_nonneg_left hb (show 0 ≤ e*t^2*B by positivity)]
  have rem : ‖S - (Z + Z^2/2)‖ ≤ e*t^2*B^2 := by
    refine (exp_cubic sm).trans ?_
    rw [show ‖Z‖^3 = ‖Z‖ * ‖Z‖^2 by ring, mul_assoc e, ← mul_pow]
    exact mul_le_mul (zz.trans hs) (pow_le_pow_left₀ (norm_nonneg _) zz 2) (by positivity) ep.le
  have eq : Complex.I * (t:ℂ) * z - (t:ℂ)^2*z^2/2 = Z + Z^2/2 := by
    unfold Z
    rw [mul_pow,mul_pow,Complex.I_sq]; ring
  rw [eq, show oneTerm t w z P - (Z + Z^2/2) =
    (oneTerm t w z P-S)+(S-(Z+Z^2/2)) by ring]
  exact (norm_add_le _ _).trans ((add_le_add dp rem).trans_eq (by ring))

#print axioms exp_cubic
#print axioms oneTerm_bound
#print axioms oneTerm_close
end OPAC038.Torus.Iterated.Fitted.Outside.TopKernel

