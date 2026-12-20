import FittedTight

/-! The scalar power secant after normalization by the leading frequency.
The two trace denominators may come from different disk fields. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep WindowLaw Coupled

namespace TopKernel
variable {t b e w : ℝ} {z y P Q : ℂ}

def quot (t w : ℝ) (z P : ℂ) : ℂ :=
  ((w:ℂ) * (Complex.exp (Complex.I * (t:ℂ) * z) - 1)) /
    (Complex.I * (t:ℂ) * P)

theorem denom (he : e ≤ 1/2) (hp : ‖P - 1‖ ≤ e) : 1/2 ≤ ‖P‖ := by
  have h := norm_sub_norm_le (1:ℂ) P
  rw [norm_one,norm_sub_rev] at h
  linarith only [h,he,hp]

theorem norm_phase (ht : 0 < t) (z : ℂ) :
    ‖Complex.I * (t:ℂ) * z‖ = t * ‖z‖ := by
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]

theorem quot_bound (ht : 0 < t) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (he : e ≤ 1/2) (hs : t*b ≤ e) (hz : ‖z‖ ≤ b) (hp : ‖P - 1‖ ≤ e) :
    ‖quot t w z P‖ ≤ 4*b := by
  have hb := (norm_nonneg _).trans hz
  have h := denom he hp
  have u : ‖Complex.I * (t:ℂ) * z‖ ≤ 1 := by
    rw [norm_phase ht]
    exact (mul_le_mul_of_nonneg_left hz ht.le).trans (hs.trans (he.trans (by norm_num)))
  have a := Complex.norm_exp_sub_one_le u
  rw [norm_phase ht] at a
  rw [quot,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,norm_phase ht,
      div_le_iff₀ (mul_pos ht (by linarith only [h]))]
  refine (mul_le_of_le_one_left (norm_nonneg _) hw1).trans (a.trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hz ht.le,
     mul_le_mul_of_nonneg_left h (mul_nonneg ht.le hb)]

theorem quot_close (ht : 0 < t) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hwe : |w - 1| ≤ e)
    (he : e ≤ 1/2) (hs : t*b ≤ e) (hz : ‖z‖ ≤ b) (hp : ‖P - 1‖ ≤ e) :
    ‖quot t w z P - z‖ ≤ 6*e*b := by
  have hb := (norm_nonneg _).trans hz
  have hn := (norm_nonneg _).trans hp
  have h := denom he hp
  let Z := Complex.I * (t:ℂ) * z
  let D := Complex.I * (t:ℂ) * P
  have d : ‖D‖ = t * ‖P‖ := norm_phase ht _
  have pd : 0 < ‖D‖ := by rw [d]; exact mul_pos ht (by linarith only [h])
  have nz : D ≠ 0 := norm_pos_iff.mp pd
  have u : ‖Z‖ ≤ t*b := (norm_phase ht _).trans_le (mul_le_mul_of_nonneg_left hz ht.le)
  have h1 : ‖Z‖ ≤ 1 := u.trans (hs.trans (he.trans (by norm_num)))
  have h2 : ‖(w:ℂ) - P‖ ≤ 2*e := by
    have hw' : ‖(w:ℂ) - 1‖ ≤ e := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact hwe
    rw [show (w:ℂ) - P = ((w:ℂ)-1) - (P-1) by ring]
    exact (norm_sub_le _ _).trans (by linarith only [hw',hp])
  have ident : quot t w z P - z =
      ((w:ℂ) * (Complex.exp Z - 1 - Z) + ((w:ℂ) - P) * Z) / D := by
    change ((w:ℂ) * (Complex.exp Z - 1)) / D - z = _
    rw [div_sub' nz]
    congr 1
    unfold Z D
    ring
  rw [ident,norm_div,div_le_iff₀ pd,d]
  have e1 : ‖(w:ℂ) * (Complex.exp Z - 1 - Z)‖ ≤ e * (t*b) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
    refine (mul_le_of_le_one_left (norm_nonneg _) hw1).trans
      ((Complex.norm_exp_sub_one_sub_id_le h1).trans ?_)
    rw [sq]
    exact mul_le_mul (u.trans hs) u (norm_nonneg _) hn
  have e2 : ‖((w:ℂ) - P) * Z‖ ≤ 2*e * (t*b) := by
    rw [norm_mul]
    exact mul_le_mul h2 u (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ?_
  linarith only [e1,e2,mul_le_mul_of_nonneg_left h
    (mul_nonneg hn (mul_nonneg ht.le hb))]

theorem pair_bound (ht : 0 < t) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (he : e ≤ 1/2) (hs : t*b ≤ e) (hz : ‖z‖ ≤ b) (hy : ‖y‖ ≤ b)
    (hp : ‖P - 1‖ ≤ e) (hq : ‖Q - 1‖ ≤ e) :
    ‖quot t w z P * quot t w y Q‖ ≤ 16*b^2 := by
  rw [norm_mul]
  exact (mul_le_mul (quot_bound ht hw hw1 he hs hz hp) (quot_bound ht hw hw1 he hs hy hq)
    (norm_nonneg _) (by have := (norm_nonneg _).trans hz; positivity)).trans_eq (by ring)

theorem pair_close (ht : 0 < t) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hwe : |w - 1| ≤ e)
    (he : e ≤ 1/2) (hs : t*b ≤ e) (hz : ‖z‖ ≤ b) (hy : ‖y‖ ≤ b)
    (hp : ‖P - 1‖ ≤ e) (hq : ‖Q - 1‖ ≤ e) :
    ‖quot t w z P * quot t w y Q - z*y‖ ≤ 30*e*b^2 := by
  have hn := (norm_nonneg _).trans hp
  have hb := (norm_nonneg _).trans hz
  rw [show quot t w z P * quot t w y Q - z*y =
    (quot t w z P - z) * quot t w y Q + z * (quot t w y Q - y) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul (quot_close ht hw hw1 hwe he hs hz hp)
    (quot_bound ht hw hw1 he hs hy hq) (norm_nonneg _) (by positivity))
    (mul_le_mul hz (quot_close ht hw hw1 hwe he hs hy hq)
     (norm_nonneg _) hb)).trans_eq ?_
  ring

/-- The product of the two normalized exponentials exactly removes
the two factors of i and the two powers of the frequency. -/
theorem recover {a d : ℂ} (ht : 0 < t) (w : ℝ) (z y P Q : ℂ) :
    -(a * ((w:ℂ) * (Complex.exp (Complex.I * (t:ℂ) * z) - 1)) / d / (P * Q)) *
          ((w:ℂ) * (Complex.exp (Complex.I * (t:ℂ) * y) - 1)) =
      (a * (t:ℂ)^2 / d) * (quot t w z P * quot t w y Q) := by
  let J := Complex.I * (t:ℂ)
  have ne : J ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ht.ne')
  have e : (t:ℂ)^2 = -J^2 := by
    unfold J
    rw [mul_pow,Complex.I_sq]
    ring
  rw [quot,quot,e]
  change -(a * ((w:ℂ) * (Complex.exp (J * z) - 1)) / d / (P * Q)) *
          ((w:ℂ) * (Complex.exp (J * y) - 1)) =
      (a * -J^2 / d) * (_ / (J * P) * (_ / (J * Q)))
  simp only [div_eq_mul_inv,mul_inv_rev]
  have r : J * J⁻¹ = 1 := mul_inv_cancel₀ ne
  let L := (w:ℂ) * (Complex.exp (J*z)-1)
  let W := (w:ℂ) * (Complex.exp (J*y)-1)
  change -(a * L * d⁻¹ * (Q⁻¹ * P⁻¹)) * W =
    a * -J^2 * d⁻¹ * (L * (P⁻¹*J⁻¹) * (W * (Q⁻¹*J⁻¹)))
  calc
    _ = -(a * L * d⁻¹ * (Q⁻¹ * P⁻¹)) * W * (J * J⁻¹)^2 := by rw [r]; ring
    _ = _ := by ring

#print axioms quot_close
#print axioms pair_bound
#print axioms pair_close
end TopKernel
end OPAC038.Torus.Iterated.Fitted.Outside

