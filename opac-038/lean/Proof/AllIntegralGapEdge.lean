import QuantRateEdgesScalar

/-! Sharpen the width estimate at the last blocks.  The natural lower
bound on σ² uses s−A², where A denotes the earlier size.  Matching
this coefficient in the angular reserve makes the constant in the
chord estimate independent of the fixed target density. -/
noncomputable section
open Real
namespace OPAC038.Gap
open Torus.Iterated.Fitted.Outside

theorem width_bounds {A B s j : ℝ} (ha : 0 < A) (hb : 0 < B)
    (room : (A+B)^2 < s)
    (lo : (B/A)/(1+B/A) ≤ j) (hi : j ≤ B/A) :
    0 < s*j-A*B ∧
    A*B/(s-A^2) ≤ (√(B^2/(s*j-A*B)))^2 ∧
    (√(B^2/(s*j-A*B)))^2 ≤ B*(A+B)/(s-(A+B)^2) := by
  have small : A^2 < s := lt_trans (by nlinarith only [mul_pos ha hb,sq_nonneg B]) room
  have sp : 0 < s := lt_of_le_of_lt (sq_nonneg _) small
  have floor : 0 < s - (A+B)^2 := sub_pos.mpr room
  have top : 0 < s - A^2 := sub_pos.mpr small
  have l : B/(A+B) ≤ j := by
    rw [show B/(A+B) = (B/A)/(1+B/A) by field_simp]
    exact lo
  have d1 : (s-(A+B)^2)*B/(A+B) ≤ s*j-A*B := by
    have id : (s-(A+B)^2)*B/(A+B) = s*(B/(A+B)) - (A+B)*B := by
      field_simp
      ring
    rw [id]
    linarith only [mul_le_mul_of_nonneg_left l sp.le,sq_nonneg B]
  have d2 : s*j-A*B ≤ (s-A^2)*B/A := by
    rw [show (s-A^2)*B/A = s*(B/A)-A*B by field_simp;ring]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hi sp.le) _
  have p : 0 < s*j-A*B := lt_of_lt_of_le (by positivity) d1
  rw [Real.sq_sqrt (by positivity : 0 ≤ B^2/(s*j-A*B))]
  refine ⟨p,?_,?_⟩
  · rw [div_le_div_iff₀ top p]
    refine (mul_le_mul_of_nonneg_left d2 (by positivity : 0 ≤ A*B)).trans_eq ?_
    field_simp
    ring
  · rw [div_le_div_iff₀ p floor]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left d1 (by positivity : 0 ≤ B*(A+B)))
    field_simp
    ring

/-- The small factor η is only needed for the long-chord logarithm.
The near-chord coefficient D can shrink together with the final gap. -/
theorem chord_scalar {A B D σ t η : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hd : 0 < D) (hs : 0 < σ) (ht : 0 ≤ t)
    (he : 0 < η) (gap : 16*10^16*B ≤ η*A) (low : A*B/D ≤ σ^2) :
    t / σ ≤ 10^18 * exp (A/(16*B) *
      ((η*log (1+t^2) + D/A^2 * min 1 (t^2))/10^16)) := by
  have low' : (η*A)*B/(η*D) ≤ σ^2 := by
    rw [mul_assoc,mul_div_mul_left _ _ he.ne']
    exact low
  refine (EdgePayment.chord_scalar (mul_pos he ha) hb (mul_pos he hd) hs ht gap low').trans_eq ?_
  congr 2
  field_simp
  ring

theorem fitted_chord {A B s j t η : ℝ}
    (ha : 0 < A) (hb : 0 < B) (room : (A+B)^2 < s)
    (lo : (B/A)/(1+B/A) ≤ j) (hi : j ≤ B/A)
    (ht : 0 ≤ t) (he : 0 < η) (gap : 16*10^16*B ≤ η*A) :
    t / √(B^2/(s*j-A*B)) ≤ 10^18 * exp (A/(16*B) *
      ((η*log (1+t^2) + (s-A^2)/A^2 * min 1 (t^2))/10^16)) := by
  obtain ⟨p,b,_⟩ := width_bounds ha hb room lo hi
  exact chord_scalar ha hb (sub_pos.mpr (lt_trans (by nlinarith only [mul_pos ha hb,sq_nonneg B]) room))
    (by positivity) ht he gap b

#print axioms width_bounds
#print axioms chord_scalar
#print axioms fitted_chord
end OPAC038.Gap
