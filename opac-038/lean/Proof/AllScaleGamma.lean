import AllExactScaleBase
import AllScaleChain

/-! The angular tests have a fixed amount of room at each γ < 1.
It is available for every sufficiently large degree. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}

open Tilt

theorem gamma_margin (hγ : 0 < γ) (h1 : γ < 1) :
    (1+(1-γ)/100)^2 * γ < 1-8*((1-γ)/100) := by
  let z := (1-γ)/100
  have zp : 0 < z := by unfold z;linarith
  have zu : z ≤ 1 := by unfold z;linarith
  have s : (1+z)^2 ≤ 1+3*z := by nlinarith
  have b := mul_le_mul_of_nonneg_right s hγ.le
  have c := mul_le_mul_of_nonneg_left h1.le zp.le
  unfold z at b c
  linarith only [b,c,h1]

theorem gamma_cap (hγ : 0 < γ) (h1 : γ < 1) (r : ℕ → ℕ)
    (hr : Tendsto (fun n => (r n:ℝ)^2 / √(n:ℝ)) atTop (𝓝 (γ / Limit.alpha))) :
    ∀ᶠ n : ℕ in atTop, ((1 + (1-γ)/100) * (r n:ℝ))^2 ≤
      (1-8*((1-γ)/100)) * (ExactDegree.lengthScale n:ℝ) := by
  let v := (1-γ)/100
  have k : (1+v)^2 * (γ / Limit.alpha) < (1-8*v)*(1/Limit.alpha) := by
    rw [←mul_div_assoc,←mul_div_assoc,mul_one]
    exact div_lt_div_of_pos_right (gamma_margin hγ h1) Limit.alpha_pos
  have w := ((ExactDegree.length_limit.const_mul (1-8*v)).sub
    (hr.const_mul ((1+v)^2))).eventually (lt_mem_nhds (sub_pos.mpr k))
  filter_upwards [w,eventually_gt_atTop (0:ℕ)] with n hw p
  have hn := sub_pos.mp hw
  change (1+v)^2*((r n:ℝ)^2 / √(n:ℝ)) <
    (1-8*v)*((ExactDegree.lengthScale n:ℝ) / √(n:ℝ)) at hn
  rw [←mul_div_assoc,←mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity),
    ← mul_pow] at hn
  exact hn.le

#print axioms gamma_cap
end OPAC038.AllScale
