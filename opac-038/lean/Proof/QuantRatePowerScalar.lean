import QuantScalarTaylor

/-! Fourth-order Taylor remainder for a later power summand and
the damped bounds for its cubic coefficient and remainder. -/
noncomputable section
open Real Finset Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled

theorem scalar_exp_taylor_fourth (z : ℂ) :
    ‖Complex.exp z - 1 - (z + z^2/2) - z^3/6‖ ≤ ‖z‖^4 * Real.exp ‖z‖ := by
  let F := fun t : ℂ => Complex.exp t - 1 - (t + t^2/2) - t^3/6
  have d : ∀ x ∈ closedBall (0:ℂ) ‖z‖, HasDerivWithinAt F (Complex.exp x - 1 - (x+x^2/2))
      (closedBall 0 ‖z‖) x := by
    intro x _
    have v := (hasDerivAt_id' x)
    have p := (((Complex.hasDerivAt_exp x).sub_const 1).sub (v.add ((v.pow 2).div_const 2))).sub
      ((v.pow 3).div_const 6)
    apply (p.congr_deriv ?_).hasDerivWithinAt
    norm_num
    ring
  have h : ∀ x ∈ closedBall (0:ℂ) ‖z‖,
      ‖Complex.exp x - 1 - (x+x^2/2)‖ ≤ ‖z‖^3 * Real.exp ‖z‖ := by
    intro x hx
    have le : ‖x‖ ≤ ‖z‖ := by simpa [mem_closedBall] using hx
    exact (scalar_exp_taylor x).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) le 3)
      (Real.exp_le_exp.mpr le) (Real.exp_pos _).le (by positivity))
  have p := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le d h (convex_closedBall _ _)
    (mem_closedBall_self (norm_nonneg z)) (show z ∈ closedBall (0:ℂ) ‖z‖ by simp [mem_closedBall])
  have g : F 0 = 0 := by simp [F]
  rw [g,sub_zero,sub_zero] at p
  exact p.trans_eq (by ring)

theorem later_fourth_damping {x t w p y : ℝ} (hx : 0 ≤ x) (_ht : 0 ≤ t) (hp : 0 ≤ p)
    (hw : w ≤ p * exp (-x/2)) (hy : 0 ≤ y) (hxy : y ≤ x*t) (hs : t ≤ 1/8) :
    w*(y^4*exp y) ≤ 13824*p*t^4 * (x * exp (-x/4)) := by
  have a : x/24 ≤ exp (x/24) := by linarith only [add_one_le_exp (x/24)]
  have b := pow_le_pow_left₀ (by positivity) a 3
  rw [← exp_nat_mul,show (↑(3:ℕ):ℝ)*(x/24) = x/8 by push_cast; ring] at b
  have c := Real.exp_le_exp.mpr (show -x/2+y+x/8 ≤ -x/4 by
    linarith only [hxy,mul_le_mul_of_nonneg_left hs hx])
  have e : x^3 * exp (-x/2+y) ≤ 13824 * exp (-x/4) := by
    rw [Real.exp_add (-x/2+y)] at c
    linarith only [c,mul_le_mul_of_nonneg_right b (exp_pos (-x/2+y)).le]
  apply (mul_le_mul hw (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hxy 4) (exp_pos y).le)
    (by positivity) (by positivity)).trans
  rw [Real.exp_add] at e
  linarith only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ p*t^4*x)]

def cubicUnit (n b : ℕ) (x w σ : ℝ) : ℂ :=
  (b:ℂ)*((w:ℂ)*((Complex.I*(x:ℂ)*(σ:ℂ))^3/6)) / (n:ℂ)^2

theorem single_cubic_bound {n b : ℕ} {x w p σ : ℝ}
    (hx : 0 ≤ x) (hp : 0 ≤ p) (hw : 0 ≤ w) (har : w ≤ p * exp (-x/2))
    (ht : 0 ≤ σ) (hs : σ ≤ 1/8) :
    ‖cubicUnit n b x w σ‖ ≤ 256*p*σ^3 / (n:ℝ)^2 * ((b:ℝ) * (x*exp (-x/4))) := by
  rw [cubicUnit,norm_div,norm_pow,norm_mul,norm_mul,norm_div,norm_pow,norm_mul,norm_mul,
    Complex.norm_I,one_mul,Complex.norm_ofNat,Complex.norm_real,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hw,abs_of_nonneg hx,abs_of_nonneg ht,Complex.norm_natCast,Complex.norm_natCast]
  have e : (x*σ)^3 / 6 ≤ (x*σ)^3 * exp (x*σ) := by
    have q : (1:ℝ) ≤ exp (x*σ) := Real.one_le_exp_iff.mpr (by positivity)
    linarith only [mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (x*σ)^3),
      show 0 ≤ (x*σ)^3 by positivity]
  have b1 := (mul_le_mul_of_nonneg_left e hw).trans
    (later_taylor_damping hx ht hp har (by positivity) le_rfl hs)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg (α:=ℝ) b))
    (sq_nonneg (n:ℝ))).trans_eq ?_
  ring

theorem single_power_cubic {n b : ℕ} {x w p σ H : ℝ} {z : ℂ}
    (hx : 0 ≤ x) (hp : 0 ≤ p) (hw : 0 ≤ w) (har : w ≤ p * exp (-x/2))
    (ht : ‖(σ:ℂ)*z‖ ≤ H) (hs : H ≤ 1/8) :
    ‖(b:ℂ)*((w:ℂ)*(Complex.exp (Complex.I * (x:ℂ) * ((σ:ℂ)*z)) - 1)) / (n:ℂ)^2 -
      jetAt n ((σ:ℂ)*z) ((b:ℝ)*w*x^1) ((b:ℝ)*w*x^2) - cubicUnit n b x w σ * z^3‖ ≤
    13824*p*H^4 / (n:ℝ)^2 * ((b:ℝ) * (x*exp (-x/4))) := by
  let y := Complex.I * (x:ℂ) * ((σ:ℂ)*z)
  have e : y^2 = -(x:ℂ)^2*((σ:ℂ)*z)^2 := by
    unfold y
    rw [mul_pow,mul_pow,Complex.I_sq]
    ring
  have eq : (b:ℂ)*((w:ℂ)*(Complex.exp y - 1)) / (n:ℂ)^2 -
      jetAt n ((σ:ℂ)*z) ((b:ℝ)*w*x^1) ((b:ℝ)*w*x^2) - cubicUnit n b x w σ * z^3 =
      (b:ℂ)*((w:ℂ)*(Complex.exp y - 1 - (y+y^2/2) - y^3/6)) / (n:ℂ)^2 := by
    rw [e,jetAt,cubicUnit]
    push_cast
    unfold y
    ring
  have xy : ‖y‖ ≤ x*H := by
    rw [show y = Complex.I * (x:ℂ) * ((σ:ℂ)*z) from rfl,norm_mul,norm_mul,Complex.norm_I,
        one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left ht hx
  rw [eq,norm_div,norm_pow,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hw,Complex.norm_natCast,Complex.norm_natCast]
  have b1 := (mul_le_mul_of_nonneg_left (scalar_exp_taylor_fourth y) hw).trans
    (later_fourth_damping hx ((norm_nonneg _).trans ht) hp har (norm_nonneg _) xy hs)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg (α:=ℝ) b))
    (sq_nonneg (n:ℝ))).trans_eq ?_
  ring

#print axioms scalar_exp_taylor_fourth
#print axioms single_cubic_bound
#print axioms single_power_cubic
end OPAC038.Torus.Iterated.Fitted.Outside

