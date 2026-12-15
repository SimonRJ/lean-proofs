import AllExactScaleBase
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The moving lower cutoff can be a squared logarithm for any fixed
coefficient in the concentration bound. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Tilt.ExactDegree

def trim (n : ℕ) := ⌈(log (n:ℝ))^2⌉₊

theorem log_over_root {a : ℝ} (ha : 0 < a) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, a*(log (n:ℝ))^d ≤ (√(n:ℝ))^((1:ℝ)/3) := by
  have hb := (isLittleO_log_rpow_rpow_atTop (d:ℝ) (by norm_num : (0:ℝ) < 1/6)).bound
    (by positivity : 0 < a⁻¹)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb, eventually_gt_atTop (0:ℕ)] with n x hn
  have z := Real.log_natCast_nonneg n
  change ‖log (n:ℝ) ^ (d:ℝ)‖ ≤ a⁻¹*‖(n:ℝ)^((1:ℝ)/6)‖ at x
  rw [Real.rpow_natCast,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),inv_mul_eq_div] at x
  rw [sqrt_eq_rpow,← Real.rpow_mul (by positivity),show ((1:ℝ)/2)*(1/3) = 1/6 by norm_num,
    mul_comm]
  exact (le_div_iff₀ ha).mp x

theorem trim_power (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, 8*(1+16*(trim n:ℝ)^2)^m ≤ (√(n:ℝ))^((1:ℝ)/3) := by
  have tg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [tg.eventually (eventually_ge_atTop 1),
    log_over_root (by positivity : (0:ℝ) < 8*65^m) (4*m)] with n g b
  change 1 ≤ log (n:ℝ) at g
  have x : (trim n:ℝ) ≤ 2*(log (n:ℝ))^2 := by
    have y := Nat.ceil_lt_add_one (sq_nonneg (log (n:ℝ)))
    unfold trim
    linarith only [y,one_le_pow₀ (n:=2) g]
  have z : 1+16*(trim n:ℝ)^2 ≤ 65*(log (n:ℝ))^4 := by
    linarith only [pow_le_pow_left₀ (by positivity) x 2,one_le_pow₀ (n:=4) g]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) z m)
    (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [mul_pow,← pow_mul,← mul_assoc]
  exact b

theorem trim_order (m : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, m ≤ trim n ∧ 16*(m:ℝ)^2*(C*log (n:ℝ)) ≤ (trim n:ℝ) ∧
      trim n ≤ lowEnd n := by
  have tg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [tg.eventually (eventually_ge_atTop (m:ℝ)),
    tg.eventually (eventually_ge_atTop (16*(m:ℝ)^2*C)),
    tg.eventually (eventually_ge_atTop 1), trim_power 1, eventually_gt_atTop (0:ℕ)]
    with n a b g t hn
  change (m:ℝ) ≤ log (n:ℝ) at a
  change 16*(m:ℝ)^2*C ≤ log (n:ℝ) at b
  change 1 ≤ log (n:ℝ) at g
  have e : log (n:ℝ)^2 ≤ (trim n:ℝ) := Nat.le_ceil _
  have f : 1 ≤ (trim n:ℝ) := (one_le_pow₀ (n:=2) g).trans e
  refine ⟨by exact_mod_cast (a.trans ((le_self_pow₀ g (by decide : 2≠0)).trans e)),?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right b (Real.log_natCast_nonneg n),e]
  · apply Nat.le_floor
    have q := Real.one_le_sqrt.mpr (by exact_mod_cast hn : 1 ≤ (n:ℝ))
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le q (by norm_num : (1:ℝ)/3 ≤ 17/20))
    rw [pow_one] at t
    linarith only [t,le_self_pow₀ f (by decide : 2 ≠ 0),f]

theorem low_orders (m : ℕ) : ∀ᶠ n : ℕ in atTop,
    lowEnd n ≤ n ∧ m*lowEnd n ≤ lengthScale n ∧
    8*(m:ℝ) * (√(n:ℝ))^((2:ℝ)/3) ≤ (lowEnd n:ℝ) := by
  have u := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 17/20-2/3)).comp Limit.grow_sqrt
  have s : Tendsto (fun n => (m:ℝ)*((lowEnd n:ℝ)/√(n:ℝ))) atTop (𝓝 0) := by
    simpa using (low_ratio.const_mul (m:ℝ))
  filter_upwards [u.eventually (eventually_ge_atTop (8*(m:ℝ)+1)),
    s.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_gt_atTop (0:ℕ)] with n l w hn
  have e : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := Real.one_le_sqrt.mpr e
  have p := Real.sqrt_pos.2 (by positivity : 0 < (n:ℝ))
  refine ⟨?_,?_,?_⟩
  · apply Nat.floor_le_of_le
    apply le_trans (Real.rpow_le_self_of_one_le h (by norm_num))
    exact (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ e (by decide)⟩)
  · rw [← mul_div_assoc,div_lt_iff₀ p] at w
    exact_mod_cast (show (m:ℝ)*lowEnd n ≤ lengthScale n by linarith only [w,length_lower n])
  · change 8*(m:ℝ)+1 ≤ (√(n:ℝ))^((17:ℝ)/20-2/3) at l
    rw [Real.rpow_sub p,le_div_iff₀ (by positivity)] at l
    have d := one_le_rpow h (by norm_num : (0:ℝ) ≤ 2/3)
    unfold lowEnd
    linarith only [l,d,Nat.lt_floor_add_one ((√(n:ℝ))^((17:ℝ)/20))]

#print axioms log_over_root
#print axioms trim_order
#print axioms low_orders
end OPAC038.Tilt.ExactDegree
