import AnalyticHeights
import FixedPointLimit

/-! The exact real scale of Section 2. Neither the cofinal sampling
predicate nor a specific fraction of the target rank is used. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}

def M (n : ℕ) := √(n:ℝ)
def Tn (n : ℕ) := log (M n)
def U (n : ℕ) := (Tn n)^((1:ℝ)/3)
def v (n : ℕ) := (U n)⁻¹
def c (γ : ℝ) := √(γ/alpha)
def goal (γ : ℝ) (n : ℕ) := c γ * √(M n)
def slack (γ : ℝ) := (1-γ)/4
def base (n : ℕ) := √(M n) / (Tn n)^5
def exponent (n : ℕ) := Nat.log 2 ⌊base n⌋₊
def N (n : ℕ) := 2 ^ exponent n
def B (n : ℕ) := nextOdd (v n * (N n:ℝ))

structure Ready (γ : ℝ) (n : ℕ) : Prop where
  pos : 0 < γ
  small : γ < 1
  big : (100:ℝ) ≤ M n
  tall : 10000 ≤ U n
  cubeEq : U n ^ 3 = Tn n
  tiny : 1000 * v n ≤ slack γ
  below : 2 * v n ≤ 1-c γ
  top : 2 * v n ≤ c γ

theorem U_pos (h : 0 < Tn n) : 0 < U n := Real.rpow_pos_of_pos h _
theorem U_cube (h : 0 < Tn n) : U n ^ 3 = Tn n := by
  rw [U,← rpow_mul_natCast h.le,show (1:ℝ)/3 * ↑(3:ℕ) = 1 by norm_num,rpow_one]
theorem M_sq (n : ℕ) : M n ^ 2 = (n:ℝ) := sq_sqrt (Nat.cast_nonneg _)
theorem M_large : Tendsto M atTop atTop := Limit.grow_sqrt
theorem T_large : Tendsto Tn atTop atTop := Real.tendsto_log_atTop.comp M_large
theorem U_large : Tendsto U atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < (1:ℝ)/3)).comp T_large
theorem v_small : Tendsto v atTop (𝓝 0) := U_large.inv_tendsto_atTop
theorem c_pos (h : 0 < γ) : 0 < c γ :=
  Real.sqrt_pos.2 (div_pos h (by linarith only [alpha_bounds.1]))
theorem c_lt (h : γ < 1) : c γ < 1 := by
  unfold c
  by_cases hy : 0 ≤ γ/alpha
  · apply (Real.sqrt_lt hy (by norm_num : (0:ℝ) ≤ 1)).mpr
    rw [one_pow,div_lt_one (by linarith only [alpha_bounds.1] : 0 < alpha)]
    exact h.trans_le alpha_bounds.1
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hy)]
    norm_num

theorem ready (h : 0 < γ) (u : γ < 1) : ∀ᶠ n in atTop, Ready γ n := by
  have a : 0 < slack γ / 1000 := by unfold slack; linarith
  have b : 0 < (1-c γ) / 2 := by linarith only [c_lt u]
  have d : 0 < c γ / 2 := by linarith only [c_pos h]
  filter_upwards [M_large.eventually (eventually_ge_atTop 100),
    U_large.eventually (eventually_ge_atTop 10000),
    T_large.eventually (eventually_gt_atTop 0),
    v_small.eventually (gt_mem_nhds a),
    v_small.eventually (gt_mem_nhds b),
    v_small.eventually (gt_mem_nhds d)] with n mn un tn va vb vd
  exact ⟨h,u,mn,un,U_cube tn,by linarith,by linarith,by linarith⟩

namespace Ready
variable (h : Ready γ n)
include h
theorem mass : 0 < M n := by linarith only [h.big]
theorem tall_pos : 0 < U n := by linarith only [h.tall]
theorem step_pos : 0 < v n := inv_pos.mpr h.tall_pos
theorem scale : v n * U n = 1 := inv_mul_cancel₀ h.tall_pos.ne'
theorem thin : v n ≤ 1/10000 := by
  rw [v,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h.tall
theorem depth : 10000^3 ≤ Tn n := h.cubeEq ▸ pow_le_pow_left₀ (by norm_num) h.tall 3
theorem depth_pos : 0 < Tn n := by linarith only [h.depth]
theorem small_log : U n ≤ Tn n := by
  rw [← h.cubeEq]
  exact le_self_pow₀ (by linarith only [h.tall]) (by decide)

theorem mass_bound : Tn n ^ 10 ≤ (M n)^((1:ℝ)/3) := by
  have x := h.depth_pos
  have w : Tn n ≤ exp (Tn n/30) := by
    have g := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ Tn n/60)
      (show Tn n/60 ≤ exp (Tn n/60) by linarith [add_one_le_exp (Tn n/60)]) 2
    rw [← exp_nat_mul] at g
    norm_num at g
    rw [show 2*(Tn n/60) = Tn n/30 by ring] at g
    linarith only [g,mul_le_mul_of_nonneg_right h.depth x.le,x]
  have a := pow_le_pow_left₀ x.le w 10
  rw [← exp_nat_mul] at a
  rw [rpow_def_of_pos h.mass]
  rwa [show log (M n)*(1/3) = ↑(10:ℕ)*(Tn n/30) by unfold Tn;push_cast;ring]

theorem root_bound : Tn n ^ 10 ≤ √(M n) := by
  rw [sqrt_eq_rpow]
  exact h.mass_bound.trans (rpow_le_rpow_of_exponent_le (by linarith only [h.big]) (by norm_num))

theorem N_bounds : (N n:ℝ) ≤ base n ∧ base n < 2*(N n:ℝ) := by
  have e : 1 ≤ Tn n := by linarith only [h.depth]
  have p : 1 ≤ base n := by
    rw [base,le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_pow_right₀ e (by decide : 5 ≤ 10)).trans h.root_bound
  unfold N exponent
  constructor
  · exact (show (↑(2^Nat.log 2 ⌊base n⌋₊:ℕ):ℝ) ≤ ⌊base n⌋₊ by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr p).ne').trans
      (Nat.floor_le (by linarith))
  · have w := Nat.lt_pow_succ_log_self (by decide : 1<2) ⌊base n⌋₊
    rw [pow_succ,mul_comm] at w
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast w)

theorem N_room : √(M n) ≤ N n * (2*Tn n^5) := by
  have a := h.depth_pos
  have b := ((div_lt_iff₀ (by positivity : 0 < Tn n^5)).mp h.N_bounds.2).le
  linarith only [b]

theorem N_big : 2 * U n ≤ (N n:ℝ) := by
  have e : 1 ≤ Tn n := by linarith only [h.depth]
  have k : 4*Tn n^6 ≤ Tn n^10 := by
    rw [show 10=6+4 by rfl,pow_add,mul_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((by linarith only [h.depth] : 4 ≤ Tn n).trans (le_self_pow₀ e (by decide))) (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*Tn n^5)
  have f := mul_le_mul_of_nonneg_right h.small_log (by positivity : 0 ≤ Tn n^5)
  have g := k.trans (h.root_bound.trans h.N_room)
  linarith only [f,g]

theorem start : (N n:ℝ) < goal γ n := by
  have e : 1 ≤ Tn n := by linarith only [h.depth]
  have s := h.small_log.trans (le_self_pow₀ e (by decide : 5≠0))
  have z : 1 < c γ*Tn n^5 := by
    have a := mul_le_mul h.top s h.tall_pos.le (c_pos h.pos).le
    linarith only [h.scale,a]
  refine h.N_bounds.1.trans_lt ?_
  rw [base,goal,div_lt_iff₀ (by positivity)]
  have m := Real.sqrt_pos.2 h.mass
  linarith only [mul_lt_mul_of_pos_right z m]
end Ready
#print axioms ready
#print axioms Ready.start
end OPAC038.AllScale
