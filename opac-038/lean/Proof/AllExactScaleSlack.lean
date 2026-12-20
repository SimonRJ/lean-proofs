import FixedPointLimit
import Concentration

/-! A logarithmic bound for the budget of polynomially many tests. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Tilt.ExactDegree
open Limit

theorem slack_nonnegative (ι : Type) [Fintype ι] (n : ℕ) : 0 ≤ Tilt.slack ι n := by
  have b : 0 ≤ budget (Index ι n) := by
    unfold budget
    exact log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Index ι n))])
  unfold Tilt.slack
  positivity

theorem index_budget {ι : Type} [Fintype ι] {n d : ℕ}
    (size : Fintype.card ι ≤ (n+1)^d) :
    budget (Index ι n) ≤ 32000 + ((d:ℝ)+1)*log ((n:ℝ)+1) := by
  have h : Fintype.card (Index ι n)+1 ≤ 4*(n+1)^(d+1) := by
    have g : n+1 ≤ (n+1)^(d+1) := Nat.le_self_pow (by omega) _
    have k : (n+1)^d ≤ (n+1)^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [Index,Fintype.card_sum,Fintype.card_fin]
    omega
  have b : 8000 * ((Fintype.card (Index ι n):ℝ)+1) ≤ 32000*((n:ℝ)+1)^(d+1) := by
    have r : (Fintype.card (Index ι n):ℝ)+1 ≤ 4*((n:ℝ)+1)^(d+1) := by exact_mod_cast h
    linarith only [r]
  unfold budget
  refine (Real.log_le_log (by positivity) b).trans ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_add,Nat.cast_one]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32000)]

variable {ι : ℕ → Type} [∀ n,Fintype (ι n)]

theorem slack_log (d : ℕ) (size : ∀ᶠ n in atTop, Fintype.card (ι n) ≤ (n+1)^d) :
    ∀ᶠ n : ℕ in atTop, 2 + Tilt.slack (ι n) n ≤ (64007 + 4*(d:ℝ))*log (n:ℝ) := by
  have z : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [size,z.eventually (eventually_ge_atTop 1),eventually_ge_atTop (2:ℕ)]
    with n hn hlog hv
  have nn : 2 ≤ (n:ℝ) := by exact_mod_cast hv
  have leplus : (n:ℝ)+1 ≤ (n:ℝ)^2 := by nlinarith only [nn]
  have l := Real.log_le_log (by positivity) leplus
  rw [Real.log_pow] at l
  norm_num at l
  have dl := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) d)
  unfold Tilt.slack
  linarith only [dl,l,hlog,index_budget hn]

/-- Eventually any fixed ninth power of a constant times log n is below √n/2. -/
theorem log_ninth {B : ℝ} (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, (B * log (n:ℝ))^9 ≤ √(n:ℝ)/2 := by
  have z : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [z.eventually (eventually_ge_atTop (2592*B)),eventually_gt_atTop (0:ℕ)]
    with n h hn
  let t := log (n:ℝ)
  have tp : 0 ≤ t := log_natCast_nonneg _
  have g : 2*B*t ≤ exp (t/18) := by
    have v := pow_le_pow_left₀ (by positivity : 0 ≤ t/36)
      (show t/36 ≤ exp (t/36) by linarith only [Real.add_one_le_exp (t/36)]) 2
    rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(t/36) = t/18 by push_cast;ring] at v
    change 2592*B ≤ t at h
    linarith only [v,mul_le_mul_of_nonneg_right h tp]
  have u := pow_le_pow_left₀ (by positivity) g 18
  rw [← Real.exp_nat_mul,show ((18:ℕ):ℝ)*(t/18) = t by push_cast;ring,
    show exp t = (n:ℝ) from Real.exp_log (by positivity)] at u
  have q : (2*B*t)^9 ≤ √(n:ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity),← pow_mul]
    exact u
  rw [mul_assoc,mul_pow] at q
  change (B*t)^9 ≤ _
  linarith only [q,show 0 ≤ (B*t)^9 by positivity]

#print axioms slack_log
#print axioms log_ninth
end OPAC038.Tilt.ExactDegree
