import AllRatioBase

/-! A uniform exponential bound on p(n-j)/p(n), valid even when the
residual size is below the cutoff for the cumulative ratio law. -/
noncomputable section
open Real Filter Topology Finset
namespace OPAC038.Tilt.ExactDegree
open Limit Singletons Moment

namespace Ratio
variable {δ : ℝ} {k n a j : ℕ}

theorem sum_lower (hs : δ < 1) (hk : 2 ≤ k) (ha : k ≤ a) (hn : a ≤ n)
    (law : ∀ i : ℕ, k ≤ i →
      (1-δ)*Limit.alpha ≤ √(i:ℝ) * (primitive i - primitive (i-1))) :
    ((n:ℝ) - a) * ((1-δ)/lengthScale n) ≤ primitive n - primitive a := by
  let F (i : ℕ) := primitive (a+i)
  have lp : 0 < (lengthScale n:ℝ) := by exact_mod_cast length_positive (by omega : 0 < n)
  have local_bound (i : ℕ) (hi : i ∈ range (n-a)) :
      (1-δ)/lengthScale n ≤ F (i+1) - F i := by
    rw [mem_range] at hi
    have g := law (a+i+1) (by omega)
    rw [Nat.add_sub_cancel_right,Nat.add_assoc a i 1] at g
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos_of_pos (show 0 < ((a+(i+1):ℕ):ℝ) by positivity))
    refine le_trans ?_ g
    rw [← mul_div_assoc,div_le_iff₀ lp,mul_comm _ (1-δ),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hs.le)
    apply le_trans (b := √(n:ℝ)) (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : a+(i+1) ≤ n)))
    exact (div_le_iff₀' Limit.alpha_pos).mp (length_bounds n).1
  have b := sum_le_sum local_bound
  rw [sum_range_sub,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hn] at b
  unfold F at b
  rwa [Nat.add_sub_of_le hn,Nat.add_zero] at b

theorem slack (k : ℕ) (δ : ℝ) :
    ∀ᶠ n : ℕ in atTop, exp ((k:ℝ) * ((1-δ)/lengthScale n)) ≤ 6/5 := by
  have t : Tendsto (fun n : ℕ => (lengthScale n:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [Limit.grow_sqrt.eventually (eventually_ge_atTop (2*b))] with n h
    linarith only [length_lower n,h]
  have s := (tendsto_const_nhds (x:=(1-δ))).div_atTop t
  have e := (s.const_mul (k:ℝ)).rexp
  rw [mul_zero,exp_zero] at e
  exact e.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 6/5))

theorem bound (hs : δ < 1) (hk : 2 ≤ k) (hn : k ≤ n)
    (law : ∀ i : ℕ, k ≤ i →
      (3/4)*Limit.alpha ≤ coeff i ∧ coeff i ≤ (5/4)*Limit.alpha ∧
      (1-δ)*Limit.alpha ≤ √(i:ℝ) * (primitive i - primitive (i-1)))
    (small : exp ((k:ℝ) * ((1-δ)/lengthScale n)) ≤ 6/5) (hj : j ≤ n) :
    (p (n-j):ℝ) ≤ (p n:ℝ) * (2*exp (-(1-δ)*(j:ℝ)/lengthScale n)) := by
  let a := max k (n-j)
  have ak : k ≤ a := le_max_left _ _
  have an : a ≤ n := max_le hn (Nat.sub_le _ _)
  have r : (p (n-j):ℝ) ≤ p a := by exact_mod_cast p_mono (le_max_right k (n-j))
  let d := (1-δ)/(lengthScale n:ℝ)
  have dp : 0 ≤ d := div_nonneg (by linarith) (by positivity)
  have x : ((n:ℝ)-a)*d ≤ primitive n - primitive a :=
    sum_lower hs hk ak an (fun i hi => (law i hi).2.2)
  have y : (a:ℝ) + j ≤ n + (k:ℝ) := by exact_mod_cast (show a+j ≤ n+k by unfold a;omega)
  have g : primitive a ≤ primitive n + -(1-δ)*(j:ℝ)/lengthScale n + (k:ℝ)*d := by
    rw [neg_mul,neg_div,mul_div_right_comm]
    change primitive a ≤ primitive n + -(d * j) + k*d
    linarith only [x,mul_le_mul_of_nonneg_right y dp]
  have b := Real.exp_le_exp.mpr g
  rw [Real.exp_add,Real.exp_add] at b
  have z := b.trans (mul_le_mul_of_nonneg_left small (by positivity))
  have u : coeff a * (6/5) ≤ coeff n * 2 := by
    linarith only [(law a ak).2.1,(law n hn).1]
  refine r.trans ?_
  rw [recover (by omega : 0 < a),recover (by omega : 0 < n)]
  have w : 0 ≤ coeff a := by unfold coeff;positivity
  refine (mul_le_mul_of_nonneg_left z w).trans ?_
  convert mul_le_mul_of_nonneg_right u (by positivity :
    0 ≤ exp (primitive n)*exp (-(1-δ)*(j:ℝ)/lengthScale n)) using 1 <;> ring
end Ratio

theorem ratio_upper (δ : ℝ) (hp : 0 < δ) (hs : δ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ n →
    (p (n-j):ℝ) ≤ (p n:ℝ) * (2*Real.exp (-(1-δ)*(j:ℝ)/lengthScale n)) := by
  obtain ⟨k,hk,law⟩ := Ratio.regular δ hp
  filter_upwards [eventually_ge_atTop k,Ratio.slack k δ] with n hn h
  exact fun j hj => Ratio.bound hs hk hn law h hj

#print axioms ratio_upper
end OPAC038.Tilt.ExactDegree
