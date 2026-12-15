import AllScaleTrim

/-! Scalar conditions for the logarithmic floor at every allowed depth
and every fixed approximation index. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Tilt.ExactDegree


theorem arc_compare {M t : ℝ} (hM : 0 < M) (h : 4 ≤ M^((1:ℝ)/3))
    {K m H : ℕ} (k : 8*(m:ℝ)*M^((2:ℝ)/3) ≤ (K:ℝ))
    (s : 8*(1+16*(H:ℝ)^2)^m ≤ M^((1:ℝ)/3))
    (a : M^(-(2:ℝ)/3)/2 ≤ t) (b : t ≤ 2*M^(-(1:ℝ)/3)) :
    let q := exp (-t)
    0 ≤ q ∧ q < 1 ∧ 2*(m:ℝ) ≤ (K:ℝ)*(1-q) ∧ (1+16*(H:ℝ)^2)^m ≤ q/(1-q)^2 := by
  intro q
  have lo : 1 ≤ 2*t*M^((2:ℝ)/3) := by
    rw [neg_div,Real.rpow_neg hM.le] at a
    apply (div_le_iff₀ (by positivity : 0 < M^((2:ℝ)/3))).mp
    rw [one_div]
    linarith only [a]
  have hi : t*M^((1:ℝ)/3) ≤ 2 := by
    rw [neg_div,Real.rpow_neg hM.le,← div_eq_mul_inv] at b
    exact (le_div_iff₀ (by positivity)).mp b
  have tp : 0 < t := lt_of_lt_of_le (by positivity) a
  have th : t ≤ 1/2 := by
    linarith only [hi,mul_le_mul_of_nonneg_left h tp.le]
  have qp : 1/2 ≤ q := by unfold q; linarith only [th,add_one_le_exp (-t)]
  have ql : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr tp)
  have small : 1-q ≤ t := by unfold q; linarith only [add_one_le_exp (-t)]
  have u : t/2 ≤ 1-q := by
    have i := mul_le_mul_of_nonneg_left (add_one_le_exp t) (exp_pos (-t)).le
    rw [← Real.exp_add,neg_add_cancel,exp_zero] at i
    change q*(t+1) ≤ 1 at i
    linarith only [i,mul_le_mul_of_nonneg_right qp tp.le]
  refine ⟨by linarith only [qp],ql,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_right k tp.le,
      mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) K)]
  · rw [le_div_iff₀ (by have : 0 < 1-q := sub_pos.mpr ql; positivity)]
    have y := pow_le_pow_left₀ (sub_nonneg.mpr ql.le) small 2
    have z : (1-q)^2 ≤ t := y.trans (by nlinarith only [th,tp])
    have w := mul_le_mul s z (sq_nonneg _) (by positivity)
    linarith only [w,hi,qp]

theorem arc_conditions (m : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let M := √(n:ℝ)
      let L := lengthScale n
      let H := trim n
      let K := lowEnd n
      0 < L ∧ m ≤ H ∧ H ≤ K ∧ K ≤ n ∧ m*K ≤ L ∧ 16*(m:ℝ)^2*(C*log (n:ℝ)) ≤ (H:ℝ) ∧
      ∀ t : ℝ, M^(-(2:ℝ)/3)/2 ≤ t → t ≤ 2*M^(-(1:ℝ)/3) →
        let q := exp (-t)
        0 ≤ q ∧ q < 1 ∧ 2*(m:ℝ) ≤ (K:ℝ)*(1-q) ∧ (1+16*(H:ℝ)^2)^m ≤ q/(1-q)^2 := by
  have u := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp Limit.grow_sqrt
  filter_upwards [u.eventually (eventually_ge_atTop 4),low_orders m,trim_power m,
    trim_order m C,eventually_gt_atTop (0:ℕ)] with n h k s d hn
  exact ⟨length_positive hn,d.1,d.2.2,k.1,k.2.1,d.2.1,
    fun _ a b => arc_compare (by positivity : 0 < √(n:ℝ)) h k.2.2 s a b⟩

#print axioms arc_conditions
end OPAC038.Tilt.ExactDegree
