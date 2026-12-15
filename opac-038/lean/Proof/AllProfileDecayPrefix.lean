import AllSharp
import AllScaleTrim
import SliceScale

/-! Uniform low-frequency estimate for all degrees. The prefix error
is absorbed by one atom of mass M/a at the first frequency. -/
noncomputable section
open Filter Real Finset Topology
namespace OPAC038.Tilt.ExactDegree.Decay

def avg (M a : ℝ) (i : ℕ) := 5*M + if i = 0 then M/a else 0

theorem majorant (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f, PaperBounds d n f →
      ∀ a : ℝ, 0 < a → a ≤ (√(n:ℝ))^(-(1:ℝ)/3) →
      ∀ j ≤ lowEnd n,
      (∑ k ∈ range j, ((k:ℝ)+1) * Sweep.cycles f (k+1)) ≤
        ∑ k ∈ range j, avg (√(n:ℝ)) a k := by
  filter_upwards [log_over_root (by positivity : (0:ℝ) < ((256028+16*(d:ℝ))/2)^2) 2,
    eventually_gt_atTop (0:ℕ)] with n t hn
  intro f reg a p amax j hj
  by_cases h : j = 0
  · simp [h]
  let M := √(n:ℝ)
  let H := (256028+16*(d:ℝ))*log M
  have m : 1 ≤ M := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have mj : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have jl : (j:ℝ) ≤ M := by
    have b := Real.rpow_le_rpow_of_exponent_le m (by norm_num : (17:ℝ)/20 ≤ 1)
    rw [Real.rpow_one] at b
    exact (Nat.cast_le.mpr hj).trans
      ((Nat.floor_le (by positivity : 0 ≤ M^((17:ℝ)/20))).trans b)
  have H2 : H^2 ≤ 1/a := by
    have y := inv_anti₀ p amax
    rw [neg_div,Real.rpow_neg (by positivity),inv_inv,← one_div] at y
    refine le_trans (le_of_eq ?_) (t.trans y)
    unfold H M
    rw [Real.log_sqrt (by positivity)]
    ring
  have jt : H*√(j:ℝ) ≤ 1/a + (j:ℝ) := by
    linarith only [H2, sq_nonneg (H - √(j:ℝ)), Real.sq_sqrt (Nat.cast_nonneg j),
      sq_nonneg H,Nat.cast_nonneg (α:=ℝ) j]
  have q : CMT d n * √(j:ℝ) ≤ M / a + M * j := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left jt (by linarith : 0 ≤ M)).trans_eq ?_)
    · unfold CMT H M
      ring
    · ring
  have b := (abs_le.mp (reg.low_prefix j (by omega) hj)).2
  have w : 0 ∈ range j := mem_range.mpr (by omega)
  rw [← Tilt.weight_eq]
  simp only [avg, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    sum_ite_eq', w, if_true]
  have x := mul_le_mul_of_nonneg_left (div_le_self (by linarith : 0 ≤ M)
    (show 1 ≤ Limit.alpha from Saddle.alpha_bounds.1)) (Nat.cast_nonneg (α:=ℝ) j)
  change (weight j (Sweep.cycles f):ℝ) - (j:ℝ)*(M/Limit.alpha) ≤ _ at b
  change _ ≤ (j:ℝ)*(5*M)+M/a
  linarith only [b,q,x,mul_le_mul_of_nonneg_left jl (Nat.cast_nonneg j),one_le_mul_of_one_le_of_one_le m mj]

theorem first (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ f, PaperBounds d n f →
      ∀ a : ℝ, 0 < a → a ≤ (√(n:ℝ))^(-(1:ℝ)/3) →
      ∀ ξ : ℝ, 0 < ξ →
      ∑ k ∈ range (lowEnd n), exp (-(ξ*a/4 * ((k:ℝ)+1))) *
        (((k:ℝ)+1) * Sweep.cycles f (k+1)) ≤ (20/ξ+1) * √(n:ℝ) / a := by
  filter_upwards [majorant d, eventually_gt_atTop (0:ℕ)] with n b hn
  intro f reg a p amax ξ hξ
  let w := fun k : ℕ => exp (-(ξ*a/4 * ((k:ℝ)+1)))
  have mon (j : ℕ) : w (j+1) ≤ w j := by
    unfold w
    rw [exp_le_exp, neg_le_neg_iff, Nat.cast_succ]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  apply (Comparison.abel _ _ w (fun _ => (exp_pos _).le) mon (b f reg a p amax)).trans
  have hp : 0 ∈ range (lowEnd n) := by
    have m : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
    exact mem_range.mpr (Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow m (by norm_num : (0:ℝ) ≤ 17/20)))
  have u : ∑ k ∈ range (lowEnd n), w k ≤ 1/(ξ*a/4) := Sweep.scaled_geometric (by positivity) _
  have v : w 0 ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  simp only [avg,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mul_ite,mul_zero,
    sum_ite_eq',hp,if_true]
  have y := mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ √(n:ℝ)/a)
  rw [one_mul] at y
  refine (add_le_add (mul_le_mul_of_nonneg_right u (by positivity)) y).trans_eq ?_
  field_simp
  <;> ring

#print axioms majorant
#print axioms first
end OPAC038.Tilt.ExactDegree.Decay

