import AllExactScaleBase

/-! A logarithmic primitive of partition counts. The variation of the
square-root prefactor costs at most 2/n at the n-th step. -/
noncomputable section
open Real Filter Topology Finset
namespace OPAC038.Tilt.ExactDegree
open Limit Singletons Moment

namespace Ratio

def coeff (n : ℕ) := √(n:ℝ) * (p n:ℝ) / (cum n:ℝ)
def primitive (n : ℕ) := log (cum n:ℝ) - log (√(n:ℝ))

theorem recover {n : ℕ} (hn : 0 < n) : (p n:ℝ) = coeff n * exp (primitive n) := by
  have c := positive_cum n
  have r : 0 < √(n:ℝ) := by positivity
  rw [primitive,Real.exp_sub,Real.exp_log c,Real.exp_log r,coeff]
  field_simp

theorem log_succ {i : ℕ} (hi : 2 ≤ i) :
    log (√(i:ℝ)) - log (√((i-1:ℕ):ℝ)) ≤ 2/(i:ℝ) := by
  have ip : 0 < (i:ℝ) := by exact_mod_cast (by omega : 0 < i)
  have jp : 0 < ((i-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < i-1)
  rw [Real.log_sqrt ip.le,Real.log_sqrt jp.le,← sub_div,← Real.log_div ip.ne' jp.ne']
  have a := Real.log_le_sub_one_of_pos (div_pos ip jp)
  refine (div_le_div_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [div_sub_one jp.ne',Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one,sub_sub_cancel]
  have w : 2 ≤ (i:ℝ) := by exact_mod_cast hi
  rw [div_div,div_le_div_iff₀ (by linarith only [w]) ip]
  linarith only [w]

theorem slope_large (δ : ℝ) (hp : 0 < δ) :
    ∀ᶠ i : ℕ in atTop, (1-δ)*Limit.alpha ≤ √(i:ℝ) * (primitive i - primitive (i-1)) := by
  have c := Limit.alpha_pos
  have u := (Limit.slope_limit cumulative_law).eventually
    (lt_mem_nhds (by linarith only [mul_pos hp c] :
      (1-δ/2)*Limit.alpha < Limit.alpha))
  have e := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop Limit.grow_sqrt
  filter_upwards [u,e.eventually (gt_mem_nhds (show 0 < (δ/2)*Limit.alpha by positivity)),
    eventually_ge_atTop 2] with i a b h
  have pos : 0 < (i:ℝ) := by exact_mod_cast (by omega : 0 < i)
  have z := mul_le_mul_of_nonneg_left (log_succ h) (Real.sqrt_nonneg (i:ℝ))
  have q : √(i:ℝ)*(2/(i:ℝ)) = 2/√(i:ℝ) := by
    rw [←mul_div_assoc,div_eq_div_iff pos.ne' (by positivity),mul_right_comm,
      Real.mul_self_sqrt pos.le,mul_comm]
  rw [q] at z
  unfold Limit.slope Limit.step at a
  unfold primitive
  linarith only [a,z.trans b.le]

theorem regular (δ : ℝ) (hp : 0 < δ) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ i : ℕ, k ≤ i →
      (3/4)*Limit.alpha ≤ coeff i ∧ coeff i ≤ (5/4)*Limit.alpha ∧
      (1-δ)*Limit.alpha ≤ √(i:ℝ) * (primitive i - primitive (i-1)) := by
  have v : Tendsto coeff atTop (𝓝 Limit.alpha) := cumulative_law
  have c := Limit.alpha_pos
  have h := (v.eventually
    (lt_mem_nhds (by linarith : 3/4 * Limit.alpha < Limit.alpha))).and
    ((v.eventually (gt_mem_nhds (by linarith : Limit.alpha < 5/4 * Limit.alpha))).and
      (slope_large δ hp))
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  refine ⟨k+2,by omega,fun i hi => ?_⟩
  obtain ⟨l,u,p⟩ := hk i (by omega)
  exact ⟨l.le,u.le,p⟩

#print axioms regular
end Ratio
end OPAC038.Tilt.ExactDegree
