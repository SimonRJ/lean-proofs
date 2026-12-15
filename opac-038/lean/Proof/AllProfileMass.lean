import AllProfileKernel
import AllProfileTrial

/-! The exact Basel constant is needed here, not a coarse bound on
the order of exponential growth. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.Tilt.AllProfile
open Singletons Limit


theorem mass_sum {M : ℝ} (hm : 2048 ≤ M) :
    M^2 ≤ ∑ i ∈ range ⌊M⌋₊, mass M (Limit.alpha*((i:ℝ)+1)/M) := by
  have mp : 0 < M := by linarith
  have a := Limit.alpha_pos
  let u := ⌊M⌋₊
  have lu : M/2 ≤ (u:ℝ) := by unfold u; linarith [Nat.lt_floor_add_one M]
  have hu : (u:ℝ) ≤ M := Nat.floor_le mp.le
  have up : 1 ≤ u := by exact_mod_cast (show (1:ℝ) ≤ u by linarith)
  let B := ∑ i ∈ range u, 1/((i:ℝ)+1)^2
  have b : Limit.alpha^2 - B ≤ 2/M := by
    have h := (Compact.Powers.basel_tail_of_sum up hasSum_zeta_two).2
    have j := one_div_le_one_div_of_le (by positivity : 0 < M/2) lu
    unfold Limit.alpha B
    rw [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
    exact h.trans (j.trans_eq (by ring))
  have lb : M^2-2*M ≤ M^2/Limit.alpha^2*B := by
    have v := mul_le_mul_of_nonneg_left b (sq_nonneg M)
    rw [show M^2*(2/M) = 2*M by field_simp;ring] at v
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [v,mul_le_mul_of_nonneg_left
      (one_le_pow₀ (n:=2) a_bounds.1) mp.le]
  have node (i : ℕ) : (1+704/M)*(M^2/Limit.alpha^2*(1/((i:ℝ)+1)^2)) - 2 ≤
      mass M (Limit.alpha*((i:ℝ)+1)/M) := by
    have q : 1/(Limit.alpha*((i:ℝ)+1)/M)^2 = M^2/Limit.alpha^2*(1/((i:ℝ)+1)^2) := by
      field_simp;ring
    rw [← q]
    exact mass_lower hm (by positivity)
  refine le_trans ?_ (sum_le_sum (s:=range u) (fun i _ => node i))
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have f : M^2 ≤ (1+704/M)*(M^2-2*M)-M*2 := by
    rw [add_mul,mul_sub (704/M),div_mul_eq_mul_div,div_mul_eq_mul_div,
        show 704*M^2/M = 704*M by field_simp;ring, show 704*(2*M)/M = 1408 by field_simp;ring]
    linarith
  exact f.trans (sub_le_sub (mul_le_mul_of_nonneg_left lb (by positivity))
    (mul_le_mul_of_nonneg_right hu (by norm_num)))

#print axioms mass_sum
end OPAC038.Tilt.AllProfile
