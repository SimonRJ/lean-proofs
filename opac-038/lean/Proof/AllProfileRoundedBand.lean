import AllProfileRounded
import AllProfileRoundedWindow
import AllAngleClip

/-! The second payment at the original band indices. Clipping two
endpoints is harmless even at the integer cutoff. -/
noncomputable section
open Filter Real Finset Topology
namespace OPAC038.Tilt.ExactDegree.Rounded
open Sweep Obstruction Arc Comparison Chord
variable {n M r s K : ℕ} {f : ℕ → ℕ} {S : ℕ → ℂ} {t b R δ : ℝ}

theorem strong_amp : (1:ℝ)/512 ≤ amp := by
  have e : exp 1 ≤ 3 := by
    have q := abs_le.mp (abs_exp_sub_one_sub_id_le (by norm_num : |(1:ℝ)|≤1))
    linarith
  have u := pow_le_pow_left₀ (exp_pos _).le e 4
  rw [← exp_nat_mul] at u
  norm_num at u
  rw [amp,exp_neg,← one_div,div_right_comm,div_le_div_iff₀ (by norm_num) (exp_pos _)]
  linarith only [u]

theorem band_cost (z : Arc.C) (sp : 0 < s) (cut : 4*s ≤ K)
    (p : 0 < t) (hi : (s:ℝ)*t ≤ 1) (ref : reference S K r) (band : bandTrace S s R) :
    4*amp*(∑ k ∈ Ico (2*s+2) (4*s), (cycles f k:ℝ)*(D z.val k)^2) ≤
      deficit z (exp (-t)) f S K * (2*(2*R)^2) := by
  have e : deficit z (exp (-t)) f S K =
      ∑ k ∈ Ico 1 (K+1), term z (exp (-t)) f S k := by
    rw [deficit,sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [add_comm 1]
  rw [e,Finset.mul_sum,Finset.sum_mul]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (show Ico (2*s+2) (4*s) ⊆ Ico 1 (K+1) by
      intro k hk; simp only [mem_Ico] at *; omega)
    (fun k _ _ => mul_nonneg (term_nonneg z (exp_pos _).le k) (by positivity)))
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨lower,upper⟩ := mem_Ico.mp hk
  have m : 4*amp ≤ exp (-t)^k := by
    have kl : (k:ℝ) ≤ 4*s := by exact_mod_cast upper.le
    rw [← exp_nat_mul,amp, show 4*(exp (-4)/4) = exp (-4) by ring]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right kl p.le,hi]
  have w := term_le (f:=f) z (exp_pos (-t)).le
    (ref k (by omega) (by omega)).1 (band k (mem_Ico.mpr ⟨by omega,upper⟩))
  rw [removed,if_neg (by omega : k ≠ 1)] at w
  rw [cycles,if_neg (by omega : k ≠ 1)]
  refine le_trans ?_ w
  have h := mul_le_mul_of_nonneg_right m
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (f k)) (Kernel.nonneg z k))
  unfold Kernel.dist2 at *
  linarith only [h]

theorem extra (z : Arc.C) (cal : 69*(M:ℝ) ≤ 100*(lengthScale n:ℝ))
    (sp : 0 < s) (cut : 4*s ≤ K)
    (p : 0 < t) (hi : (s:ℝ)*t ≤ 1) (lo : 1/2 ≤ (s:ℝ)*t)
    (ref : reference S K r) (band : bandTrace S s R)
    (pd : 0 < δ) (cap : t ≤ 2*δ) (pr : 0 < R)
    (core : amp*lengthScale n*(level s z.val)^2 ≤ 262144 *
      ∑ k ∈ Ico (2*s+2) (4*s), (cycles f k:ℝ)*(D z.val k)^2) :
    M/R^2 * U z δ ≤ 7000000000000 * deficit z (exp (-t)) f S K := by
  have a := band_cost (f:=f) z sp cut p hi ref band
  have v := pow_le_pow_left₀ (by norm_num) strong_amp 2
  have w := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) (lengthScale n))) (sq_nonneg (level s z.val))
  have m := mul_le_mul_of_nonneg_right cal (sq_nonneg (level s z.val))
  have t' := mul_le_mul_of_nonneg_left (U_le z pd cap lo) (Nat.cast_nonneg (α:=ℝ) M)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [a,mul_le_mul_of_nonneg_left core amp_pos.le,w,m,t',
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) (sq_nonneg (level s z.val))]

#print axioms strong_amp
#print axioms extra
end OPAC038.Tilt.ExactDegree.Rounded

