import AllAngleBag

/-! The clipped interval leaves room for arbitrary real band endpoints. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Chord
variable {ι : Type} [Fintype ι] {L n : ℕ} {a : ι → Fin n → ℝ} {f : ℕ → ℕ}


theorem angular_clipped (h : 0 < L) (size : 4*L ≤ n)
    (pass : passes L (family a) f) (cov : ∀ j, ∃ i, a i = weights L n j)
    (hf : Profile n f) (z : Chord.Circle) (s : ℕ) (hs : 0 < s) (hi : s ≤ L)
    (big : 2^20*(2+slack ι n) ≤ (s:ℝ)) :
    amp*L*(level s z.val)^2 ≤ 262144 *
      ∑ k ∈ Ico (2*s+2) (4*s), (Sweep.cycles f k:ℝ)*(D z.val k)^2 := by
  obtain ⟨j,hj,hb,hc⟩ := detect z s hi
  let B := (bag L j).filter (fun k => 2*s+2 ≤ k)
  have t : (s:ℝ)*amp*L ≤ 4*∑ k ∈ B, (k:ℝ)*f k :=
    clipped_mass h size j pass cov hf hj hb big
  have sub : B ⊆ Ico (2*s+2) (4*s) := by
    intro k hk
    have e := bag_mem j k (mem_filter.mp hk).1
    rw [hj] at e
    exact mem_Ico.mpr ⟨(mem_filter.mp hk).2,e.2⟩
  have step : (∑ k ∈ B, (k:ℝ)*f k)*(level s z.val)^2 ≤
      (4*(s:ℝ)*128^2) * ∑ k ∈ Ico (2*s+2) (4*s), (Sweep.cycles f k:ℝ)*(D z.val k)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)) (by positivity))
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have q : (k:ℝ) ≤ 4*s := by exact_mod_cast (mem_Ico.mp (sub hk)).2.le
    have u : 0 ≤ level s z.val := le_min zero_le_one (by positivity)
    have v := pow_le_pow_left₀ u
      (show level s z.val ≤ 128 * D z.val k by linarith only [hc k (mem_filter.mp hk).1]) 2
    have b := mul_le_mul q v (sq_nonneg _) (by positivity)
    rw [Sweep.cycles,if_neg (by have := (mem_Ico.mp (sub hk)).1;omega : k ≠ 1)]
    linarith only [mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ)≤f k)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<s)
  linarith only [step,mul_le_mul_of_nonneg_right t (sq_nonneg (level s z.val))]

#print axioms angular_clipped
end OPAC038.Tilt.ExactDegree
