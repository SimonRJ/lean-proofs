import AllMoment
import AllExactScaleBound

/-! Physical cycle counts and the size of the high-frequency interval. -/
noncomputable section
open Filter Real Finset
namespace OPAC038.Tilt.ExactDegree
open Moments

theorem high_from_empirical {n : ℕ} (hn : 0 < n) (m : ℕ) (f : ℕ → ℕ) :
    empirical m n f - empirical m (lowEnd n) f =
      ∑ k ∈ Ioc (lowEnd n) n, (k:ℝ)^(m+1) * Sweep.cycles f k := by
  have hp : 0 < lowEnd n := Nat.floor_pos.mpr (Real.one_le_rpow
    (Real.one_le_sqrt.mpr (by exact_mod_cast hn)) (by norm_num))
  unfold empirical
  rw [← sum_range_add_sum_Ico _ (low_le_degree n),add_sub_cancel_left]
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    have := mem_Ico.mp hi
    change i+1 ∈ Ioc (lowEnd n) n
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ e;change i+1 = j+1 at e;omega
  · intro k hk
    have := mem_Ioc.mp hk
    exact ⟨k-1,mem_Ico.mpr ⟨by omega,by omega⟩,by change k-1+1 = k;omega⟩
  · intro i hi
    have := mem_Ico.mp hi
    rw [Nat.cast_succ,Sweep.cycles,if_neg (by omega : i+1 ≠ 1)]

theorem cycle_moments {n : ℕ} (hn : 0 < n) {ι : Type} [Fintype ι]
    {a : ι → Fin n → ℝ} {f : ℕ → ℕ} (hf : Profile n f)
    (pass : passes (lengthScale n) (family a) f)
    (size : (2+slack ι n)^9 ≤ (lengthScale n:ℝ)) (hk : 128*lowEnd n ≤ lengthScale n) :
    (√(n:ℝ))^3 / 32768 ≤ (∑ k ∈ Ioc (lowEnd n) n, (k:ℝ)^2 * Sweep.cycles f k) ∧
    (∑ k ∈ Ioc (lowEnd n) n, (k:ℝ)^2 * Sweep.cycles f k) ≤ 784 * (√(n:ℝ))^3 ∧
    (∑ k ∈ Ioc (lowEnd n) n, (k:ℝ)^4 * Sweep.cycles f k) ≤ 442432 * (√(n:ℝ))^5 := by
  obtain ⟨l,r,w⟩ := AllMoment.bounds pass hf le_rfl (length_sq n) size hk
  rw [high_from_empirical hn] at l r w
  have lb := pow_le_pow_left₀ (by positivity) (length_lower n) 3
  have ub := pow_le_pow_left₀ (by positivity) (length_upper hn) 3
  have vb := pow_le_pow_left₀ (by positivity) (length_upper hn) 5
  norm_num only [Nat.reduceAdd] at l r w
  exact ⟨by linarith only [l,lb], by linarith only [r,ub], by linarith only [w,vb]⟩

#print axioms high_from_empirical
#print axioms cycle_moments
end OPAC038.Tilt.ExactDegree
