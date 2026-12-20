import AsymptoticDivisor
import Euler

/-! A rectangular lower bound on the divisor convolution with p.
The range over multiplicities may be cut at any positive integer. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.Tilt.AllProfile
open Singletons Limit


def partEntry (n d j : ℕ) := if j ≠ 0 ∧ j % d = 0 then d * p (n-j) else 0

theorem rect (n : ℕ) : (n:ℝ)*p n =
    ∑ d ∈ range (n+1), ∑ j ∈ range (n+1), (partEntry n d j:ℝ) := by
  rw [← Nat.cast_mul, Euler.euler,
    total_to_range _ (by simp [Moment.sigma,total]),sum_comm]
  apply sum_congr rfl
  intro j hj
  by_cases h : j = 0
  · subst j; simp [partEntry,Moment.sigma,total]
  have hu := mem_range.mp hj
  rw [Divisor.rectangular_sigma (show 0 < j by omega) (show j ≤ n by omega),
    Nat.cast_mul,total_to_range _ (by simp),sum_mul]
  apply sum_congr rfl
  intro d _
  by_cases e : j % d = 0 <;> simp [partEntry,e,h]

def stepMass (n r d : ℕ) : ℝ := if r*d ≤ n then (d:ℝ) * p (n-r*d) else 0

theorem rect_lower (n u : ℕ) :
    ∑ i ∈ range u, ∑ d ∈ range (n+1), stepMass n (i+1) d ≤ (n:ℝ)*p n := by
  rw [sum_comm,rect]
  apply sum_le_sum
  intro d _
  by_cases z : d = 0
  · subst d
    simp [stepMass, partEntry]
  let S := (range u).filter fun i => (i+1)*d ≤ n
  let f : ℕ → ℕ := fun i => (i+1)*d
  have hs : S.image f ⊆ range (n+1) := by
    intro j hj
    obtain ⟨i,h,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  have inj : Set.InjOn f ↑S := by
    intro i _ j _ e
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero z) e)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun j => (partEntry n d j:ℝ))
    hs (fun _ _ _ => Nat.cast_nonneg _))
  rw [sum_image inj]
  unfold stepMass S
  rw [← sum_filter]
  apply sum_le_sum
  intro i _
  have non : f i ≠ 0 := Nat.mul_ne_zero (by omega) z
  have dvd : f i % d = 0 := Nat.mod_eq_zero_of_dvd ⟨i+1,Nat.mul_comm _ _⟩
  rw [partEntry,if_pos ⟨non,dvd⟩,Nat.cast_mul]

#print axioms rect_lower
end OPAC038.Tilt.AllProfile
