import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Explicit remainder in the Basel sum

The finite sums start at one. The term at zero in the library theorem
is zero, using division in the real field.
-/

noncomputable section
open Real Finset Filter
namespace OPAC038.Compact.Powers

theorem reciprocal_diff {x : ℝ} (p : 0 < x) :
    1/(x+1)^2 ≤ 1/x - 1/(x+1) := by
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem reciprocal_partial {L : ℕ} (h : 1 ≤ L) (k : ℕ) :
    (∑ i ∈ range k, 1/(((i+L:ℕ):ℝ)+1)^2) ≤ 1/(L:ℝ) - 1/((k+L:ℕ):ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,Nat.succ_add,Nat.cast_succ]
    have p : 0 < ((k+L:ℕ):ℝ) := by exact_mod_cast (show 0 < k+L by omega)
    linarith only [ih,reciprocal_diff p]

theorem basel_tail_of_sum {L : ℕ} (h : 1 ≤ L)
    (a : HasSum (fun i : ℕ => (1:ℝ)/(i:ℝ)^2) (π^2/6)) :
    0 ≤ π^2/6 - ∑ i ∈ range L, 1/((i:ℝ)+1)^2 ∧
    π^2/6 - ∑ i ∈ range L, 1/((i:ℝ)+1)^2 ≤ 1/(L:ℝ) := by
  have b : HasSum (fun i : ℕ => (1:ℝ)/((i:ℝ)+1)^2) (π^2/6) := by
    simpa only [Nat.cast_add,Nat.cast_one,sum_range_one,Nat.cast_zero,
      zero_pow (by decide : 2 ≠ 0),div_zero,sub_zero] using
      (hasSum_nat_add_iff' (f:=fun i : ℕ => (1:ℝ)/(i:ℝ)^2) 1).mpr a
  have t := (hasSum_nat_add_iff' (f:=fun i : ℕ => (1:ℝ)/((i:ℝ)+1)^2) L).mpr b
  constructor
  · apply ge_of_tendsto' t.tendsto_sum_nat
    intro k
    exact sum_nonneg fun _ _ => by positivity
  · apply le_of_tendsto' t.tendsto_sum_nat
    intro k
    exact (reciprocal_partial h k).trans (sub_le_self _ (by positivity))

theorem reciprocal_midpoint {x : ℝ} (p : 0 ≤ x) :
    1/(x+1)^2 ≤ 1/(x+1/2) - 1/(x+1+1/2) := by
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem midpoint_partial (L k : ℕ) :
    (∑ i ∈ range k, 1/(((i+L:ℕ):ℝ)+1)^2) ≤
      1/((L:ℝ)+1/2) - 1/(((k+L:ℕ):ℝ)+1/2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,Nat.succ_add,Nat.cast_succ]
    linarith only [ih,reciprocal_midpoint (Nat.cast_nonneg (α:=ℝ) (k+L))]

theorem midpoint_tail (L : ℕ)
    (a : HasSum (fun i : ℕ => (1:ℝ)/(i:ℝ)^2) (π^2/6)) :
    0 ≤ π^2/6 - ∑ i ∈ range L, 1/((i:ℝ)+1)^2 ∧
    π^2/6 - ∑ i ∈ range L, 1/((i:ℝ)+1)^2 ≤ 1/((L:ℝ)+1/2) := by
  have b : HasSum (fun i : ℕ => (1:ℝ)/((i:ℝ)+1)^2) (π^2/6) := by
    simpa only [Nat.cast_add,Nat.cast_one,sum_range_one,Nat.cast_zero,
      zero_pow (by decide : 2 ≠ 0),div_zero,sub_zero] using
      (hasSum_nat_add_iff' (f:=fun i : ℕ => (1:ℝ)/(i:ℝ)^2) 1).mpr a
  have t := (hasSum_nat_add_iff' (f:=fun i : ℕ => (1:ℝ)/((i:ℝ)+1)^2) L).mpr b
  constructor
  · apply ge_of_tendsto' t.tendsto_sum_nat
    intro k
    exact sum_nonneg fun _ _ => by positivity
  · apply le_of_tendsto' t.tendsto_sum_nat
    intro k
    exact (midpoint_partial L k).trans (sub_le_self _ (by positivity))

end OPAC038.Compact.Powers

