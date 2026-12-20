import AllProfileDecayRadius

/-! Uniform upper and lower radial bounds, including the exact
number of preceding nodes and the total unweighted rank. -/
noncomputable section
open Filter Real Finset Topology
namespace OPAC038.AllScale
open Tilt.ExactDegree Coupled
variable {n k : ℕ} {t : List ℕ} {γ : ℝ}

def count (n : ℕ) (t : List ℕ) (j : Labels n t) : ℝ := (sizes n t).get j

theorem total_count (n : ℕ) (t : List ℕ) :
    (∑ j, count n t j) = (↑(N n+B n+t.sum):ℝ) := by
  unfold count
  rw [← Nat.cast_sum,← List.sum_ofFn,List.ofFn_get,sizes,List.sum_cons,List.sum_cons,←Nat.add_assoc]

theorem earlier_count (n : ℕ) (t : List ℕ) (i : Fin (B n :: t).length) :
    (∑ j : Labels n t, if j < i.succ then count n t j else 0) = (before n t i : ℝ) := by
  rw [← Finset.sum_filter,← prev n t [] (fun _ => 0)]
  rfl

theorem radial_positive (n : ℕ) (t : List ℕ) (k : ℕ) : 0 < radialSum n t k := by
  let j : Labels n t := ⟨0,Nat.zero_lt_succ _⟩
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f:=fun i : Labels n t =>
    ((sizes n t).get i:ℝ)*exp (-(k:ℝ)*depth n (t.length+1) i.val))
    (fun _ _ => by positivity) (Finset.mem_univ j))
  change 0 < (N n:ℝ) * exp _
  unfold N
  positivity

theorem radial_node (h : Ready γ n) (t : List ℕ) (k : ℕ) (j : Labels n t) :
    count n t j * exp (-(k:ℝ)*depth n (t.length+1) j.val) ≤ count n t j := by
  have q : 0 ≤ depth n (t.length+1) j.val := by
    by_cases z : j.val = 0
    · simp [depth,z]
    exact (depth_pos h (by omega)).le
  exact mul_le_of_le_one_right (by unfold count; positivity)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp) q))

theorem radial_total (h : Ready γ n) (t : List ℕ) (k : ℕ) :
    radialSum n t k ≤ (↑(N n+B n+t.sum):ℝ) := by
  rw [← total_count]
  exact sum_le_sum fun j _ => radial_node h t k j

theorem radial_late (h : Ready γ n) (i : Fin (B n :: t).length) (j : Labels n t)
    (sep : Tn n * depth n (t.length+1) (i.val+1) ≤ depth n (t.length+1) j.val)
    (band : 1/depth n (t.length+1) (i.val+1) ≤ (k:ℝ)) :
    count n t j * exp (-(k:ℝ)*depth n (t.length+1) j.val) ≤ count n t j/M n := by
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by unfold count;positivity)
  rw [← exp_log h.mass,← exp_neg,exp_le_exp,neg_mul,neg_le_neg_iff]
  have q := (div_le_iff₀ (depth_pos h (by omega : 1 ≤ i.val+1))).mp band
  change Tn n ≤ _
  linarith only [mul_le_mul_of_nonneg_left q h.depth_pos.le,
    mul_le_mul_of_nonneg_left sep (Nat.cast_nonneg (α:=ℝ) k)]

#print axioms radial_total
#print axioms radial_late
end OPAC038.AllScale

