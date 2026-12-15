import AllExactScaleBase
import Euler

/-! For each excessive coordinate use deletion at the first integer
multiple of its part size strictly above the threshold. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Singletons Limit
variable {n : ℕ}


def over (B : ℝ) (k : ℕ) (f : ℕ → ℕ) := decide (B < (k:ℝ)*f k)

def RatioBound (n : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ n → (p (n-j):ℝ) ≤ (p n:ℝ) *
    (2*exp (-(1-1/4)*(j:ℝ)/lengthScale n))

theorem over_count (hn : 0 < n) (rat : RatioBound n) {B : ℝ} (hB : 0 ≤ B)
    {k : ℕ} (hk : 0 < k) :
    (((columns n).filter (over B k)).length : ℝ) ≤
      (p n:ℝ) * (2 * exp (-(1-1/4)*B/lengthScale n)) := by
  let h := ⌊B / (k:ℝ)⌋₊+1
  let j := k*h
  have kp : 0 < (k:ℝ) := by positivity
  have lp : 0 < (lengthScale n:ℝ) := by exact_mod_cast length_positive hn
  have jbig : B < (j:ℝ) := by
    unfold j h
    push_cast
    exact (div_lt_iff₀' kp).mp (Nat.lt_floor_add_one _)
  have jm : k ≤ j := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hit (f : ℕ → ℕ) (u : over B k f = true) : j ≤ k*f k := by
    have q : B < (k:ℝ)*f k := of_decide_eq_true u
    have a : h ≤ f k := (Nat.floor_lt (by positivity : 0 ≤ B / (k:ℝ))).mpr
      ((div_lt_iff₀' kp).mpr q)
    exact Nat.mul_le_mul_left k a
  by_cases small : j ≤ n
  · have e := Euler.marked_count n k j hk jm small (Nat.mod_eq_zero_of_dvd ⟨h,rfl⟩)
    have u : ((columns n).filter (over B k)).length ≤ p (n-j) := by
      rw [← e]
      exact Typical.filter_le _ _ _ (fun f _ q => decide_eq_true (hit f q))
    refine le_trans (by exact_mod_cast u : (((columns n).filter (over B k)).length:ℝ) ≤ p (n-j))
      ((rat j small).trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left jbig.le (by norm_num)) lp.le))
      (by norm_num)) (Nat.cast_nonneg _)
  · have emp : (columns n).filter (over B k) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro f hf
      obtain ⟨hcol,u⟩ := List.mem_filter.mp hf
      have prof := (mem_columns n f).mp hcol
      have z : k ≤ n := by
        by_contra! fail
        have t := hit f u
        rw [prof.2.1 k fail,mul_zero] at t
        omega
      have t : k * f k ≤ n := (total_ge n (fun i => i * f i) k hk z).trans_eq prof.2.2
      exact small ((hit f u).trans t)
    rw [emp,List.length_nil,Nat.cast_zero]
    positivity

#print axioms over_count
end OPAC038.Tilt.ExactDegree
