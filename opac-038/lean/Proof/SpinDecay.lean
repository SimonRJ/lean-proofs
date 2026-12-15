import SpinMixed

/-!
# Finite exponential moments for the mixed terms

Two applications of the tangent bound for the exponential majorise
each term by a telescoping difference. No infinite series is needed.
-/
noncomputable section
open Finset Real
namespace OPAC038.Torus.Iterated.Fitted.Spin

theorem decay_step (x : ℝ) {d : ℝ} (hd : 0 < d) :
    x * Real.exp (-x * d / 2) ≤
      16 / d^2 * (Real.exp (-(x-1) * d / 4) - Real.exp (-x * d / 4)) := by
  have h : x * d / 4 ≤ Real.exp (x * d / 4) := by
    linarith only [Real.add_one_le_exp (x*d/4)]
  have g : d / 4 ≤ Real.exp (d / 4) - 1 := by
    linarith only [Real.add_one_le_exp (d/4)]
  have pos : 0 < d^2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  calc
    _ = 16 * (d/4) * (x*d/4 * Real.exp (-x*d/2)) := by ring
    _ ≤ 16 * (d/4) * (Real.exp (x*d/4) * Real.exp (-x*d/2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
        (by positivity)
    _ = 16 * (d/4) * Real.exp (-x*d/4) := by
      rw [← Real.exp_add, show x*d/4 + -x*d/2 = -x*d/4 by ring]
    _ ≤ 16 * (Real.exp (d/4)-1) * Real.exp (-x*d/4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g (by norm_num)) (Real.exp_pos _).le
    _ = _ := by
      rw [show -(x-1)*d/4 = d/4 + -x*d/4 by ring, Real.exp_add]
      ring

theorem decay_partial (n : ℕ) {d : ℝ} (hd : 0 < d) :
    (∑ k ∈ range (n+1), (k:ℝ) * Real.exp (-(k:ℝ) * d / 2)) ≤
      16 / d^2 * (1 - Real.exp (-(n:ℝ) * d / 4)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := decay_step ((n+1:ℕ):ℝ) hd
    rw [Nat.cast_succ, add_sub_cancel_right] at h
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith only [h,ih]

theorem decay_series (K : Finset ℕ) {d : ℝ} (hd : 0 < d) :
    (∑ k ∈ K, (k:ℝ) * Real.exp (-(k:ℝ) * d / 2)) ≤ 16 / d^2 := by
  let n := K.sup id
  have sub : K ⊆ range (n+1) := by
    intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hk))
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => by positivity)).trans
  apply (decay_partial n hd).trans
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)

#print axioms decay_step
#print axioms decay_partial
#print axioms decay_series
end OPAC038.Torus.Iterated.Fitted.Spin
