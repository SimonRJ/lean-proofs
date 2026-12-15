import AllTested
import AllIntegralVariableBase

/-! Complete the prefix bounds on the two ranges where no large
family of concentration tests is necessary. -/
noncomputable section
open Real Finset Filter Topology
namespace OPAC038.Tilt.ExactDegree
open Singletons
variable {N L n : ℕ}

theorem short_prefix {j : ℕ} {f : ℕ → ℕ} (hj : j ≤ 4*10^10) (big : 10^6 ≤ log (n:ℝ))
    (cap : ∀ k : ℕ, k ≤ 4*10^10 → (k:ℝ)*f k ≤ lengthScale n*log (n:ℝ)/10^6)
    (hn : 0 < n) :
    |(weight j f:ℝ) - lengthScale n * partialMean (lengthScale n) j| ≤
        (lengthScale n:ℝ)*√(j:ℝ)*(3*log (n:ℝ)) := by
  let L := lengthScale n
  have lp := length_positive hn
  have hp : 0 < (L:ℝ) := by exact_mod_cast lp
  let r := (L:ℝ)*log (n:ℝ)/10^6
  have hr : (L:ℝ) ≤ r := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_left big hp.le]
  have w : (weight j f:ℝ) ≤ (j:ℝ)*r := by
    rw [weight_eq]
    have h : ∑ k ∈ range j, ((k:ℝ)+1)*f (k+1) ≤ ∑ _ ∈ range j, r := by
      exact sum_le_sum (fun k hk => by
        simpa only [Nat.cast_add,Nat.cast_one] using cap (k+1) (by have := mem_range.mp hk;omega))
    simpa using h
  have c (i : ℕ) : 0 ≤ center (((i:ℝ)+1)/L) ∧ center (((i:ℝ)+1)/L) ≤ 1 :=
    center_bounds (by positivity)
  have u : 0 ≤ partialMean L j := sum_nonneg fun k _ => (c k).1
  have v : partialMean L j ≤ (j:ℝ) := by
    unfold partialMean
    simpa using (sum_le_sum (s:=range j) (fun k _ => (c k).2))
  have b : (L:ℝ)*partialMean L j ≤ (j:ℝ)*r :=
    (mul_le_mul hr v u (hp.le.trans hr)).trans_eq (mul_comm _ _)
  have h : (j:ℝ) ≤ √(j:ℝ)*10^6 := by
    have m : √(j:ℝ) ≤ 10^6 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num,by exact_mod_cast (show j ≤ (10^6)^2 by omega)⟩
    simpa only [Real.mul_self_sqrt (Nat.cast_nonneg j)] using
      mul_le_mul_of_nonneg_left m (Real.sqrt_nonneg (j:ℝ))
  have a : 0 ≤ (L:ℝ)*partialMean L j := mul_nonneg hp.le u
  refine le_trans (b:=(j:ℝ)*r) (abs_le.mpr
    ⟨by linarith only [b,Nat.cast_nonneg (α:=ℝ) (weight j f)],by linarith only [w,a]⟩) ?_
  change _ ≤ (L:ℝ)*√(j:ℝ)*(3*log (n:ℝ))
  have y := mul_le_mul_of_nonneg_right h (hp.le.trans hr)
  have d : 0 ≤ log (n:ℝ) := by linarith only [big]
  exact y.trans (by unfold r; linarith only [mul_nonneg (mul_nonneg hp.le (sqrt_nonneg (j:ℝ))) d])

theorem excess_prefix {j : ℕ} (hj : n ≤ j) (hn : 0 < n) (f : ℕ → ℕ) (hf : Profile n f) :
    |(weight j f:ℝ) - lengthScale n * partialMean (lengthScale n) j| ≤
        (lengthScale n:ℝ)*√(j:ℝ)*81 := by
  let L := lengthScale n
  have hp : 0 < L := length_positive hn
  have q : weight j f = n := by
    induction j,hj using Nat.le_induction with
    | base => exact hf.2.2
    | succ j hj ih =>
      change weight j f + (j+1)*f (j+1) = _
      rw [ih,hf.2.1 _ (by omega),mul_zero,add_zero]
  have lo : 0 ≤ partialMean L j := sum_nonneg fun k _ => (center_bounds (by positivity)).1
  have hi := Sweep.mean_upper hp j
  have left : (n:ℝ) ≤ 2*(L:ℝ)*√(j:ℝ) := by
    have l : √(n:ℝ) ≤ 2*L := by linarith only [length_lower n]
    exact (Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) n)).symm.trans_le
      (mul_le_mul l (Real.sqrt_le_sqrt (by exact_mod_cast hj)) (sqrt_nonneg _) (by positivity))
  have right : (L:ℝ) ≤ 4*√(j:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast ((length_sq n).trans (Nat.mul_le_mul_left 16 hj))
  rw [q]
  change |(n:ℝ)-(L:ℝ)*partialMean L j| ≤ (L:ℝ)*√(j:ℝ)*81
  have np := Nat.cast_nonneg (α:=ℝ) n
  have l := Nat.cast_nonneg (α:=ℝ) L
  have r := mul_nonneg l (sqrt_nonneg (j:ℝ))
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left hi l,
    mul_le_mul_of_nonneg_left right l,r,np],by linarith only [left,r,mul_nonneg l lo]⟩

#print axioms short_prefix
#print axioms excess_prefix
end OPAC038.Tilt.ExactDegree
