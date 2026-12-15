import AllProfilePair

/-! Lower bound for the part of the deficit in the reciprocal band. -/
noncomputable section
open Real Finset
namespace OPAC038.Gap
open Tilt Tilt.ExactDegree Chord Arc Comparison Sweep
variable {n K : ℕ} {S : ℕ → ℂ} {f : ℕ → ℕ} {ε d t b R : ℝ}

theorem factor_lower : (32:ℝ) / 10^16 ≤ bandFactor := by
  have h : 1/1024 ≤ amp := Tilt.amp_floor
  have a := pow_le_pow_left₀ (by norm_num) h 2
  unfold bandFactor angleConstant
  unfold amp at a ⊢
  linarith only [a]

theorem band_local (z : Arc.C) (pd : 0 < d) (pr : 0 < R)
    (ref : TraceRange n ε S) (band : BandCeiling n d R S)
    (test : exp (-4)*angleConstant*√(n:ℝ)*(min 1 (‖z.val-1‖/d))^2 ≤
      ∑ k ∈ (Icc 1 (lowEnd n)).filter (fun k : ℕ => 1/d ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2/d),
        (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t)*(D z.val k)^2) :
    bandFactor * (√(n:ℝ)/R^2 * Sweep.U z d) ≤ (∑ k ∈ (Icc 1 (lowEnd n)).filter (fun k : ℕ => 1/d ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2/d),
      term z (exp (-t)) f S k) := by
  have b : (min 1 (‖z.val-1‖/d))^2 = Sweep.U z d := by
    unfold Sweep.U
    rw [← div_pow]
    rcases le_total (‖z.val-1‖/d) 1 with h|h
    · rw [min_eq_right h,min_eq_right (pow_le_one₀ (by positivity) h)]
    · rw [min_eq_left h,min_eq_left (one_le_pow₀ h),one_pow]
  rw [b] at test
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 8*R^2)
  refine (le_of_eq (by unfold bandFactor;field_simp;ring :
      bandFactor * (√(n:ℝ)/R^2 * Sweep.U z d) * (8*R^2) =
        exp (-4)*angleConstant*√(n:ℝ)*Sweep.U z d)).trans (test.trans ?_)
  rw [sum_mul]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨mem,lo,hi⟩ := mem_filter.mp hk
  obtain ⟨kl,ku⟩ := mem_Icc.mp mem
  have u := pow_le_pow_left₀ (norm_nonneg _) (band k kl ku lo hi) 2
  have h : 0 < 2*‖S k‖^2 := by have := (ref k kl ku).1; positivity
  have nn := term_nonneg (f:=f) (S:=S) z (exp_pos (-t)).le k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show 2*‖S k‖^2 ≤ 8*R^2 by linarith only [u]) nn)
  rw [term,div_mul_cancel₀ _ h.ne',← Real.exp_nat_mul,show -(k:ℝ)*t=(k:ℝ)* -t by ring]
  exact le_rfl


#print axioms factor_lower
#print axioms band_local
end OPAC038.Gap
