import AllAngle
import AngularSurplus

/-! Convert the log-floor and reciprocal-band charge to the same
physical deficit without parameter-specific constants. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Chord Arc Comparison Sweep
variable {n K : ℕ} {S : ℕ → ℂ} {f : ℕ → ℕ} {ε d t b R : ℝ}

def TraceRange (n : ℕ) (ε : ℝ) (S : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ lowEnd n →
    0 < ‖S k‖ ∧ ‖S k‖^2 ≤ (1-8*ε)*(lengthScale n:ℝ)

def BandCeiling (n : ℕ) (d R : ℝ) (S : ℕ → ℂ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ lowEnd n → 1/d ≤ (k:ℝ) → (k:ℝ) ≤ 2/d → ‖S k‖ ≤ 2*R

theorem log_payment (z : Arc.C) (ref : TraceRange n ε S) (q : ℝ) (hq : 0 ≤ q) :
    Comparison.chargeSum z q f (lowEnd n) ≤
      Sweep.deficit z q f S (lowEnd n) * (2*((1-8*ε)*(lengthScale n:ℝ))) := by
  rw [Comparison.chargeSum,Sweep.deficit,Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  obtain ⟨a,b⟩ := ref (i+1) (by omega) (mem_range.mp hi)
  exact (Sweep.term_le z hq a le_rfl).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left b (by norm_num)) (term_nonneg z hq _))

def bandFactor := exp (-4) * angleConstant / 8
theorem bandFactor_pos : 0 < bandFactor := by
  have := angleConstant_pos
  unfold bandFactor;positivity

theorem band_payment (z : Arc.C) (pd : 0 < d) (pr : 0 < R)
    (ref : TraceRange n ε S) (band : BandCeiling n d R S)
    (test : exp (-4)*angleConstant*√(n:ℝ)*(min 1 (‖z.val-1‖/d))^2 ≤
      ∑ k ∈ (Icc 1 (lowEnd n)).filter (fun k : ℕ => 1/d ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2/d),
        (Sweep.cycles f k:ℝ)*exp (-(k:ℝ)*t)*(D z.val k)^2) :
    bandFactor * (√(n:ℝ)/R^2 * Sweep.U z d) ≤ Sweep.deficit z (exp (-t)) f S (lowEnd n) := by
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
  have e : Sweep.deficit z (exp (-t)) f S (lowEnd n) =
      ∑ k ∈ Icc 1 (lowEnd n), term z (exp (-t)) f S k := by
    rw [Sweep.deficit,show Icc 1 (lowEnd n) = Ico 1 (lowEnd n+1) by
      ext k;rw [mem_Ico,mem_Icc];omega,sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    simp only [add_comm 1]
  rw [e,sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun k : ℕ => 1/d ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2/d) (Icc 1 (lowEnd n)))
    (fun k _ _ => mul_nonneg (term_nonneg z (exp_pos _).le k) (by positivity)))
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

#print axioms log_payment
#print axioms band_payment
end OPAC038.Tilt.ExactDegree
