import AsymptoticDivisor
import AnalyticHeights

/-! Subsolution for the Euler recurrence. The polynomial weight is
deliberately coarse. It pays for a uniform curvature error and for
all multiplicities omitted when applying the recurrence. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.Tilt.AllProfile
open Singletons Limit

def order : ℕ := 4096
def trial (c : ℝ) (n : ℕ) := c * exp (2*Limit.alpha*√(n:ℝ)) / ((n:ℝ)+1)^order

theorem trial_pos {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 < trial c n := by
  unfold trial; positivity

theorem a_bounds : 1 ≤ Limit.alpha ∧ Limit.alpha ≤ 2 :=
  ⟨Saddle.alpha_bounds.1,Saddle.alpha_bounds.2.trans (by norm_num)⟩

theorem root_shift {a M m k : ℝ} (ha : 1 ≤ a) (hM : 0 < M)
    (hm : 0 ≤ m) (hk : k = M^2-m^2) :
    -(a*k/M) - (a*k/M)^2/M ≤ 2*a*m - 2*a*M := by
  have h := mul_nonneg (sq_nonneg (M-m)) (show 0 ≤ 2*M*m + m^2 by positivity)
  have h₁ : (M-m)^2*M^2 ≤ k^2 := by rw [hk]; linarith only [h]
  have hp : 0 < a := by linarith
  have v := h₁.trans (le_mul_of_one_le_left (sq_nonneg _) ha)
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ a*M),
    congrArg (fun z : ℝ => z*M^3*a) hk]

theorem pow_shift {a M k n : ℝ} (ha : a ≤ 2) (hM : 1 ≤ M)
    (hk : 0 ≤ k) (hn : M^2 = n) :
    1024*(a*k/M)/M ≤ 4096*(k/(n+1)) := by
  rw [← hn]
  have u : 0 < M := by linarith
  have z := mul_le_mul ha
    (show M^2+1 ≤ 2*M^2 by nlinarith) (by positivity) (by norm_num)
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right z hk]

theorem trial_log {c : ℝ} (hc : 0 < c) (n : ℕ) :
    log (trial c n) = log c + 2*Limit.alpha*√(n:ℝ) - 4096 * log ((n:ℝ)+1) := by
  unfold trial
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul hc.ne' (by positivity),
    log_exp,log_pow,show (order:ℝ) = 4096 by norm_num [order]]

theorem trial_le {c : ℝ} (hc : 0 < c) {n k : ℕ} (hk : k ≤ n)
    (hh : 1 ≤ √(n:ℝ)) :
    let M := √(n:ℝ)
    let x := Limit.alpha*k/M
    trial c n * exp (-x) * (1 + 1024*x/M - x^2/M) ≤ trial c (n-k) := by
  intro M x
  have tr := trial_pos hc n
  have a := root_shift a_bounds.1 (show 0 < M by unfold M;linarith)
    (sqrt_nonneg ((n-k:ℕ):ℝ)) (show (k:ℝ) = M^2-√((n-k:ℕ):ℝ)^2 by
      unfold M;rw [sq_sqrt (by positivity),sq_sqrt (by positivity),Nat.cast_sub hk];ring)
  have b := pow_shift a_bounds.2 hh (Nat.cast_nonneg (α:=ℝ) k) (sq_sqrt (by positivity))
  have l : (k:ℝ)/(n+1) ≤ log ((n:ℝ)+1) - log (((n-k:ℕ):ℝ)+1) := by
    have h := Real.log_le_sub_one_of_pos
      (by positivity : 0 < (((n-k:ℕ):ℝ)+1)/((n:ℝ)+1))
    rw [Real.log_div (by positivity) (by positivity)] at h
    have e : (((n-k:ℕ):ℝ)+1)/((n:ℝ)+1) - 1 = -(k:ℝ)/(n+1) := by
      rw [Nat.cast_sub hk];field_simp
    rw [e,neg_div] at h
    linarith only [h]
  have y := mul_le_mul_of_nonneg_left (add_one_le_exp (1024*x/M-x^2/M))
    (by positivity : 0 ≤ trial c n * exp (-x))
  rw [show 1024*x/M-x^2/M+1 = 1+1024*x/M-x^2/M by ring] at y
  refine y.trans ?_
  rw [mul_assoc,← Real.exp_add,← Real.log_le_log_iff (by positivity) (trial_pos hc _),
    Real.log_mul tr.ne' (by positivity),log_exp,trial_log hc,trial_log hc]
  unfold x M at *
  linarith only [a,b,l]

#print axioms trial_le
end OPAC038.Tilt.AllProfile
