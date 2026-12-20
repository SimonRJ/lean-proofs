import QuantRateQuietDen
import QuantRateQuietScalar
import QuantLaterAbel

/- First damped-moment Lipschitz bound with the actual saved denominator. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Arc Comparison Chord
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)
variable {d r s η : ℝ}

theorem quiet_term (reg : Sweep.Regular (index a.u) a.M f) (hr : d/4 ≤ r)
    (hs : d/4 ≤ s) (h : |r-s| ≤ η) (z w : Chord.Circle) (hz : ‖z.val-w.val‖ ≤ η)
    (k : ℕ) (hk : 1 ≤ k) :
    |term z (exp (-r)) f (p.savedSums U x) k - term w (exp (-s)) f (p.savedSums U x) k| *
      (N a:ℝ)^2 ≤ 12*η * (exp (-(d/4*(k:ℝ)))*((k:ℝ)*f k)) := by
  have he := (abs_nonneg _).trans h
  by_cases ha : k ∈ powers a f
  · have n : 0 < (N a:ℝ) := by exact_mod_cast (fitted_size_pos a (first a))
    have pos := lt_of_lt_of_le (by positivity : 0 < (N a:ℝ)/2) (p.saved_low U x k ha)
    have le := pow_le_pow_left₀ (by positivity) (p.saved_low U x k ha) 2
    have b : (Sweep.cycles f k:ℝ) ≤ f k := by
      exact_mod_cast (show Sweep.cycles f k ≤ f k by unfold Sweep.cycles; split <;> omega)
    have e := mul_le_mul b (Quiet.weight_change hr hs h z w hz k)
      (abs_nonneg _) (Nat.cast_nonneg _)
    unfold term
    rw [←sub_div,mul_assoc,mul_assoc (Sweep.cycles f k:ℝ),←mul_sub,abs_div,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (by positivity :
        0 < 2*‖p.savedSums U x k‖^2),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right e (sq_nonneg _)).trans ?_
    have low := mul_le_mul_of_nonneg_left le
      (show 0 ≤ 24*η*(exp (-(d/4*(k:ℝ)))*((k:ℝ)*f k)) by positivity)
    linarith only [low]
  · have c : Sweep.cycles f k = 0 := by rw [powers_iff reg] at ha; omega
    simp only [term,c,Nat.cast_zero,zero_mul,zero_div,sub_zero,abs_zero]
    positivity

theorem quiet_deficit (reg : Sweep.Regular (index a.u) a.M f) (i : Fin a.tail.length)
    (hr : laterDepth a i/4 ≤ r) (hs : laterDepth a i/4 ≤ s) (h : |r-s| ≤ η)
    (z w : Chord.Circle) (hz : ‖z.val-w.val‖ ≤ η) :
    |Sweep.deficit z (exp (-r)) f (p.savedSums U x) (standard a.M) -
      Sweep.deficit w (exp (-s)) f (p.savedSums U x) (standard a.M)| * laterDepth a i ≤
        600*η*Saddle.T a.M^12 := by
  have he := (abs_nonneg _).trans h
  have n : 0 < (N a:ℝ) := by exact_mod_cast (fitted_size_pos a (first a))
  have hd := later_pos a i
  have ht : 0 < Saddle.T a.M := by linarith only [a.large]
  have lower : (a.M:ℝ) ≤ (N a:ℝ)^2 * Saddle.T a.M^12 := by
    have u := pow_le_pow_left₀ (Real.sqrt_nonneg _) (gap_size a f (first a)) 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,←pow_mul] at u
    exact u
  apply le_of_mul_le_mul_right _ (pow_pos n 2)
  rw [mul_right_comm,Sweep.deficit,Sweep.deficit,←sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)) hd.le).trans ?_
  rw [Finset.sum_mul]
  have v := Finset.sum_le_sum (s:=range (standard a.M)) (fun k _ =>
    p.quiet_term U x reg hr hs h z w hz (k+1) (Nat.succ_pos k))
  refine (mul_le_mul_of_nonneg_right v hd.le).trans ?_
  simp only [Nat.cast_succ,←mul_sum]
  have b := (sum_le_sum_of_subset_of_nonneg (f:=fun k : ℕ =>
      exp (-(laterDepth a i / 4 * ((k:ℝ)+1))) * (((k:ℝ)+1) * f (k+1)))
     (range_mono (band_in_support a))
    (fun _ _ _ => by positivity)).trans (LaterAbel.first reg i)
  have t := mul_le_mul_of_nonneg_left b (show 0 ≤ 12*η by positivity)
  refine (mul_le_mul_of_nonneg_right t hd.le).trans ?_
  rw [mul_assoc (12*η),div_mul_cancel₀ _ hd.ne']
  linarith only [mul_le_mul_of_nonneg_left lower he]

#print axioms quiet_deficit
end PreparedColumn
end OPAC038.Torus.Iterated.Fitted.Outside
