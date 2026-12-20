import SliceWeight
import SliceMap

/-!
## The slice weight in trace coordinates

The free coordinates describe the same centred configuration at
every trace. The remaining scalar factor is computed explicitly.
-/
noncomputable section
open Real Finset
namespace OPAC038.Compact.Slice
variable {N d : ℕ} {s g R : ℝ}

theorem restore_shift (s g : ℝ) (v : Fin d → ℝ) :
    shift (restorePair (s,v)) ((g-s)/((d+1:ℕ):ℝ)) = restorePair (g,v) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [shift,restorePair_zero,Nat.cast_succ]
    ring
  | succ i =>
    simp only [shift,restorePair_succ,Nat.cast_succ]
    ring

theorem restore_center (g : ℝ) (v : Fin d → ℝ) :
    center (restorePair (g,v)) = restorePair (0,v) := by
  rw [center_eq,sum_restorePair]
  exact restore_shift g 0 v

theorem weight_restore (N : ℕ) (g : ℝ) (v : Fin d → ℝ) :
    weight N (restorePair (g,v)) =
      weight N (restorePair (0,v)) * exp (-(N:ℝ)*g^2/(2*((d:ℝ)+1))) := by
  rw [weight_center N (Nat.succ_pos d),restore_center,sum_restorePair,Nat.cast_succ]

theorem weight_restore_full (g : ℝ) (v : Fin d → ℝ) :
    weight (d+1) (restorePair (g,v)) =
      weight (d+1) (restorePair (0,v)) * exp (-(g^2)/2) := by
  rw [weight_full (Nat.succ_pos d),restore_center,sum_restorePair]

theorem restore_cost (le : d+1 ≤ N) (near : 9*N ≤ 10*(d+1))
    (s : ℝ) (hg : |g| ≤ 1) (v : Fin d → ℝ) :
    exp (s^2/2) * weight N (restorePair (s,v)) ≤
      exp (5/9) * weight N (restorePair (g,v)) := by
  have e := trace_cost (Nat.succ_pos d) le near (sum_restorePair (s,v)) hg
  rw [restore_shift] at e
  exact e

theorem restore_box (hr : 1 ≤ R) (hg : |g| ≤ 1) {v : Fin d → ℝ}
    (b : ∀ i, |restorePair (s,v) i| ≤ R) (i : Fin (d+1)) :
    |restorePair (g,v) i| ≤ 3*R := by
  have e := shift_box (Nat.succ_pos d) (sum_restorePair (s,v)) b hr hg i
  rw [restore_shift] at e
  exact e

theorem restore_inner {v : Fin d → ℝ}
    (b : ∀ i, |restorePair (g,v) i| ≤ R/64) (i : Fin (d+1)) :
    |restorePair (0,v) i| ≤ R/32 := by
  have e := center_box (Nat.succ_pos d) b i
  rw [restore_center] at e
  linarith only [e]

end OPAC038.Compact.Slice
