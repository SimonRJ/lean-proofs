import SliceDensity
import SliceMoment
import SliceRestore

/-!
Lebesgue integral estimates for the compact law, prior to slicing.
The comparison and small-box bound are uniform in the dimension.
-/
noncomputable section
open MeasureTheory Finset Real
namespace OPAC038.Compact.Slice
open Powers Ensemble
variable {N d p : ℕ} {D R : ℝ}

def sectionBox (d : ℕ) (R : ℝ) :=
  {v : Fin d → ℝ | restorePair (0,v) ∈ cube (d+1) R}

theorem section_cont (d : ℕ) : Continuous (fun v : Fin d → ℝ => restorePair (0,v)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [restorePair_zero]
    exact continuous_const.sub (continuous_finset_sum _ fun i _ => continuous_apply i)
  | succ j =>
    simp only [restorePair_succ]
    exact (continuous_apply j).add continuous_const

theorem section_compact (d : ℕ) (R : ℝ) : IsCompact (sectionBox d R) := by
  have c : IsClosed (sectionBox d R) :=
    (cube_compact (d+1) R).isClosed.preimage (section_cont d)
  apply (cube_compact d R).of_isClosed_subset c
  intro v h
  apply cube_iff.mpr
  intro i
  simpa using (cube_iff.mp (show restorePair (0,v) ∈ cube (d+1) R from h)) i.succ

def moment (N p : ℕ) (R : ℝ) (x : Fin p → ℝ) :=
  exp ((clipped (gaussian N (3*R)) p R x)^2/1152)

theorem moment_cont (pn : 1 ≤ N) (hr : 1 ≤ R) (d : ℕ) :
    Continuous (moment N (d+1) R) := by
  have h : 1 ≤ 3*R := by linarith
  haveI := law_probability (gaussian_ne_zero pn h) (by linarith) (gaussian_support N (3*R)) d
  exact (((clipped_cont (gaussian_pos pn h (d+1)) (by linarith : 0 < R)).pow 2).div_const _).rexp

theorem volume_law (z : 0 < Z (gaussian N D) p) (F : (Fin p → ℝ) → ℝ) :
    (∫ x, F x ∂law (gaussian N D) p) =
      (∫ x in cube p D, weight N x * F x) / Z (gaussian N D) p := by
  rw [law_integral z,integral_pm_gaussian]
  simp only [weight,radial,mul_assoc]

theorem ambient (pn : 1 ≤ N) (hr : 1 ≤ R) (d : ℕ) :
    (∫ x in cube (d+1) (3*R), weight N x * moment N (d+1) R (center x)) ≤
      30 * Z (gaussian N (3*R)) (d+1) := by
  have z := gaussian_pos pn (by linarith : 1 ≤ 3*R) (d+1)
  rw [← div_le_iff₀ z, ← volume_law z (fun x => moment N (d+1) R (center x))]
  exact (centered_moment pn hr (Nat.succ_pos d)).2

theorem small_cube (big : 10^6 ≤ R) (dn : d+1 ≤ N) :
    (1 - exp (-(N:ℝ))) * Z (gaussian N (3*R)) (d+1) ≤
      ∫ x in cube (d+1) (R/64), weight N x := by
  have z := gaussian_pos (by omega : 1 ≤ N) (by linarith : 1 ≤ 3*R) (d+1)
  haveI := reference_probability big dn
  let C := cube (d+1) (R/64)
  have m : MeasurableSet C := (cube_compact _ _).measurableSet
  have sub : C ⊆ cube (d+1) (3*R) := by
    intro x h
    exact cube_iff.mpr fun i => (cube_iff.mp h i).trans (by linarith)
  have b : (escaped (d+1) (R/64))ᶜ ⊆ C := by
    intro x h
    exact cube_iff.mpr fun i => le_of_not_ge fun hi => h ⟨i,hi⟩
  have a := (box_mass big dn).trans (measureReal_mono b)
  have t := volume_law z (C.indicator (fun _ => (1:ℝ)))
  have e (x : Fin (d+1) → ℝ) : weight N x * C.indicator (fun _ => (1:ℝ)) x =
      C.indicator (weight N) x := by
    by_cases h : x ∈ C <;> simp [h]
  simp_rw [e] at t
  rw [integral_indicator m,setIntegral_const,smul_eq_mul,mul_one,
    integral_indicator m,Measure.restrict_restrict m,Set.inter_eq_self_of_subset_left sub] at t
  exact (le_div_iff₀ z).mp (a.trans_eq t)

end OPAC038.Compact.Slice
