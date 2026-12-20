import QuantTopKernel
import QuantTopMass
import LaterShort

/-! Uniform O(step²) phase bound at every fitted active frequency,
with a radius-dependent threshold chosen before the profile. -/
noncomputable section
open MeasureTheory Finset Metric Real
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Tilt Tilt.Sweep Tilt.Growth WindowLaw Outside Outside.TopKernel

theorem phase_step_sq (B : ℝ) (hb : 1 ≤ B) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ p : ↥(Outside.powers a f),
      phase p * B ≤ step a.M ^ 2 := by
  let A := 2*π*(B+1)
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨m,hm⟩ := later_step_small (512*A)
  refine ⟨m,?_⟩
  intro a am f hf reg p
  obtain ⟨hc,he,hw⟩ := Saddle.cube_facts (Saddle.large a.h a.S.toSampling)
  have cp : 0 < Saddle.cube a.M := by linarith only [hc]
  obtain ⟨hl,hu⟩ := topFactor_bounds hf reg
  have hp : 0 < topFactor a f := lt_of_lt_of_le (by norm_num) hl
  have l : 512*A ≤ Saddle.cube a.M := by
    apply le_of_mul_le_mul_right _ (step_small (Saddle.initial a.h) a.S.toSampling).1
    rw [mul_comm (Saddle.cube a.M),hw]
    exact hm a am
  have u : topFactor a f * (A * Saddle.cube a.M ^ 2) ≤ Saddle.T a.M := by
    rw [← mul_assoc,← he,pow_succ' _ 2]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hu ha.le).trans l) (sq_nonneg _)
  have e := Outlier.top_small a.h a.S.toSampling
    (mul_pos hp (show 0 < A*Saddle.cube a.M^2 by positivity)) u
  rw [← topTurns_radius hf reg,Outlier.Small] at e
  have q : topTurns a f * (A*Saddle.cube a.M^2) =
      topTau a f * (B+1) * Saddle.cube a.M^2 := by
    unfold topTurns A
    field_simp
    ring
  rw [q,← mul_assoc] at e
  apply phase_short (by linarith : 0 < B) _ p
  rw [abs_of_nonneg (show 0 ≤ topTau a f by unfold topTau; positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Saddle.cube a.M^2)
  rw [← mul_pow,hw,one_pow]
  exact e.trans (by linarith only [Chord.amp_small])

theorem total_mass_two :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∑ p, topMass a f p ≤ 2 := by
  obtain ⟨m,hm⟩ := topMass_low (by norm_num : (0:ℝ)<1)
  refine ⟨m,?_⟩
  intro a am f hf reg
  have h := add_le_add (topMass_high hf reg).le (hm a am f hf reg)
  rw [← sum_add_distrib,one_add_one_eq_two] at h
  refine le_trans (sum_le_sum ?_) h
  intro p _
  split <;> simp

#print axioms phase_step_sq
#print axioms total_mass_two
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
