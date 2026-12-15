import TopWidth

/-! On every fixed disk, the actual largest active frequency times the
first width tends uniformly to zero over fitted regular profiles. -/
noncomputable section
open Real
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Moments

theorem top_short_any {R ε : ℝ} (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
      (cutoff (index a.u) : ℝ) * (|topTau a f| * (R+1)) ≤ ε := by
  have r : 0 < R+1 := by linarith
  obtain ⟨m,hm⟩ := topTurns_cutoff (R := 2 * π * (R+1) / ε) (by positivity)
  refine ⟨m,?_⟩
  intro a ha f hf reg
  have h := hm a f ha hf reg
  have e : topTurns a f * (2 * π * (R+1) / ε) = topTau a f * (R+1) / ε := by
    rw [topTurns]
    field_simp
    ring
  have hp : 0 ≤ topTau a f := by unfold topTau; positivity
  rw [abs_of_nonneg hp]
  rw [Outlier.Small,e,← mul_div_assoc,div_le_iff₀ he] at h
  exact h.trans (mul_le_of_le_one_left he.le (by linarith only [Chord.amp_small]))

theorem top_short {R : ℝ} (hR : 1 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
      (cutoff (index a.u) : ℝ) * (|topTau a f| * (R+1)) ≤ 1/24 :=
  top_short_any hR (by norm_num)

#print axioms top_short_any
#print axioms top_short
end OPAC038.Torus.Iterated.Fitted.Outside

