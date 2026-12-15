import AllProfileSection

/-! The width bounds needed to pay for every interblock pair,
including an earlier node in the top block. -/
noncomputable section
open Filter Real Finset Topology MeasureTheory
namespace OPAC038.AllScale
open Tilt.ExactDegree Tilt.Arc Tilt.Comparison Tilt.Sweep
open Coupled Reduction WindowLaw Tilt.Layout
variable {γ D : ℝ} {e : ℕ → List ℕ}

theorem edge_amplitudes (hg : 0 < γ) (hu : γ < 1) (hd : 0 ≤ D) :
    ∀ᶠ n in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ (row : List ℕ) f, Profile n f → rejected n f = false →
      ∀ i : Fin (B n :: t).length, ∀ j : Labels n t, j < i.succ →
      let s := source n t row f
      s.amplitude D i.succ ≤ s.depth i.succ / 4 ∧
        s.depth j + s.amplitude D j ≤ tolerance γ * s.depth i.succ / 4 := by
  have ep : 0 < tolerance γ := by unfold tolerance;linarith only [hu]
  filter_upwards [hierarchy hg hu hd,depth_gap hg hu (8/tolerance γ) 0,
    top_gap hg hu (by positivity : 0 < 1/tolerance γ) 0,top_width hg hu]
    with n h gap top w
  intro t p row f hf ok i j lt s
  have z := h t p row f hf ok
  have widthEstimate : s.amplitude D i.succ ≤ s.depth i.succ / 4 :=
    z.widths _ (show i.succ ≠ s.top from Fin.succ_ne_zero i)
  refine ⟨widthEstimate,?_⟩
  by_cases e : j = s.top
  · rw [e,z.topZero,zero_add]
    have k := top f hf ok t p i
    rw [pow_zero,mul_one,one_div,inv_mul_le_iff₀ ep] at k
    have m : |topTau n f| ≤ tolerance γ * |later n t i| := by
      rw [abs_of_pos (w f hf ok).1]
      exact k.trans (mul_le_mul_of_nonneg_left (le_abs_self _) ep.le)
    change |topTau n f| * (D+1) ≤ _
    have l : |later n t i| * (D+1) ≤ s.depth i.succ / 4 := by
      rw [← later_width n t row f i]
      exact widthEstimate
    linarith only [mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ D+1),
      mul_le_mul_of_nonneg_left l ep.le]
  have jz : 1 ≤ j.val := by
    by_contra! q
    exact e (Fin.ext (show j.val = 0 by omega))
  have a := gap t p j.val (i.val+1) jz lt
  rw [pow_zero,mul_one,div_mul_eq_mul_div,div_le_iff₀ ep] at a
  change 8 * s.depth j ≤ s.depth i.succ * tolerance γ at a
  linarith only [a,z.widths j e,z.depth j e]

#print axioms edge_amplitudes
end OPAC038.AllScale

