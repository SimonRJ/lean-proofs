import AllScaleSource
import AllScaleShort
import AllTypical

/-! No sampling or contour hypothesis is required to control every
normalized power trace for the exact Section 2 rows. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}

open Tilt.ExactDegree Coupled MeasureTheory

theorem hierarchy (hγ : 0 < γ) (h1 : γ < 1) {D : ℝ} (hd : 0 ≤ D) :
    ∀ᶠ n in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ (row : List ℕ) (f : ℕ → ℕ), Profile n f → rejected n f = false →
        (source n t row f).Hierarchy D := by
  filter_upwards [ready hγ h1,lemma_three.2 1 one_pos le_rfl,depth_order hγ h1,
    top_short hγ h1 hd,later_short hγ h1 D] with n h profile gap top rest
  intro t p row f hf ok
  have a : 0 < (source n t row f).size (source n t row f).top := by
    change 0 < N n
    unfold N
    positivity
  apply FiniteSource.hierarchy_of_rank (s:=source n t row f) (F:=CMT 4200 n)
    (W:=√(M n)) hd (by simp [source,depth]) a (fun _ => Nat.zero_le _) _ _ (size_bound h p row f)
  · intro j hj
    change Fin ((B n::t).length+1) at j
    cases j using Fin.cases with
    | zero => exact False.elim (hj rfl)
    | succ i =>
      change 0 < depth n _ (i.val+1)
      exact depth_pos h (by omega)
  · intro j _ i lt
    exact gap t p row f i j lt
  · intro j hj
    change Fin ((B n::t).length+1) at j
    cases j using Fin.cases with
    | zero => exact False.elim (hj rfl)
    | succ i =>
      rw [FiniteSource.amplitude,later_width,prev]
      exact rest t p i
  · intro u
    change (u.val:ℝ) ≤ _
    by_contra! bad
    have w := (mem_filter.mp u.property).2
    rw [(profile f hf ok).prefixBounds.cycles_absent _ bad] at w
    exact lt_irrefl _ w
  · exact top f hf ok

theorem normalized (hγ : 0 < γ) (h1 : γ < 1) {D : ℝ} (hd : 0 ≤ D) :
    ∀ᶠ n in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ (row : List ℕ) (f : ℕ → ℕ), Profile n f → rejected n f = false →
      ∀ (laws : Labels n t → Measure ℂ) [∀ i, IsProbabilityMeasure (laws i)],
      (∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ D) →
      ∀ u : Labels n t → Disk D, ‖u‖ ≤ 1/8 → ∀ k : ↥(active n f),
      ‖(source n t row f).P laws u k - 1‖ ≤ 1/2 := by
  filter_upwards [hierarchy hγ h1 hd] with n h
  intro t p row f hf ok laws _ supp u hu k
  exact (h t p row f hf ok).uniform laws supp u hu k

#print axioms hierarchy
#print axioms normalized
end OPAC038.AllScale
