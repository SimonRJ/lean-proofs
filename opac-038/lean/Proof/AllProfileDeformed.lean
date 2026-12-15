import AllProfileRadialPair
import AllProfileTrace

/-! The finite source is indexed only by positive multiplicities.
At zero multiplicity use the positive radial sum so that all
frequencies have a well-defined nonzero reference, at no cost. -/
noncomputable section
open Filter Real Finset Topology MeasureTheory
namespace OPAC038.AllScale
open Tilt.ExactDegree Coupled
variable {γ D ε : ℝ}

def deformed (n : ℕ) (t row : List ℕ) (f : ℕ → ℕ)
    (laws : Labels n t → Measure ℂ) (u : Labels n t → Disk D) (k : ℕ) : ℂ :=
  (radialSum n t k:ℂ) *
    if h : k ∈ active n f then (source n t row f).P laws u ⟨k,h⟩ else 1

theorem deformed_active (n : ℕ) (t row : List ℕ) (f : ℕ → ℕ)
    (laws : Labels n t → Measure ℂ) (u : Labels n t → Disk D) (k : ↥(active n f)) :
    deformed n t row f laws u k.val = ((source n t row f).aligned k : ℂ) *
      (source n t row f).P laws u k := by
  rw [deformed,dif_pos k.property,aligned_eq]

theorem deformed_trace (hg : 0 < γ) (hu : γ < 1) (hd : 0 ≤ D) :
    ∀ᶠ n in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ (row : List ℕ) (f : ℕ → ℕ), Profile n f → rejected n f = false →
      ∀ (laws : Labels n t → Measure ℂ) [∀ i, IsProbabilityMeasure (laws i)],
      (∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ D) →
      ∀ u : Labels n t → Disk D, ‖u‖ ≤ 1/8 → NearTrace γ n t (deformed n t row f laws u) := by
  have ep : 0 < tolerance γ := by unfold tolerance; linarith only [hu]
  have eu : tolerance γ < 1 := by unfold tolerance; linarith only [hg]
  filter_upwards [trace_small hg hu hd ep] with n h
  intro t p row f hf ok laws _ supp u bu k _ _
  have rp := radial_positive n t k
  rw [deformed,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  split
  next hk =>
    let x := (source n t row f).P laws u ⟨k,hk⟩
    have d : ‖x - 1‖ ≤ tolerance γ := h t p row f hf ok laws supp u bu ⟨k,hk⟩
    have b := abs_le.mp ((abs_norm_sub_norm_le x 1).trans d)
    rw [norm_one] at b
    have pos : 0 < ‖x‖ := by linarith only [eu,b.1]
    refine ⟨mul_pos rp pos,?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [b.2] : ‖x‖ ≤ 1+tolerance γ) rp.le
  next =>
    rw [norm_one,mul_one]
    exact ⟨rp,le_mul_of_one_le_left rp.le (by linarith only [ep])⟩

#print axioms deformed_active
#print axioms deformed_trace
end OPAC038.AllScale

