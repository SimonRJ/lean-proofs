import AllScaleHierarchy

/-! Vanishing relative error of normalized deformed traces.
A hierarchy estimate at a larger fixed radius bounds the smaller
one by Bernoulli's inequality, simultaneously for all frequencies. -/
noncomputable section
open Filter Real Finset Topology MeasureTheory
namespace OPAC038.AllScale
open Tilt.ExactDegree Coupled
variable {γ D ε : ℝ}

theorem trace_dilation {ι κ : Type} [Fintype ι] [LinearOrder ι]
    (s : FiniteSource ι κ) (k : κ) (m : ℕ) (D : ℝ) (j : ι) :
    (m:ℝ) * s.traceCost D k j ≤ s.traceCost ((m:ℝ)*(D+1)-1) k j := by
  let X := ‖Complex.I * (s.frequency k : ℂ) * (s.width j : ℂ)‖
  have q := one_add_mul_le_pow (show -2 ≤ exp (X*(D+1))-1 by
    linarith only [exp_pos (X*(D+1))]) m
  rw [show 1+(exp (X*(D+1))-1)=exp (X*(D+1)) by ring,← Real.exp_nat_mul] at q
  rw [FiniteSource.traceCost,FiniteSource.traceCost,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change (m:ℝ)*(3*(exp (X*(D+1))-1)) ≤ 3*(exp (X*((m:ℝ)*(D+1)-1+1))-1)
  rw [show X*((m:ℝ)*(D+1)-1+1)=(m:ℝ)*(X*(D+1)) by ring]
  linarith only [q]

theorem trace_small (hg : 0 < γ) (hu : γ < 1) (hd : 0 ≤ D) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : List ℕ, Chain γ n (N n+B n) t →
      ∀ (row : List ℕ) (f : ℕ → ℕ), Profile n f → rejected n f = false →
      ∀ (laws : Labels n t → Measure ℂ) [∀ i, IsProbabilityMeasure (laws i)],
      (∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ D) →
      ∀ u : Labels n t → Disk D, ‖u‖ ≤ 1/8 → ∀ k : ↥(active n f),
      ‖(source n t row f).P laws u k - 1‖ ≤ ε := by
  obtain ⟨m,y⟩ := exists_nat_gt (max 1 (1/ε))
  have mp : 1 ≤ (m:ℝ) := (le_max_left _ _).trans y.le
  have e : 1 ≤ (m:ℝ)*ε := (div_le_iff₀ he).mp ((le_max_right _ _).trans y.le)
  have r : 0 ≤ (m:ℝ)*(D+1)-1 := sub_nonneg.mpr
    (one_le_mul_of_one_le_of_one_le mp (by linarith only [hd]))
  filter_upwards [hierarchy hg hu r] with n h
  intro t p row f hf ok laws _ supp u bu k
  let s := source n t row f
  apply le_of_mul_le_mul_left _ (by linarith only [mp] : (0:ℝ) < m)
  refine (mul_le_mul_of_nonneg_left (s.trace_bound laws supp u bu k) (Nat.cast_nonneg m)).trans ?_
  rw [Finset.mul_sum]
  exact (sum_le_sum fun j _ => trace_dilation s k m D j).trans
    (((h t p row f hf ok).trace k).trans (by linarith only [e]))

#print axioms trace_small
end OPAC038.AllScale

