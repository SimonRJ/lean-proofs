import FittedConstruction

/- An arbitrary positive tolerance for the actual normalized traces. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference

theorem trace_cost_small {R ε : ℝ} (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ p, ∑ j, (fittedSource a f).traceCost R p j ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have np : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let L := (n:ℝ)*(R+1)+1
  have hL : 1 ≤ L := by unfold L; nlinarith
  obtain ⟨m,H⟩ := fitted_hierarchy L hL
  refine ⟨m,?_⟩
  intro a ha bd f hf reg p
  let s := fittedSource a f
  have h := H a ha bd f hf reg
  have b : (n:ℝ)*(∑ j, s.traceCost R p j) ≤ ∑ j, s.traceCost L p j := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j _
    let x := (s.frequency p:ℝ)*s.amplitude R j
    let y := (s.frequency p:ℝ)*s.amplitude L j
    have q : (n:ℝ)*x ≤ y := by
      unfold x y FiniteSource.amplitude
      rw [mul_left_comm,mul_left_comm (n:ℝ)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (show (n:ℝ)*(R+1) ≤ L+1 by unfold L; linarith)
          (abs_nonneg _)) (Nat.cast_nonneg _)
    have z := one_add_mul_le_pow (show (-2:ℝ) ≤ exp x-1 by linarith [exp_pos x]) n
    rw [add_sub_cancel,← Real.exp_nat_mul] at z
    have e : (n:ℝ)*(exp x - 1) ≤ exp y - 1 := by
      linarith only [z,Real.exp_le_exp.mpr q]
    rw [s.real_traceCost,s.real_traceCost,mul_left_comm (n:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_
      (div_nonneg (s.weight_nonneg p j) (s.aligned_nonneg p))
    change (n:ℝ)*(3*(exp x-1)) ≤ 3*(exp y-1)
    linarith only [e]
  apply le_of_mul_le_mul_left _ np
  exact (b.trans (h.trace p)).trans (by linarith only [(div_lt_iff₀ he).mp hn])

theorem trace_close {R ε : ℝ} (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ (u : Index a → Disk R), ‖u‖ ≤ 1/8 → ∀ p,
        ‖(fittedSource a f).P (laws a R) u p - 1‖ ≤ ε := by
  obtain ⟨m,h⟩ := trace_cost_small hR he
  refine ⟨m,?_⟩
  intro a ha bd f hf reg u bu p
  letI : ∀ i, IsProbabilityMeasure (laws a R i) := prob a hR
  exact ((fittedSource a f).trace_bound (laws a R) (support a hR) u bu p).trans (h a ha bd f hf reg p)

#print axioms trace_cost_small
#print axioms trace_close
end OPAC038.Torus.Iterated.Fitted.Outside

