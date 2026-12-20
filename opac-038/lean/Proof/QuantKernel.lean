import QuantTopSecant
import QuantCross
import QuantLater
import QuantPairFitted

/-! Complete secant estimate with the subtraction in the first block.
There is no analyticity premise on the two input fields. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

theorem numerical_kernel (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ u v : Index a → Disk R, ‖u‖ ≤ 1/8 → ‖v‖ ≤ 1/8 →
        ∀ i z, ‖z‖ ≤ 40*R → ∀ j y, ‖y‖ ≤ 40*R →
          ‖(fittedSource a f).secant (laws a R) u v i z j y‖ ≤ cellCap a i j := by
  obtain ⟨m₁,h₁⟩ := top_secant_power R (by linarith)
  obtain ⟨m₂,h₂⟩ := later_power_bound R hR
  obtain ⟨m₃,h₃⟩ := fitted_secant_power R hR
  obtain ⟨m₄,h₄⟩ := fitted_pair_bound R hR
  refine ⟨m₁+m₂+m₃+m₄,?_⟩
  intro b hm bd g hg reg u v hu hv i z hz j y hy
  let s := fittedSource b g
  let P := ∑ k, s.coeff (laws b R) u v k i z * s.A k j y
  let Q := s.pairKernel i j z y - s.pairKernel i j z 0
  let D := if i = j ∧ i = first b then z*y else 0
  have p : ‖P-D‖ ≤ if i = j then 1/16 else 1/(16*(blocks b:ℝ)) := by
    unfold P D
    by_cases h : i = j
    · subst j
      by_cases t : i = first b
      · subst i
        simp only [and_self,if_true]
        exact h₁ b (by omega) bd g hg reg u v hu hv z y hz hy
      · simp only [t,and_false,if_false,sub_zero,if_true]
        exact h₂ b (by omega) bd g hg reg u v hu hv i t z y hz hy
    · simp only [h,false_and,if_false,sub_zero]
      exact h₃ b (by omega) bd g hg reg u v hu hv i z hz j y hy h
  have q : ‖Q+D‖ ≤ if i = j then 1/32 else 1/(16*(blocks b:ℝ)) :=
    h₄ b (by omega) bd g hg reg i z hz j y hy
  change ‖P+Q‖ ≤ _
  rw [show P+Q = P-D+(Q+D) by ring]
  refine (norm_add_le _ _).trans ((add_le_add p q).trans ?_)
  rw [cellCap]
  split
  · linarith only [show 0 ≤ 1/(8*(blocks b:ℝ)) by positivity]
  · rw [zero_add,← add_div]
    exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)

#print axioms numerical_kernel
end OPAC038.Torus.Iterated.Fitted.Outside

