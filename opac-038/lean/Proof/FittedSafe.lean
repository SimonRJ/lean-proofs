import FittedPowers
import TransportBranches
import FittedReference

/-! Uniform logarithm branches and reference bounds for the actual
fitted finite source. No contour estimates are premises of fitted_safe. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled Coupled.Reality FittedReference

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem fitted_branches (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        (fittedSource a f).Branches R := by
  have hr : 1 ≤ R := by linarith
  obtain ⟨m₀,H₀⟩ := widths_uniform (100*R) (by linarith)
  obtain ⟨m₁,H₁⟩ := fitted_hierarchy (100*R) (by linarith)
  refine ⟨max m₀ m₁,?_⟩
  intro b hm bd p hp reg
  obtain ⟨h,k⟩ := max_le_iff.mp hm
  have w := H₀ b h bd p hp reg
  have g := H₁ b k bd p hp reg
  refine FiniteSource.branches_of_widths hr (first_le b) w.rad_pos w.rad_le ?_ ?_ ?_
    (depth_order b p)
  · change (2*π*topTurns b p)*(16*R+1) ≤ 1/100
    have ht := w.ht
    have hn : 0 ≤ topTurns b p * (16*R+1) := by
      have : 0 < R := by linarith
      positivity
    linarith only [w.small,mul_le_mul_of_nonneg_left hr ht.le,
      mul_le_mul_of_nonneg_right Real.pi_le_four hn]
  · intro i hi
    have hw := g.widths i hi
    unfold FiniteSource.amplitude at hw
    have wn := w.rad_pos.trans_le (w.rad_le i)
    rw [abs_of_pos wn] at hw
    linarith only [hw, mul_le_mul_of_nonneg_left hr wn.le,wn]
  · intro i hi
    change Fin (b.tail.length+1) at i
    induction i using Fin.cases with
    | zero => exact False.elim (hi rfl)
    | succ i =>
      rw [depth_later]
      exact (laterDepth_bounds b i).2

structure Safe (a : Sample) (f : ℕ → ℕ) (R : ℝ) : Prop where
  widths : Widths a f R
  hierarchy : (fittedSource a f).Hierarchy R
  branch : (fittedSource a f).Branches R
  wideBranch : (fittedSource a f).Branches (4*R)

theorem fitted_safe (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f → Safe a f R := by
  obtain ⟨m₀,H₀⟩ := widths_uniform R hR
  obtain ⟨m₁,H₁⟩ := fitted_hierarchy R (by linarith)
  obtain ⟨m₂,H₂⟩ := fitted_branches R hR
  obtain ⟨m₃,H₃⟩ := fitted_branches (4*R) (by linarith)
  refine ⟨m₀+m₁+m₂+m₃,?_⟩
  intro b h bd p hp reg
  exact ⟨H₀ b (by omega) bd p hp reg,H₁ b (by omega) bd p hp reg,
    H₂ b (by omega) bd p hp reg,H₃ b (by omega) bd p hp reg⟩

variable (h : Safe a f R)
include h in
theorem Safe.trace (u : Index a → Disk R) (bu : ‖u‖ ≤ 1/8)
    (k : ↥(powers a f)) :
    ‖(fittedSource a f).P (laws a R) u k - 1‖ ≤ 1/2 ∧
    1/2 ≤ ((fittedSource a f).P (laws a R) u k).re ∧
    (fittedSource a f).P (laws a R) u k ∈ Complex.slitPlane := by
  letI : ∀ i, IsProbabilityMeasure (laws a R i) := prob a h.widths.one
  exact ⟨h.hierarchy.uniform _ (support a h.widths.one) _ bu k,
    h.hierarchy.re_lower _ (support a h.widths.one) _ bu k,
    h.hierarchy.slit _ (support a h.widths.one) _ bu k⟩

include h in
theorem Safe.gradient_reflects :
    Reflects ((fittedSource a f).gradient (laws a R) : Gradient (Index a) R) := by
  letI : ∀ i, IsProbabilityMeasure (laws a R i) := prob a h.widths.one
  exact FiniteSource.gradient_reflects h.branch h.widths.one (support a h.widths.one)
    (symm a h.widths.one)

#print axioms fitted_branches
#print axioms fitted_safe
#print axioms Safe.trace
#print axioms Safe.gradient_reflects
end OPAC038.Torus.Iterated.Fitted.Outside

