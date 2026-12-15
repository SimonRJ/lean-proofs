import QuantRatePaddedSum
import QuantRatePaddedTop
import QuantRatePaddedTopPair

/-! Uniform decomposition of the fitted exterior logarithm into
the genuine trace square, bounded singleton terms and a bounded
mixed remainder. The threshold precedes every sample, every regular
profile, every admissible solution and every exterior list. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

theorem slices_uniform (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (s : Solution a f R) (w : Widths a f R) (x : Circles a),
        let g := s.geometry w
        ∃ (P : Index a → ℂ) (E : ℂ),
          (∀ i, ‖P i‖ ≤ C*step a.M*(g.records x i).fluct) ∧
          ‖E‖ ≤ C*step a.M*g.fluctTotal x ∧
          fittedH w s.U x univ + pairSlices (wallSlice w s.U x) (crossSlice w s.U x) univ =
            ((g.Gsq x/2:ℝ):ℂ) + (∑ i, P i) + E := by
  obtain ⟨T,hT,k,A⟩ := topKernel_uniform R hR
  obtain ⟨C,hC,m,H⟩ := slices_of_top R T hR hT
  obtain ⟨n,G⟩ := prepared_uniform R hR
  refine ⟨C,hC,k+m+n,?_⟩
  intro a am f hf reg s w x
  have bd := Bands.sharp_rank a
  have p := G a (by omega) bd f hf reg
  refine H a (by omega) f hf reg s w x (top_paired w s.U x p ?_)
  intro z hz
  exact (A a (by omega) bd f hf reg w s x z hz).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

#print axioms slices_uniform
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
