import QuantRaw
import QuantLogTopBound
import QuantLogMixed
import QuantLogLater
import QuantLogReflect

/-! Series on the constructed solution and the remaining non-trace comparison.
The top power series is stated with the actual field norm. To get the
required uniform rate, one still needs quantitative control of that norm. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

open Spin.Empirical Spin.QuantLog
open scoped ComplexConjugate

/-- The coefficient bounds use the true displacement on the top disk.
Here the first affine term has already been removed from the power log. -/
theorem central_power_series (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
      ∀ (p : PreparedColumn a f R) (s : Solution a f R),
      let H := fittedH f s.U
      let g := s.geometry p.safe.widths
      (∀ I, Continuous (H I)) ∧
      (∀ I z, H I (-z) = conj (H I z)) ∧
      (∀ z, active g.D R g.t z →
        Represented R (2*(40*R*step a.M + ‖s.U.u (first a)‖)^2)
          (first a) (first a) (z (first a)) (z (first a))
          (H {first a} (single (first a) (z (first a))) - H ∅ 0)) ∧
      (∀ i, i ≠ first a → ∀ x : Coord a i,
        Represented R (20000*(40*R+1)^2 * step a.M) i i x x (H {i} (single i x) - H ∅ 0)) ∧
      (∀ (z : Product a) (i j : Empirical.Block a) (I : Finset (Empirical.Block a)),
        i ≠ j → i ∉ I → j ∉ I →
        Represented R (step a.M^2 / (blocks a:ℝ)) i j (z i) (z j)
          (Rectangle.inc (masked H z) i (insert j I) - Rectangle.inc (masked H z) i I)) := by
  obtain ⟨m₀,H₀⟩ := top_uniform R hR
  obtain ⟨m₁,H₁⟩ := later_uniform R hR
  obtain ⟨m₂,H₂⟩ := mixed_uniform R hR
  have hr : 1 ≤ R := by linarith
  refine ⟨m₀+m₁+m₂,?_⟩
  intro a hm f hf reg p s H g
  have bd := Bands.sharp_rank a
  refine ⟨fittedH_cont hr s.U p,fittedH_reflects hr s.U s.symmetry p,?_,?_,?_⟩
  · intro z hz
    have sv := (step_small (Saddle.initial a.h) a.S.toSampling).1
    let C := ‖s.U.u (first a)‖ / step a.M
    have e : C * step a.M = ‖s.U.u (first a)‖ := div_mul_cancel₀ _ sv.ne'
    have val : ∀ x ∈ closedBall (0:ℂ) (4*R), ‖Coupled.ext (s.U.u (first a)) x‖ ≤ C * step a.M := by
      intro x hx
      rw [e]
      exact Coupled.ext_norm _ _
    have b := H₀ a (by omega) bd f hf reg s.U C val g.D g.t g.ht g.db z hz
    rw [show 2*(40*R+C)^2 * step a.M^2 = 2*(40*R*step a.M + ‖s.U.u (first a)‖)^2 by
      rw [mul_assoc 2,← mul_pow,add_mul,e]] at b
    exact b.represented hr
  · intro i hi x
    exact (H₁ a (by omega) bd f hf reg s.U i hi x).represented hr
  · intro z i j I ne hi hj
    exact (H₂ a (by omega) bd f hf reg s.U z i j I ne hi hj).represented hr

/-- The raw-to-modified bound has been reduced to a comparison without
trace products. This statement records the inputs still required. -/
theorem uniform_of_remaining {R C : ℝ} (hR : 10^15 ≤ R) (hc : 0 < C) (m : ℕ)
    (h : ∀ a : Sample, m ≤ a.M → Small a (chargeConstant C) →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ p : PreparedColumn a f R, ∀ s : Solution a f R,
          let w := p.safe.widths
          let g := s.geometry w
          ∃ j : Spin.AnalyticJet f g.D C R (topTurns a f) g.scales,
            j.pref = ExteriorProduct.pref a f ∧
            ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
              rawF a f g.D (rank_eq a) (pack a x) ≠ 0 → (∀ i, Function.Injective (x i)) →
              Saved.Expansion s w x (C * step a.M) (j.H ∅ 0) ∧ p.Remaining s x) :
    UniformContour := by
  obtain ⟨n,H⟩ := band_uniform R hR
  apply Saved.uniform_of_expansion (R:=R) (by linarith) hc (m+n)
  intro b hm sm _ y hy reg p s
  obtain ⟨j,hp,e⟩ := h b (by omega) sm y hy reg p s
  refine ⟨j,hp,?_⟩
  filter_upwards [e,H b (by omega) y hy reg p s.U] with x ex bx
  intro he hz hi
  obtain ⟨k,r⟩ := ex he hz hi
  exact ⟨k,p.raw_suppression s x hy reg hz (bx he) r⟩

#print axioms central_power_series
#print axioms uniform_of_remaining
end OPAC038.Torus.Iterated.Fitted.Outside

