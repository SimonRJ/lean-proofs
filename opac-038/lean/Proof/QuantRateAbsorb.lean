import QuantRateRestore
import QuantRateTogether
import QuantRateExteriorDriftSum
import QuantRateEdges
import QuantRateExteriorJac

/-! Combine the exterior charges after restoring the quiet angular
differences. The reference deficits on the live pairs are paid by the
severe-count reserve, while the later pair factors use one eighth of
the angular gain. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled ExteriorProduct
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R K : ℝ}

namespace PreparedColumn
variable (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a)

theorem liveGain_nonneg : 0 ≤ p.liveGain U x :=
  sum_nonneg (fun _ _ => Later.surplus_nonnegative _ _ _ _)

theorem absorb_costs
    (radial : p.radialChange U x / 2 +
      (∑ k ∈ (p.safe.widths.geom U).deleted x, p.radialShift U x k * driftPower a f k.1) ≤
        10^7*Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x))
    (drift : |p.heightCost U x + p.tangentCost U x -
      ∑ k ∈ (p.safe.widths.geom U).deleted x, p.radialShift U x k * driftPower a f k.1| ≤
        57*Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x))
    (saved : p.withinChange U x / 2 + (∑ e ∈ p.livePairs U x, p.savedTotal U x e) ≤
      10^6*Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x) +
        K*step a.M * √(a.M:ℝ) * p.liveCount U x)
    (quiet : ∑ e ∈ p.quietPairs U x, p.quietCost U x e ≤
      10^6*Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x)) :
    let price := Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x)
    p.adjustedCost U x + (10^6*price + p.liveGain U x/8) + 6*price ≤
      (10^9-8)*price + p.liveReserve U x K := by
  have hp : 0 ≤ Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  dsimp only [adjustedCost,liveReserve]
  linarith only [hp,p.liveGain_nonneg U x,radial,(abs_le.mp drift).2,saved,quiet]
end PreparedColumn

theorem suppression_of_costs (R : ℝ) (hR : 10^15 ≤ R) (cap : R ≤ Real.exp 100000)
    (radial : ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
      ∀ (p : PreparedColumn a f R) (s : Solution a f R) (x : Circles a),
        p.radialChange s.U x / 2 +
          (∑ k ∈ (p.safe.widths.geom s.U).deleted x, p.radialShift s.U x k * driftPower a f k.1) ≤
             10^7*Iterated.price (a:=a) ((p.safe.widths.geom s.U).deleted x))
    (saved : ∃ K : ℝ, 0 < K ∧ ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
      ∀ (p : PreparedColumn a f R) (s : Solution a f R) (x : Circles a),
        p.withinChange s.U x / 2 + (∑ e ∈ p.livePairs s.U x, p.savedTotal s.U x e) ≤
          10^6*Iterated.price (a:=a) ((p.safe.widths.geom s.U).deleted x) +
            K*step a.M * √(a.M:ℝ) * p.liveCount s.U x)
    (quiet : ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f →
      ∀ (p : PreparedColumn a f R) (U : Fields a R) (x : Circles a),
        ∑ e ∈ p.quietPairs U x, p.quietCost U x e ≤
          10^6*Iterated.price (a:=a) ((p.safe.widths.geom U).deleted x)) :
    UniformSuppression R := by
  obtain ⟨m₀,H₀⟩ := radial
  obtain ⟨K,hK,m₁,H₁⟩ := saved
  obtain ⟨m₂,H₂⟩ := quiet
  obtain ⟨m₃,H₃⟩ := drift_uniform
  obtain ⟨m₄,H₄⟩ := late_edges_uniform R (by linarith) cap
  obtain ⟨m₅,H₅⟩ := raw_restored R hR hK.le
  refine ⟨m₀+m₁+m₂+m₃+m₄+m₅,?_⟩
  intro a hm f hf reg p s
  unfold Solution.suppression
  dsimp only
  filter_upwards [H₅ a (by omega) f hf reg p s] with x hx
  intro he hz _
  exact hx he hz _ _ (H₄ a (by omega) f hf reg p s.U x) (p.exteriorJac_bound s.U x he)
    (p.absorb_costs s.U x (H₀ a (by omega) f hf reg p s x) (H₃ a (by omega) f hf reg p s.U x)
      (H₁ a (by omega) f hf reg p s x) (H₂ a (by omega) f hf reg p s.U x))

#print axioms PreparedColumn.absorb_costs
#print axioms suppression_of_costs
end OPAC038.Torus.Iterated.Fitted.Outside
