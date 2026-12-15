import QuantRateRestoreCost

/-! Pointwise suppression with angular differences restored.
The threshold precedes the profile and all masks. It may depend on
the fixed multiplier for the far and severe count. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled ExteriorProduct
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R K : ℝ}
namespace PreparedColumn
variable (p : PreparedColumn a f R) (s : Solution a f R) (x : Circles a)

theorem remaining_restored (reg : Sweep.Regular (index a.u) a.M f)
    {E J : ℝ} (edges : p.lateEdges s.U x ≤ exp E)
    (jac : p.actualJac s.U x ≤ exp J * p.keptJac s.U x)
    (cost : p.adjustedCost s.U x + E + J ≤
      (10^9-8)*Iterated.price (a:=a) ((s.geometry p.safe.widths).deleted x) +
        p.liveReserve s.U x K) :
    exp (p.correction s.U x K) * p.adjustedFactors s x ≤
      exp ((10^9-8)*Iterated.price (a:=a) ((s.geometry p.safe.widths).deleted x)) *
        (p.paid s.U x * p.modifiedFactors s x) := by
  apply le_of_mul_le_mul_right _ (p.keptJac_pos s.U x)
  rw [mul_assoc,p.adjusted_kept,p.paid_modified]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (p.changed_restored x s reg edges jac cost) (p.commonFactors_nonneg s x)).trans_eq ?_) <;> ring

theorem suppression_restored (hf : Profile a.n f) (reg : Sweep.Regular (index a.u) a.M f)
    (hz : rawF a f (s.geometry p.safe.widths).D (rank_eq a) (pack a x) ≠ 0)
    (band : p.bandActual s.U x ≤
      exp (-(10^9)*Iterated.price (a:=a) ((s.geometry p.safe.widths).deleted x) +
        p.correction s.U x K + (p.residualCost s.U x - p.gain s.U x)/2) * p.bandReference s.U x)
    {E J : ℝ} (edges : p.lateEdges s.U x ≤ exp E)
    (jac : p.actualJac s.U x ≤ exp J * p.keptJac s.U x)
    (cost : p.adjustedCost s.U x + E + J ≤
      (10^9-8)*Iterated.price (a:=a) ((s.geometry p.safe.widths).deleted x) +
        p.liveReserve s.U x K) :
    let g := s.geometry p.safe.widths
    ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
      exp (-8*Iterated.price (a:=a) (g.deleted x)) * ‖modified s p.safe.widths x‖ := by
  intro g
  apply le_of_mul_le_mul_right _ (p.paid_pos s.U x hf reg hz)
  rw [p.density_paid s.U x hf reg]
  refine (mul_le_mul_of_nonneg_left band (p.outside_nonneg s.U x)).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (p.remaining_restored s x reg edges jac cost)
      (norm_nonneg (powerTerm s p.safe.widths x)))
    (exp_pos (-(10^9)*Iterated.price (a:=a) (g.deleted x))).le).trans_eq ?_)
  · rw [p.savedFactors_eq,Real.exp_add,Real.exp_add,adjustedFactors]
    unfold g
    ring
  · rw [p.modifiedFactors_eq]
    have e : ∀ u : ℝ, exp (-8*u) = exp (-(10^9)*u)*exp ((10^9-8)*u) := by
      intro u
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e]
    unfold g
    ring

end PreparedColumn

theorem raw_restored (R : ℝ) (hR : 10^15 ≤ R) {K : ℝ} (hK : 0 ≤ K) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → ∀ (p : PreparedColumn a f R) (s : Solution a f R),
      let g := s.geometry p.safe.widths
      ∀ᵐ x : Circles a, pack a x ∈ g.coreᶜ →
        rawF a f g.D (rank_eq a) (pack a x) ≠ 0 → ∀ E J : ℝ,
        p.lateEdges s.U x ≤ exp E → p.actualJac s.U x ≤ exp J * p.keptJac s.U x →
        p.adjustedCost s.U x + E + J ≤ (10^9-8)*Iterated.price (a:=a) (g.deleted x) +
          p.liveReserve s.U x K →
        ‖rawF a f g.D (rank_eq a) (pack a x)‖ ≤
          exp (-8*Iterated.price (a:=a) (g.deleted x)) * ‖modified s p.safe.widths x‖ := by
  obtain ⟨m,H⟩ := frame_high_actual_far R hR
  obtain ⟨n,G⟩ := PreparedColumn.frame_with_reserve hR hK
  refine ⟨m+n,?_⟩
  intro a am f hf reg p s g
  filter_upwards [g.ae_frameRegular] with x hx
  intro he hz E J edges jac cost
  exact p.suppression_restored s x hf reg hz (p.restored_band s.U x reg
    (H a (by omega) f hf reg p s.U x hx) (G a (by omega) f hf reg p s.U x he)) edges jac cost

#print axioms PreparedColumn.remaining_restored
#print axioms PreparedColumn.suppression_restored
#print axioms raw_restored
end OPAC038.Torus.Iterated.Fitted.Outside
