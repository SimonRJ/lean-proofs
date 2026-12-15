import QuantRateGrid

/-! Weyl factors and the scalar part of the Jacobian on a full grid.
The equal-coordinate case is included before the active-set restriction. -/
noncomputable section
open MeasureTheory Finset
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift QuantSeries Empirical Stage.Volume Stage.ClippedProduct Compact.Powers Compact.Slice
open Outside (Geometry Index PreparedColumn Fields fittedNode fittedSource missingLogs Widths)
open Outside.ExteriorProduct
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

private theorem diagonal_block {n : ℕ} (τ : ℂ) (V d : Fin n → ℂ) :
    (∏ i, ∏ j, if i=j then (1:ℂ) else 1 - V i / V j) * (∏ i, (1+d i)) =
      ∏ i, ∏ j, raw τ ∅ V d i j := by
  let A := fun i j => if i=j then (1+d i) else 1 - V i / V j
  have b : (∏ i, ∏ j, if i=j then (1:ℂ) else 1 - V i / V j) * (∏ i, (1+d i)) =
      ∏ i, ∏ j, A i j := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    have e : 1+d i = (∏ j, if i=j then (1+d i) else 1) := by simp
    rw [e,← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by by_cases h : i=j <;> simp [A,h]
  rw [b,←upper_prod]
  refine prod_congr rfl (fun i _ => prod_congr rfl (fun j _ => ?_))
  rcases lt_trichotomy i j with h|rfl|h
  · simp [upper,raw,A,h,h.ne,h.ne.symm]
  · simp [upper,raw,A]
  · simp [upper,raw,not_lt.mpr h.le,ne_of_gt h]

theorem list_wall (w : Widths a f R) (U : Fields a R)
    (X : (i : Index a) → Fin (a.fittedPlan.ks.get i) → ℂ)
    (b : ∀ i u, ‖X i u‖ ≤ R) (re : ∀ i u, ((X i u).re:ℂ) = X i u) :
    let V := fun i u => fittedNode f U i (X i u)
    (∏ i, ∏ u, ∏ v, if u=v then (1:ℂ) else 1 - V i u / V i v) *
      (∏ i, ∏ u, (1 + deriv (Coupled.ext (U.u i)) (X i u))) =
        scale a f * (∏ i, (deltaSq ∅ (fun u => (X i u).re):ℂ)) *
          Complex.exp (∑ i, ∑ u, ∑ v, missingLogs f U X i u v) := by
  intro V
  rw [scale,Complex.exp_sum,←prod_mul_distrib,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [diagonal_block ((fittedSource a f).width i)]
  let L := missingLogs f U X i
  have e : Complex.exp (∑ u, ∑ v, L u v) = ∏ u, ∏ v, used ∅ L u v := by
    simp [Complex.exp_sum,used]
  rw [e]
  apply block
  · intro u _
    exact Outside.missingLog_diagonal w U i (b i u)
  · intro u v _ _ _
    simp only [re]
    exact Outside.missingLog_pair_ordered w U i (b i u) (b i v)

theorem central_wall (p : PreparedColumn a f R) (U : Fields a R) (z : Product a)
    (hz : active (p.safe.widths.geom U).D R (Outside.topTurns a f) z) :
    let V := fun i u => fittedNode f U i (grid R i (z i) u)
    (∏ i, ∏ u, ∏ v, if u=v then (1:ℂ) else 1 - V i u / V i v) *
      (∏ i, ∏ u, (1 + deriv (Coupled.ext (U.u i)) (grid R i (z i) u))) =
        scale a f * (vand a z:ℂ) *
          Complex.exp (∑ i, ∑ u, ∑ v, missingLogs f U (fun i => grid R i (z i)) i u v) := by
  rw [vand_grid (p.safe.widths.geom U) hz]
  exact list_wall p.safe.widths U (fun i => grid R i (z i))
    (fun i => grid_bound p.safe.widths.one i (z i)) (fun i => grid_re R i (z i))

#print axioms list_wall
#print axioms central_wall
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
