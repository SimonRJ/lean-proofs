import QuantRateNodesValue
import QuantRateGrid

/-! The exact zero-angle physical list and its full Jacobian, with
derivatives ordered on the same fitted labels as the trace powers. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Clipped
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem product_by_labels (a : Sample) (F : NameAt a → ℂ) :
    (∏ i, F (topKey a i)) * (∏ k, F (lateKey a k)) = ∏ i, ∏ v, F ⟨i,v⟩ := by
  have h := Equiv.prod_comp (allLabels a) F
  rw [Fintype.prod_sum_type,Fintype.prod_sigma] at h
  exact h

namespace Widths
open Spin.QuantLog
variable (w : Widths a f R) (U : Fields a R) (z : Product a)
    (hz : active (w.geom U).D R (topTurns a f) z)
include hz

theorem centralNode (k : Fin (WindowLaw.rank a.row)) :
    let C := (w.geom U).D.contour (rank_eq a)
    let A := w.centralArg U z
    Damping.node (C.radius A) (C.angle A) k =
      let q := physicalLabel a k
      fittedNode f U q.1 (grid R q.1 (z q.1) q.2) := by
  intro C A
  by_cases h : k.val < topDim a + 1
  · let l : Fin (topDim a+1) := ⟨k.val,h⟩
    have hk : k = Spin.left (rank_eq a) l := rfl
    rw [hk,physicalLabel_left]
    exact (w.central_value_first U z hz l).trans
      (congrArg (fittedNode f U (first a)) (grid_first (w.geom U) hz l).symm)
  · let l : Fin (tail a) := ⟨k.val - (topDim a+1),by have := rank_eq a; omega⟩
    have hk : k = Spin.right (rank_eq a) l := Fin.ext (Nat.add_sub_of_le (le_of_not_gt h)).symm
    rw [hk,physicalLabel_right]
    refine (w.central_value_later U z hz l).trans ?_
    rw [active_tail_coord]
    exact congrArg (fittedNode f U (byBlock a l).1.succ)
      (grid_later (w.geom U) hz _ (byBlock a l).2).symm

theorem centralJac :
    let C := (w.geom U).D.contour (rank_eq a)
    let A := w.centralArg U z
    C.jac A = (∏ i : Index a, ∏ u : Fin (a.fittedPlan.ks.get i),
        (1 + deriv (Coupled.ext (U.u i)) (grid R i (z i) u))) *
      Empirical.jac (topDerivs U z) := by
  intro C A
  let F := fun q : NameAt a =>
    1 + deriv (Coupled.ext (U.u q.1)) (grid R q.1 (z q.1) q.2)
  have t (k : Fin (topDim a+1)) : (1 + topDerivs U z k) = F (topKey a k) :=
    congrArg (fun x => 1 + deriv (Coupled.ext (U.u (first a))) x)
      (grid_first (w.geom U) hz k).symm
  have b (k : Fin (tail a)) : (1 + laterDerivs U z k) = F (lateKey a k) := by
    rw [laterDerivs,active_tail_coord]
    exact congrArg (fun x => 1 + deriv (Coupled.ext (U.u (byBlock a k).1.succ)) x)
      (grid_later (w.geom U) hz _ (byBlock a k).2).symm
  refine (w.central_jac_split U z hz).trans ?_
  simp_rw [t,b]
  rw [product_by_labels]

#print axioms centralNode
#print axioms centralJac
end Widths
end OPAC038.Torus.Iterated.Fitted.Outside
