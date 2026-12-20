import QuantRateBilinear
import QuantRateBilinearOrder
import QuantRateBilinearCont

/- Exact pair part of the physical action. Both copies of the empirical
measure on a diagonal block contribute to its first variation. -/
noncomputable section
open MeasureTheory Finset
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Outside Outside.FittedReference

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem pair_action (hR : 10^6 ≤ R) (U : Fields a R)
    (d : (fittedSource a f).Domain (1000*R)) (z : Product a) :
    Formula.crossLog f U z + (∑ i, ∑ u, ∑ v, missingLogs f U (fun i => grid R i (z i)) i u v) =
      pairBase f U +
      (∑ i, ∑ j, (if i = j then 2 else 1 : ℂ) * (a.fittedPlan.ks.get j:ℂ) *
        drift R i (z i) (fun u => ∫ v, B f U i j (u,v) ∂laws a R j)) +
      pairSlices (wallSlice f U z) (crossSlice f U z) univ := by
  let base (i j : Index a) := (a.fittedPlan.ks.get i:ℂ)*(a.fittedPlan.ks.get j:ℂ)*
    (∫ u, ∫ v, B f U i j (u,v) ∂laws a R j ∂laws a R i)
  let lin (i j : Index a) := (a.fittedPlan.ks.get j:ℂ) *
    drift R i (z i) (fun u => ∫ v, B f U i j (u,v) ∂laws a R j)
  let slices (i j : Index a) := pairing R (B f U i j) i j (z i) (z j)
  have e (i j : Index a) :
      (∑ u, ∑ v, B f U i j (grid R i (z i) u,grid R j (z j) v)) =
        base i j + lin i j + lin j i + slices i j := by
    rw [grid_bilinear (by linarith : 1 ≤ R) (B_continuous hR U d i j)]
    have s : (fun v => ∫ u, B f U i j (u,v) ∂laws a R i) =
        (fun v => ∫ u, B f U j i (v,u) ∂laws a R i) := by
      funext v
      exact integral_congr_ae (Filter.Eventually.of_forall (fun u => B_symm f U i j u v))
    rw [s]
  rw [upper_action]
  simp_rw [e]
  rw [upper_add,upper_add,upper_add,add_assoc (upperSum base),upper_both lin]
  rw [show upperSum base = pairBase f U from rfl,
    show upperSum slices = _ from upper_slices f U z]
  congr 1
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [lin,mul_assoc]
  split_ifs <;> rfl

#print axioms pair_action
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
