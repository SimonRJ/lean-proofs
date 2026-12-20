import QuantRateBilinearSaved
import QuantRateBilinearCont

/- Padded pair action with both independent occurrences of the saved
wall law, including any nonzero trace of the top list. -/
noncomputable section
open MeasureTheory Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Spin FittedReference
open Spin.QuantLog (B B_continuous B_symm pairBase upperSum upper_add upper_both)

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem pair_action (hR : 10^6 ≤ R) (s : Solution a f R) (w : Widths a f R)
    (d : (fittedSource a f).Domain (1000*R)) (x : Circles a) :
    ExteriorProduct.crossLog s w x + (∑ i, ∑ u, ∑ v, s.pairLogs w x i u v) =
      pairBase f s.U +
      (∑ i, ∑ j, (if i = j then 2 else 1 : ℂ) * (a.fittedPlan.ks.get j:ℂ) *
        drift (s.geometry w) x i (fun u => ∫ v, B f s.U i j (u,v) ∂laws a R j)) +
      pairSlices (wallSlice w s.U x) (crossSlice w s.U x) univ := by
  let base (i j : Index a) := (a.fittedPlan.ks.get i:ℂ)*(a.fittedPlan.ks.get j:ℂ)*
    (∫ u, ∫ v, B f s.U i j (u,v) ∂laws a R j ∂laws a R i)
  let lin (i j : Index a) := (a.fittedPlan.ks.get j:ℂ) *
    drift (s.geometry w) x i (fun u => ∫ v, B f s.U i j (u,v) ∂laws a R j)
  let slices (i j : Index a) := pairing (s.geometry w) x (B f s.U i j) i j
  have e (i j : Index a) :
      (∑ u, ∑ v, B f s.U i j ((s.geometry w).savedEntry x i u,(s.geometry w).savedEntry x j v)) =
        base i j + lin i j + lin j i + slices i j := by
    rw [saved_bilinear (s.geometry w) x (B_continuous hR s.U d i j)]
    have sym : (fun v => ∫ u, B f s.U i j (u,v) ∂laws a (s.geometry w).L i) =
        (fun v => ∫ u, B f s.U j i (v,u) ∂laws a (s.geometry w).L i) := by
      funext v
      exact integral_congr_ae (Filter.Eventually.of_forall (fun u => B_symm f s.U i j u v))
    rw [sym, show (s.geometry w).L = R from rfl]
  rw [upper_action]
  simp_rw [e]
  rw [upper_add,upper_add,upper_add,add_assoc (upperSum base),upper_both lin]
  rw [show upperSum base = pairBase f s.U from rfl,
    show upperSum slices = _ from upper_slices w s.U x]
  congr 1
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [lin,mul_assoc]
  split_ifs <;> rfl

#print axioms pair_action
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
