import QuantRatePaddedBase
import QuantRateBilinearOrder

/- The same two-reference contrast on the actual saved lists.
No centering of the top list is required in this identity. -/
noncomputable section
open MeasureTheory Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Spin Coupled FittedReference Compact.Powers Compact.Slice
open Spin.QuantLog (B upperSum upper_split kernel_contrast kernel_swap)

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def wallSlice (w : Widths a f R) (U : Fields a R) (x : Circles a) (i : Index a) :=
  pairing (w.geom U) x (logDisk f U i) i i

def crossSlice (w : Widths a f R) (U : Fields a R) (x : Circles a) (i j : Index a) :=
  if i < j then pairing (w.geom U) x (rawInteraction f U i j) i j else 0

theorem pairing_saved (g : Geometry a) (x : Circles a)
    {K : ℂ × ℂ → ℂ} (hK : ContinuousOn K (QuantSeries.disk (4*g.L))) (i j : Index a) :
    pairing g x K i j = ∑ k, ∑ l,
      ((K (g.savedEntry x i k,g.savedEntry x j l) - ∫ u, K (u,g.savedEntry x j l) ∂laws a g.L i) -
        ((∫ v, K (g.savedEntry x i k,v) ∂laws a g.L j) -
          ∫ u, ∫ v, K (u,v) ∂laws a g.L j ∂laws a g.L i)) := by
  have hR : 1 ≤ g.L := by linarith only [g.large]
  unfold pairing QuantSeries.bilinear
  simp only [←law_eq g]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [kernel_contrast hR hK i j _ _ (clip_limit (by linarith) _)
    (clip_limit (by linarith) _)]
  simp_rw [clipped]

theorem saved_bilinear (g : Geometry a) (x : Circles a)
    {K : ℂ × ℂ → ℂ} (hK : ContinuousOn K (QuantSeries.disk (4*g.L))) (i j : Index a) :
    (∑ k, ∑ l, K (g.savedEntry x i k,g.savedEntry x j l)) =
      (a.fittedPlan.ks.get i:ℂ)*(a.fittedPlan.ks.get j:ℂ)*
        (∫ u, ∫ v, K (u,v) ∂laws a g.L j ∂laws a g.L i) +
      (a.fittedPlan.ks.get j:ℂ)*drift g x i (fun u => ∫ v, K (u,v) ∂laws a g.L j) +
      (a.fittedPlan.ks.get i:ℂ)*drift g x j (fun v => ∫ u, K (u,v) ∂laws a g.L i) +
      pairing g x K i j := by
  have hR : 1 ≤ g.L := by linarith only [g.large]
  rw [pairing_saved g x hK,drift,drift,←kernel_swap hR hK i j]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  ring

theorem upper_action (s : Solution a f R) (w : Widths a f R) (x : Circles a) :
    ExteriorProduct.crossLog s w x + (∑ i, ∑ u, ∑ v, s.pairLogs w x i u v) =
      upperSum (fun i j => ∑ u, ∑ v, B f s.U i j ((s.geometry w).savedEntry x i u,
        (s.geometry w).savedEntry x j v)) := by
  rw [upper_split,add_comm]
  congr 1
  · simp only [B,if_true,logDisk,Solution.pairLogs,missingLogs]
  · unfold ExteriorProduct.crossLog
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : i < j
    · simp only [B,if_neg h.ne,if_pos h,rawInteraction,FiniteSource.oriented]
    · simp only [if_neg h,sum_const_zero]

theorem upper_slices (w : Widths a f R) (U : Fields a R) (x : Circles a) :
    upperSum (fun i j => pairing (w.geom U) x (B f U i j) i j) =
      pairSlices (wallSlice w U x) (crossSlice w U x) univ := by
  rw [upper_split,pairSlices]
  congr 1
  · simp only [B,if_true,wallSlice]
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : i < j
    · simp only [crossSlice,B,if_pos h,if_neg h.ne]
    · simp only [crossSlice,if_neg h]

#print axioms saved_bilinear
#print axioms upper_slices
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
