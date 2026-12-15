import QuantRateBilinearBase
import QuantRateReflectKernel

noncomputable section
open MeasureTheory Finset
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
open Shift Empirical QuantSeries Outside Outside.FittedReference

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem B_continuous (hR : 10^6 ≤ R) (U : Fields a R)
    (d : (fittedSource a f).Domain (1000*R)) (i j : Index a) :
    ContinuousOn (B f U i j) (QuantSeries.disk (4*R)) := by
  unfold B
  split
  · exact logDisk_continuousOn hR U i d
  · exact rawInteraction_continuousOn hR U i j (by assumption) d

theorem B_symm (f : ℕ → ℕ) (U : Fields a R) (i j : Index a) (x y : ℂ) :
    B f U i j (x,y) = B f U j i (y,x) := by
  by_cases h : i = j
  · subst j
    simp only [B,if_true]
    exact logDisk_symm f U i x y
  · simp only [B,if_neg h,if_neg (Ne.symm h)]
    exact rawInteraction_symm f U i j h x y

#print axioms B_continuous
#print axioms B_symm
end OPAC038.Torus.Iterated.Fitted.Spin.QuantLog
