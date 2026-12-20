import QuantRateMask
import QuantRateReflect

/-! The one-block restrictions of the combined mask are continuous.
Reflection is established on every finite mask by reflecting the two
independent measures and using the reflected finite-source gradient. -/
noncomputable section
open MeasureTheory Finset Metric
open scoped ComplexConjugate
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Spin.Empirical Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ} {base : ℂ}

theorem centred_cont (hR : 10^6 ≤ R) (U : Fields a R) (base : ℂ)
    (prep : PreparedColumn a f R) (d : (fittedSource a f).Domain (1000*R)) (i : Index a) :
    Continuous (centredH f U base {i}) := by
  have hp := QuantLog.fittedH_cont (by linarith) U prep {i}
  have hw := logDisk_cont hR U i d
  unfold centredH
  simp only [pairSlices,sum_singleton,crossSlice,lt_self_iff_false,if_false,add_zero]
  exact (continuous_const.add hp).add (hw.comp (continuous_apply i))

theorem centred_reflects (hR : 10^6 ≤ R) (U : Fields a R) (sym : Reality.Symmetric U.u)
    (prep : PreparedColumn a f R) (hbase : base = conj base)
    (I : Finset (Index a)) (z : Product a) :
    centredH f U base I (-z) = conj (centredH f U base I z) := by
  have hw (i : Index a) : wallSlice f U (-z) i = conj (wallSlice f U z i) :=
    logDisk_reflects hR U sym prep.safe.branch i (z i)
  have hc (i j : Index a) : crossSlice f U (-z) i j = conj (crossSlice f U z i j) := by
    by_cases lt : i < j
    · rw [crossSlice,crossSlice,if_pos lt,if_pos lt]
      exact rawInteraction_reflects hR U sym prep.safe.branch i j lt.ne (z i) (z j)
    simp only [crossSlice,if_neg lt,map_zero]
  have hp := QuantLog.fittedH_reflects (by linarith) U sym prep I z
  simp only [centredH,pairSlices,map_add,map_sum,← hbase,hp,hw,hc]

#print axioms centred_cont
#print axioms centred_reflects
end OPAC038.Torus.Iterated.Fitted.Outside
