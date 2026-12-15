import QuantRatePaddedVariationBase
import QuantRateVariation

/-! Exact retained top trace and first variation. At a partial deletion,
the padded trace is the sum of the kept components, with no rescaling.
The sole linear term has a purely imaginary coefficient. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

namespace Geometry
variable (g : Geometry a) (x : Circles a)

theorem saved_split_sum (i : Index a) {m : ℕ}
    (h : m + removed (a:=a) (g.deleted x) i = a.fittedPlan.ks.get i)
    (y : Fin m → ℝ) (hy : ∀ j, g.scaledEntry x i
      ((splitLabels (a:=a) (g.deleted x) i h).symm (.inl j)) = y j) :
    ∑ j, g.savedEntry x i j = ((∑ j, y j : ℝ):ℂ) := by
  let e := (splitLabels (a:=a) (g.deleted x) i h).symm
  have keep (j : Fin m) : g.savedEntry x i (e (.inl j)) = (y j:ℂ) := by
    have n : e (.inl j) ∉ deletedIn a (g.deleted x) i :=
      fun b => splitLabels_kept (a:=a) (g.deleted x) i h j (mem_filter.mp b).2
    rw [savedEntry,if_neg n,hy]
  have gone (j : Fin (removed (a:=a) (g.deleted x) i)) : g.savedEntry x i (e (.inr j)) = 0 := by
    have n : e (.inr j) ∈ deletedIn a (g.deleted x) i :=
      mem_filter.mpr ⟨mem_univ _,splitLabels_gone (a:=a) (g.deleted x) i h j⟩
    rw [savedEntry,if_pos n]
  rw [← e.sum_comp (g.savedEntry x i),Fintype.sum_sum_type]
  simp only [keep,gone,sum_const_zero,add_zero,Complex.ofReal_sum]

theorem saved_top_trace : ∑ v, g.savedEntry x (first a) v = ((g.firstData x).trace:ℂ) := by
  unfold firstData
  dsimp only
  split
  · rename_i h
    have ht := g.top_present x h
    have hp : (x (first a),0) ∈ g.D.core (fun _ => 1) := by
      refine ⟨ht.1,ht.2,?_⟩
      intro b; simp
    have tr := g.D.core_trace hp
    have e (j : Fin (topDim a+1)) : g.savedEntry x (first a) (finCongr (dim_top a) j) =
        ((g.D.relative (x (first a)) j / g.t : ℝ):ℂ) := by
      rw [savedEntry,if_neg (ExteriorProduct.del_none g x (first a) h _)]
      rfl
    refine Eq.trans ((finCongr (dim_top a)).sum_comp (g.savedEntry x (first a))).symm ?_
    simp only [e,← Complex.ofReal_sum,← sum_div,tr,zero_div,RetainedTerm.full]
  · split
    · rename_i hz
      have e : 0 + removed (a:=a) (g.deleted x) (first a) = top a := by rw [zero_add,hz]
      simpa only [sum_const_zero] using g.saved_split_sum x (first a) e
        (fun _ : Fin 0 => (0:ℝ)) (fun j => Fin.elim0 j)
    · rename_i ne
      have hp := partial_top_valid g.D g.radii (pack a x) (J:=g.deleted x) rfl ne
      dsimp only at hp
      rw [dif_pos hp]
      let y := topVector g.D (splitTop (a:=a) (g.deleted x) hp.1) g.t (x (first a))
      exact g.saved_split_sum x (first a) hp.1 y (fun _ => rfl)

theorem saved_top_trace_real :
    ∑ v, (g.savedEntry x (first a) v).re = (g.firstData x).trace := by
  simpa only [Complex.re_sum,Complex.ofReal_re] using congrArg Complex.re (g.saved_top_trace x)

end Geometry

namespace Solution
variable (s : Solution a f R) (w : Widths a f R) (x : Circles a)

theorem padded_power_shift (i : Index a) :
    PaddedLog.drift (s.geometry w) x i (QuantLog.powerGradient f s.U i) =
    PaddedLog.drift (s.geometry w) x i (s.unshiftedPower i) := by
  have e (y z : ℂ) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
      QuantLog.powerGradient f s.U i y - QuantLog.powerGradient f s.U i z =
        s.unshiftedPower i y - s.unshiftedPower i z := by
    simp only [QuantLog.powerGradient,unshiftedPower,← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    have ne : QuantLog.gauge s p ≠ 0 := Complex.exp_ne_zero _
    have tr := QuantLog.shift_trace s w p
    unfold QuantLog.baseTrace at tr
    rw [tr,FiniteSource.num,FiniteSource.num,FiniteSource.num,FiniteSource.num,
      QuantLog.shift_amp s w p i hy,QuantLog.shift_amp s w p i hz]
    conv_lhs => rw [← sub_div,← div_div]
    conv_rhs => rw [← sub_div]
    congr 1
    rw [div_eq_iff ne]
    ring
  let c := QuantLog.powerGradient f s.U i 0 - s.unshiftedPower i 0
  have h : PaddedLog.drift (s.geometry w) x i (QuantLog.powerGradient f s.U i) =
      PaddedLog.drift (s.geometry w) x i (fun y => s.unshiftedPower i y + c) := by
    apply PaddedLog.drift_congr
    intro y hy
    unfold c
    linear_combination e y 0 hy (by rw [norm_zero];linarith only [w.one])
  rw [h,PaddedLog.drift_add _ _ _ (s.unshiftedPower_cont w.one i) continuousOn_const,
    PaddedLog.drift_const,add_zero]

theorem padded_variation_block (i : Index a) :
    PaddedLog.drift (s.geometry w) x i (QuantLog.powerGradient f s.U i) +
      PaddedLog.drift (s.geometry w) x i (s.nonPower i) =
      s.slope i * (∑ j, (s.geometry w).savedEntry x i j) := by
  have a : ContinuousOn (fun y => s.offset i + s.slope i*y) (closedBall (0:ℂ) R) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have e : PaddedLog.drift (s.geometry w) x i (s.nonPower i) =
      PaddedLog.drift (s.geometry w) x i (fun y => s.offset i + s.slope i*y - s.unshiftedPower i y) :=
    PaddedLog.drift_congr _ _ _ (fun y hy => s.nonPower_eq i y
      (by change ‖y‖ ≤ R at hy;linarith only [hy,w.one]))
  rw [s.padded_power_shift w x i,e,PaddedLog.drift_sub _ _ _ a (s.unshiftedPower_cont w.one i),
    PaddedLog.drift_affine]
  ring

theorem padded_variation :
    PaddedLog.firstVariation w s.U x univ +
      ∑ i, ((fittedSource a f).size i:ℂ) * PaddedLog.drift (s.geometry w) x i (s.nonPower i) =
    s.slope (first a) * (((N a:ℝ) * ((s.geometry w).firstData x).trace:ℝ):ℂ) := by
  rw [PaddedLog.firstVariation,← sum_add_distrib]
  rw [sum_eq_single (first a)]
  · rw [←mul_add,s.padded_variation_block w x,(s.geometry w).saved_top_trace x,
      Complex.ofReal_mul,Complex.ofReal_natCast,
      show (fittedSource a f).size (first a) = N a from rfl]
    ring
  · intro i _ hi
    rw [←mul_add,s.padded_variation_block w x,s.later i hi,zero_mul,mul_zero]
  · simp

theorem padded_variation_real :
    (PaddedLog.firstVariation w s.U x univ +
      ∑ i, ((fittedSource a f).size i:ℂ) * PaddedLog.drift (s.geometry w) x i (s.nonPower i)).re = 0 := by
  rw [s.padded_variation w x]
  simp [Complex.mul_re,s.pureSlope]

#print axioms Geometry.saved_top_trace
#print axioms padded_variation
#print axioms padded_variation_real
end Solution
end OPAC038.Torus.Iterated.Fitted.Outside
