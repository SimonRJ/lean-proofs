import QuantRatePaddedTrace

/-! The power part of ExteriorProduct.action is split in the very same
branch as the central action. No exponentiation or argument choice. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

variable (w : Widths a f R) (U : Fields a R) (x : Circles a)

theorem linear_at (i : Index a) :
    ((fittedSource a f).size i:ℂ) * drift (w.geom U) x i (QuantLog.powerGradient f U i) =
      ∑ p, QuantLog.count a f p *
        (drift (w.geom U) x i (QuantLog.amp f U i p) / QuantLog.baseTrace f U p) := by
  let n := (a.fittedPlan.ks.get i:ℂ)
  let W := fun p : QuantLog.Labels a f => QuantLog.count a f p / QuantLog.baseTrace f U p / n
  have hn : n ≠ 0 := by unfold n; exact_mod_cast (fitted_size_pos a i).ne'
  have e : QuantLog.powerGradient f U i = fun y => ∑ p, W p * QuantLog.amp f U i p y := by
    funext y
    simp only [QuantLog.powerGradient]
    apply sum_congr rfl
    intro p _
    unfold W n QuantLog.amp QuantLog.count QuantLog.baseTrace FiniteSource.num
    rw [show (fittedSource a f).size i = a.fittedPlan.ks.get i from rfl]
    ring
  rw [e,drift_weighted (w.geom U) x i W _ (QuantLog.amp_cont w.one U i),mul_sum]
  apply sum_congr rfl
  intro p _
  change n * (QuantLog.count a f p / QuantLog.baseTrace f U p / n * _) = _
  rw [←mul_assoc,mul_div_cancel₀ _ hn]
  ring

theorem log_split (I : Finset (Index a)) :
    (∑ p, QuantLog.count a f p * Complex.log (traceAt w U x I p)) =
      QuantLog.baseline f U + firstVariation w U x I + fittedH w U x I := by
  unfold QuantLog.baseline firstVariation fittedH
  simp_rw [linear_at]
  rw [sum_comm (s:=I),←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [←mul_sum,←sum_div,QuantLog.remainder,traceAt]
  ring

theorem fittedH_empty : fittedH w U x ∅ = 0 := by
  simp only [fittedH,trace_empty,QuantLog.remainder,sub_self,zero_div,mul_zero,sum_const_zero]

variable {w x}

theorem powerLog_eq (s : Solution a f R) (w : Widths a f R) (x : Circles a) :
    ExteriorProduct.powerLog s w x =
      QuantLog.baseline f s.U + firstVariation w s.U x univ + fittedH w s.U x univ := by
  rw [← log_split]
  simp_rw [trace_all]
  rfl

#print axioms log_split
#print axioms powerLog_eq
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
