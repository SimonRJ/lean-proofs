import QuantRatePaddedPower
import QuantRatePaddedVariation

/-! The padded top trace need not vanish. Subtract its square by adding
a single explicit rank-one term before integrating the finite family of
separable kernels. This also applies when the entire block disappears. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem trace_drift (g : Geometry a) (x : Circles a) :
    drift g x (first a) id = ((g.firstData x).trace:ℂ) := by
  have hr : 1 ≤ g.L := by linarith only [g.large]
  unfold drift laws
  change (∑ v, g.savedEntry x (first a) v) -
    _ * (∫ z, z ∂FittedReference.reference _ g.L) = _
  rw [mean_zero _ hr,mul_zero,sub_zero,g.saved_top_trace]

theorem pairing_correct (g : Geometry a) (x : Circles a) {κ : Type} [Fintype κ]
    (c : κ → ℂ) (F : κ → ℂ → ℂ)
    (hf : ∀ k, ContinuousOn (F k) (closedBall 0 g.L)) :
    pairing g x (fun z => QuantLog.separated c F F z - z.1*z.2/2) (first a) (first a) =
      pairing g x (QuantLog.separated c F F) (first a) (first a) - ((g.Gsq x/2:ℝ):ℂ) := by
  let C : κ ⊕ Unit → ℂ := Sum.elim c (fun _ => -1/2)
  let G : κ ⊕ Unit → ℂ → ℂ := Sum.elim F (fun _ => id)
  have hc : ∀ k, ContinuousOn (G k) (closedBall 0 g.L) := by
    rintro (k|k)
    · exact hf k
    · exact continuousOn_id
  have e : (fun z : ℂ × ℂ => QuantLog.separated c F F z - z.1*z.2/2) =
      QuantLog.separated C G G := by
    funext z
    simp only [QuantLog.separated,Fintype.sum_sum_type,Fintype.sum_unique,
      G,C,Sum.elim_inl,Sum.elim_inr,id_eq]
    ring
  rw [e,pairing_separated _ _ _ _ C G G hc hc,pairing_separated _ _ _ _ c F F hf hf,
    Fintype.sum_sum_type]
  simp only [Fintype.sum_unique,C,G,Sum.elim_inl,Sum.elim_inr,trace_drift,Geometry.Gsq,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_pow]
  ring

variable (w : Widths a f R) (U : Fields a R) (x : Circles a)

theorem top_pairing (p : PreparedColumn a f R) :
    fittedH w U x {first a} - fittedH w U x ∅ - (((w.geom U).Gsq x/2:ℝ):ℂ) =
      pairing (w.geom U) x (topKernel w U x) (first a) (first a) := by
  rw [diag_pairing w U x p]
  exact (pairing_correct (w.geom U) x _ _ (QuantLog.amp_cont w.one U (first a))).symm

theorem top_paired (p : PreparedColumn a f R) {K : ℝ}
    (b : ∀ z ∈ QuantSeries.disk (4*R), ‖topKernel w U x z‖ ≤ 4*K) :
    Saved.paired (w.geom U) x K (first a) (first a)
      (fittedH w U x {first a} - fittedH w U x ∅ - (((w.geom U).Gsq x/2:ℝ):ℂ)) :=
  ⟨topKernel w U x,⟨topKernel_analytic w U x,b⟩,top_pairing w U x p⟩

#print axioms trace_drift
#print axioms pairing_correct
#print axioms top_paired
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
