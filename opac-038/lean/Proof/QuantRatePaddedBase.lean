import QuantLogIdentity
import QuantSavedBound

/-! Full padded lists may have a nonzero top trace. Their empirical
contrast is evaluated at the actual saved nodes before masking. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

def drift (g : Geometry a) (x : Circles a) (i : Index a) (F : ℂ → ℂ) : ℂ :=
  (∑ v, F (g.savedEntry x i v)) - (a.fittedPlan.ks.get i:ℂ) * ∫ y, F y ∂laws a g.L i

def pairing (g : Geometry a) (x : Circles a) (F : ℂ × ℂ → ℂ) (i j : Index a) :=
  QuantSeries.bilinear g.L F (Saved.list g x i) (Saved.list g x j)

def traceAt (w : Widths a f R) (U : Fields a R) (x : Circles a)
    (I : Finset (Index a)) (p : QuantLog.Labels a f) :=
  QuantLog.baseTrace f U p + ∑ i ∈ I, drift (w.geom U) x i (QuantLog.amp f U i p)

def fittedH (w : Widths a f R) (U : Fields a R) (x : Circles a) (I : Finset (Index a)) : ℂ :=
  ∑ p, QuantLog.count a f p * QuantLog.remainder (QuantLog.baseTrace f U p) (traceAt w U x I p)

def firstVariation (w : Widths a f R) (U : Fields a R) (x : Circles a)
    (I : Finset (Index a)) : ℂ :=
  ∑ i ∈ I, ((fittedSource a f).size i:ℂ) * drift (w.geom U) x i (QuantLog.powerGradient f U i)

variable (g : Geometry a) (x : Circles a)

theorem size_pos (i : Index a) : 1 ≤ a.fittedPlan.ks.get i := fitted_size_pos a i

theorem clipped (i : Index a) (v : Fin (a.fittedPlan.ks.get i)) :
    (Compact.Powers.clip g.L (Saved.list g x i v) : ℂ) = g.savedEntry x i v := by
  have h := abs_le.mp ((Complex.abs_re_le_norm _).trans (g.saved_bound x i v))
  rw [Saved.list,Compact.Powers.clip,min_eq_right h.2,max_eq_right h.1]
  unfold Geometry.savedEntry
  split <;> simp

theorem law_eq (i : Index a) :
    laws a g.L i = FittedReference.reference (a.fittedPlan.ks.get i) g.L := by
  rw [laws,width_eq]

theorem drift_delta (i : Index a) {F : ℂ → ℂ}
    (hc : ContinuousOn F (closedBall 0 g.L)) :
    drift g x i F = ∑ k, ∫ y, QuantLog.delta (Saved.list g x i) g.L F k y
      ∂FittedReference.reference (a.fittedPlan.ks.get i) g.L := by
  have h : 1 ≤ g.L := by linarith only [g.large]
  simp_rw [fun k => (QuantLog.ref_delta h (size_pos i) hc (Saved.list g x i) k).2,clipped]
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,drift,law_eq]

theorem pairing_separated {κ : Type} [Fintype κ] (i j : Index a)
    (c : κ → ℂ) (F G : κ → ℂ → ℂ)
    (hf : ∀ p, ContinuousOn (F p) (closedBall 0 g.L))
    (hg : ∀ p, ContinuousOn (G p) (closedBall 0 g.L)) :
    pairing g x (QuantLog.separated c F G) i j =
      ∑ p, c p * drift g x i (F p) * drift g x j (G p) := by
  have h : 1 ≤ g.L := by linarith only [g.large]
  unfold pairing QuantSeries.bilinear
  simp_rw [fun p => drift_delta g x i (hf p),fun p => drift_delta g x j (hg p)]
  simp_rw [QuantLog.contrast_sum h (size_pos i) (size_pos j) _ _ c F G hf hg]
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ) (t:=univ)
    (f:=fun (_ : Fin (a.fittedPlan.ks.get i)) (_ : κ) => _)]
  rw [sum_comm]
  simp only [mul_sum,sum_mul]

theorem drift_weighted {κ : Type} [Fintype κ] (i : Index a)
    (w : κ → ℂ) (F : κ → ℂ → ℂ)
    (hc : ∀ p, ContinuousOn (F p) (closedBall 0 g.L)) :
    drift g x i (fun y => ∑ p, w p * F p y) = ∑ p, w p * drift g x i (F p) := by
  have h : 1 ≤ g.L := by linarith only [g.large]
  have b (p : κ) (_ : p ∈ univ) : Integrable (fun y => w p * F p y) (laws a g.L i) :=
    (QuantLog.ref_int h (width_pos a i) (hc p)).const_mul _
  rw [drift,integral_finset_sum _ b,sum_comm]
  simp_rw [drift,integral_const_mul,mul_sub,mul_sum]
  rw [sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

#print axioms clipped
#print axioms pairing_separated
#print axioms drift_weighted
end OPAC038.Torus.Iterated.Fitted.Outside.PaddedLog
