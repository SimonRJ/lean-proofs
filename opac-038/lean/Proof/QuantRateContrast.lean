import QuantRateMarginalSum
import QuantRatePaddedBase

/-! First variation in the same units as the physical action. The
calculation is done for arbitrary full lists. Their sum, including
the top sum, can be nonzero. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

namespace Formula
open Spin.QuantLog
variable {R : ℝ} (s : Solution a f R) (i : Index a)

def contrast (R : ℝ) (i : Index a) (X : Fin (a.fittedPlan.ks.get i) → ℂ) (F : ℂ → ℂ) :=
  (∑ k, F (X k)) - (a.fittedPlan.ks.get i:ℂ) * ∫ y, F y ∂laws a R i

theorem contrast_integral (hr : 1 ≤ R) (X : Fin (a.fittedPlan.ks.get i) → ℂ)
    (F : ℂ → ℂ) (h : Integrable F (laws a R i)) :
    contrast R i X F = ∑ k, ∫ y, F (X k) - F y ∂laws a R i := by
  letI : IsProbabilityMeasure (laws a R i) := prob a hr i
  simp_rw [integral_sub (integrable_const _) h]
  simp only [contrast,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,
    sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem contrast_variation (w : Widths a f R) (b : Controls a f R)
    (H : RegularKernel s) (X : Fin (a.fittedPlan.ks.get i) → ℂ) (hx : ∀ k, ‖X k‖ ≤ R) :
    (a.fittedPlan.ks.get i:ℂ) * contrast R i X (s.nonPower i) =
      contrast R i X (oneBody f s.U i) + ∑ j, mWeight a i j * contrast R i X (marg s i j) := by
  have hr := w.one
  letI : IsProbabilityMeasure (laws a R i) := prob a hr i
  have hp : Integrable (s.nonPower i) (laws a R i) :=
    ref_int hr (width_pos a i) (s.nonPower_cont hr i)
  have ho : Integrable (oneBody f s.U i) (laws a R i) :=
    ref_int hr (width_pos a i) (oneBody_cont hr f s.U i)
  have hi := fun j => marg_int s i j hr H
  rw [contrast_integral i hr X _ hp, contrast_integral i hr X _ ho, mul_sum]
  simp_rw [fun j => contrast_integral i hr X _ (hi j)]
  simp_rw [mul_sum]
  rw [sum_comm (f:=fun j k => mWeight a i j * ∫ y, marg s i j (X k) - marg s i j y ∂laws a R i),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  have d (j : Index a) (_ : j ∈ univ) :
      Integrable (fun y => mWeight a i j * (marg s i j (X k) - marg s i j y)) (laws a R i) :=
    ((integrable_const _).sub (hi j)).const_mul _
  simp_rw [← integral_const_mul]
  have e : Integrable (fun y => oneBody f s.U i (X k) - oneBody f s.U i y) (laws a R i) :=
    (integrable_const _).sub ho
  rw [← integral_finset_sum _ d,← integral_add e (integrable_finset_sum _ d)]
  apply integral_congr_ae
  filter_upwards [support a hr i] with y hy
  exact nonPower_difference s i w b H (hx k) hy

theorem grid_variation (w : Widths a f R) (b : Controls a f R)
    (H : RegularKernel s) (x : Coord a i) :
    ((fittedSource a f).size i:ℂ) * drift R i x (s.nonPower i) =
      drift R i x (oneBody f s.U i) + ∑ j, mWeight a i j * drift R i x (marg s i j) := by
  have hr := w.one
  rw [drift_grid hr i x (s.nonPower_cont hr i),drift_grid hr i x (oneBody_cont hr f s.U i)]
  simp_rw [fun j => drift_grid_integrable hr i x (marg_int s i j hr H)]
  exact contrast_variation s i w b H (grid R i x) (grid_bound hr i x)

theorem saved_variation (w : Widths a f R) (b : Controls a f R)
    (H : RegularKernel s) (x : Circles a) :
    let g := s.geometry w
    ((fittedSource a f).size i:ℂ) * PaddedLog.drift g x i (s.nonPower i) =
      PaddedLog.drift g x i (oneBody f s.U i) +
        ∑ j, mWeight a i j * PaddedLog.drift g x i (marg s i j) := by
  intro g
  exact contrast_variation s i w b H (g.savedEntry x i) (g.saved_bound x i)

#print axioms contrast_variation
#print axioms grid_variation
#print axioms saved_variation
end Formula
end OPAC038.Torus.Iterated.Fitted.Outside

