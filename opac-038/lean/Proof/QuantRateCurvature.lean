import QuantRateCurvatureCore
import QuantRateCurvatureSine

/-! Uniform within-block curvature for the later blocks. The leading
term c(x+y) is retained explicitly, including on the diagonal. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric Filter Topology
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
open OPAC038.TransportFix
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R C : ℝ}

def curvatureCost (R C : ℝ) := 1 + (3 + 3*(16*R+1)^2)*C

theorem curvatureCost_pos (R : ℝ) (hC : 0 ≤ C) : 0 < curvatureCost R C := by
  unfold curvatureCost
  positivity

theorem curvature_numeric (hR : 1 ≤ R) {D E : ℝ} {c : ℂ}
    (h : D^2 ≤ E) (hc : ‖c‖^2 ≤ E) :
    (D/6)^2 + 30*(residualSize R D E c / (8*R))/29/6 ≤ (3+3*(16*R+1)^2)*E := by
  have pos := (sq_nonneg D).trans h
  have mix : ‖c‖ * D ≤ E := by nlinarith only [h,hc,sq_nonneg (‖c‖-D)]
  have e : residualSize R D E c ≤ (2+3*(16*R+1)^2)*E := by
    unfold residualSize
    linarith only [h,mul_le_mul_of_nonneg_left mix (by positivity : 0 ≤ 3*(16*R+1)^2)]
  have t : residualSize R D E c / (8*R) ≤ (2+3*(16*R+1)^2)*E := by
    rw [div_le_iff₀ (by linarith : 0 < 8*R)]
    exact e.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  linarith only [t,h,pos,mul_nonneg (sq_nonneg (16*R+1)) pos]

theorem later_curvature_rate (R C : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → ∀ f (s : Solution a f R) (i : Fin a.tail.length)
      (c : ℂ), ‖s.v i.succ‖^2 ≤ C*step a.M → ‖c‖^2 ≤ C*step a.M →
      (∀ z : ℂ, ‖z‖ ≤ 16*R+1 →
        ‖(fittedSource a f).gradient (laws a R) s.v i.succ z - c*z^3‖ ≤ C*step a.M) →
      ∀ x y : ℂ, ‖x‖ ≤ 4*R → ‖y‖ ≤ 4*R →
        ‖missingLog f s.U i.succ x y - c*(x+y)‖ ≤ curvatureCost R C * step a.M := by
  have hr : 1 ≤ R := by linarith
  obtain ⟨m,H⟩ := later_sine_rate R hr
  refine ⟨m,?_⟩
  intro b hm g s i c hv hc cubic x y hx hy
  have h := (s.log_curvature_later hr i c _ cubic hx hy).trans (curvature_numeric hr hv hc)
  have t := H b hm g s.U i x y hx hy
  rw [missingLog,add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add h t).trans_eq ?_)
  unfold curvatureCost
  ring

#print axioms curvature_numeric
#print axioms later_curvature_rate
end OPAC038.Torus.Iterated.Fitted.Outside
