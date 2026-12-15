import FittedSolution
import CoupledRefinement

/-! The constant change of centre drops out of the divided difference,
also at a repeated coordinate. Recovering the equation from the exact
affine identity uses no additional analytic estimates on the source. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric Filter Topology
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled FittedReference
open OPAC038.TransportFix
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R C : ℝ}

namespace Solution
variable (s : Solution a f R)

theorem dd_translation (hR : 1 ≤ R) (i : Index a) {x y : ℂ}
    (hx : ‖x‖ ≤ 4*R) (hy : ‖y‖ ≤ 4*R) :
    dd (Coupled.ext (s.U.u i)) x y = dd (Coupled.ext (s.v i)) x y := by
  let t := (fittedSource a f).width
  let b := ((t (first a) / t i : ℝ):ℂ) * Coupled.ext (s.v (first a)) 0
  have e (z : ℂ) (hz : ‖z‖ ≤ 16*R) :
      Coupled.ext (s.U.u i) z = Coupled.ext (s.v i) z - b := by
    rw [s.shift]
    exact Reality.centred_eq t (first a) s.analytic i hz
  rw [dd,dd]
  split
  · have inn : x ∈ ball (0:ℂ) (16*R) := mem_ball_zero_iff.mpr (by linarith)
    have d := ((s.analytic i).differentiableAt isOpen_ball inn).hasDerivAt.sub_const b
    refine (d.congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_ball.mem_nhds inn] with z hz
    exact e z (mem_ball_zero_iff.mp hz).le
  · rw [e x (by linarith),e y (by linarith),sub_sub_sub_cancel_right]

theorem later_raw_dd (hR : 1 ≤ R) (i : Index a) (hi : i ≠ first a) (z : ℂ)
    (hz : ‖z‖ ≤ 16*R) :
    Coupled.ext (s.v i) z = dd (Coupled.raw (laws a R)
      ((fittedSource a f).gradient (laws a R)) s.v i) z 0 := by
  let g := Coupled.raw (laws a R) ((fittedSource a f).gradient (laws a R)) s.v i
  let u := Coupled.ext (s.v i)
  have eq (w : ℂ) (hw : ‖w‖ ≤ 16*R) : g w = w * u w + s.offset i := by
    have h := s.affine i w hw
    rw [s.later i hi,zero_mul,add_zero] at h
    unfold g u Coupled.raw
    linear_combination h
  change u z = dd g z 0
  rw [dd]
  split
  · rename_i h
    subst z
    have inn : (0:ℂ) ∈ ball (0:ℂ) (16*R) := mem_ball_zero_iff.mpr (by simp; linarith)
    have d : DifferentiableAt ℂ u 0 := (s.analytic i).differentiableAt isOpen_ball inn
    have v : HasDerivAt g (1 * u 0 + 0 * deriv u 0) 0 := by
      refine (((hasDerivAt_id' (0:ℂ)).mul d.hasDerivAt).add_const (s.offset i)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds inn] with w hw
      exact eq w (mem_ball_zero_iff.mp hw).le
    simpa using v.deriv.symm
  · rename_i h
    rw [eq z hz,eq 0 (by rw [norm_zero]; linarith),zero_mul,zero_add,add_sub_cancel_right,
      sub_zero,mul_div_cancel_left₀ _ h]

theorem log_curvature_later (hR : 1 ≤ R) (i : Fin a.tail.length) (c : ℂ) (E : ℝ)
    (cubic : ∀ w : ℂ, ‖w‖ ≤ 16*R+1 →
      ‖(fittedSource a f).gradient (laws a R) s.v i.succ w - c*w^3‖ ≤ E)
    {x y : ℂ} (hx : ‖x‖ ≤ 4*R) (hy : ‖y‖ ≤ 4*R) :
    ‖Complex.log (1 + dd (Coupled.ext (s.U.u i.succ)) x y) - c*(x+y)‖ ≤
      (‖s.v i.succ‖/6)^2 + 30*(residualSize R ‖s.v i.succ‖ E c / (8*R))/29/6 := by
  letI : IsProbabilityMeasure (laws a R i.succ) := FittedReference.prob a hR _
  rw [s.dd_translation hR _ hx hy]
  exact Coupled.log_curvature hR (FittedReference.support a hR _) (s.analytic i.succ)
    ((norm_le_pi_norm s.v i.succ).trans s.small) (fun w _ => Coupled.ext_norm _ w)
    cubic (s.later_raw_dd hR _ (Fin.succ_ne_zero i)) hx hy

#print axioms dd_translation
#print axioms later_raw_dd
#print axioms log_curvature_later
end Solution
end OPAC038.Torus.Iterated.Fitted.Outside
