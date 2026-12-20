import QuantMixedCollision

/-! Separable terms in the diagonal kernel integrate to zero against
two mass-zero contrasts. The quantitative input can therefore be the
supremum after their subtraction, even across collisions. -/
noncomputable section
open MeasureTheory Metric Finset
namespace OPAC038.Torus.Iterated.Fitted.Spin.QuantSeries
open Shift
variable {a : Sample} {R K : ℝ}

def removeAxes (F : ℂ × ℂ → ℂ) (g h : ℂ → ℂ) (z : ℂ × ℂ) :=
  F z - (g z.1 + h z.2)

theorem pairing_removeAxes (F : ℂ × ℂ → ℂ) (g h : ℂ → ℂ)
    (i j : Empirical.Block a) (x : Coord a i) (y : Coord a j) :
    pairing R (removeAxes F g h) i j x y = pairing R F i j x y := by
  unfold pairing bilinear
  refine sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => ?_))
  apply integral_congr_ae
  filter_upwards with z
  simp only [KernelPair.sample,KernelPair.contrast,removeAxes]
  ring

theorem represented_removeAxes {F : ℂ × ℂ → ℂ} (g h : ℂ → ℂ)
    (d : CollisionDisk R (4*K) (removeAxes F g h)) (hR : 1 ≤ R)
    (i j : Empirical.Block a) (x : Coord a i) (y : Coord a j) :
    Empirical.Represented R K i j x y (pairing R F i j x y) := by
  rw [← pairing_removeAxes F g h]
  exact d.represented hR i j x y

end OPAC038.Torus.Iterated.Fitted.Spin.QuantSeries

namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Spin.QuantSeries Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled
variable {a : Sample} {f : ℕ → ℕ} {R K : ℝ}

theorem missing_axes_represented (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a)
    (d : (fittedSource a f).Domain (1000*R))
    (g h : ℂ → ℂ) (hg : ∀ z, ‖z‖ ≤ 4*R → AnalyticAt ℂ g z)
    (hh : ∀ z, ‖z‖ ≤ 4*R → AnalyticAt ℂ h z)
    (b : ∀ z ∈ QuantSeries.disk (4*R), ‖logDisk f U i z - (g z.1 + h z.2)‖ ≤ 4*K)
    (x : Coord a i) :
    Empirical.Represented R K i i x x (QuantSeries.pairing R (logDisk f U i) i i x x) := by
  refine represented_removeAxes g h ⟨?_,?_,?_,b⟩ (by linarith) i i x x
  · intro z y hz hy
    exact (log_analytic_left hR U i d hz hy).sub ((hg z hz).add (analyticAt_const (v:=h y)))
  · intro z y hz hy
    exact (log_analytic_right hR U i d hz hy).sub ((analyticAt_const (v:=g z)).add (hh y hy))
  · intro p hp hq ne
    exact (log_analytic_off hR U i d hp hq ne).sub
      (((hg _ hp).comp' analyticAt_fst).add ((hh _ hq).comp' analyticAt_snd))

theorem missing_linear_represented (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a)
    (d : (fittedSource a f).Domain (1000*R)) (c : ℂ)
    (h : ∀ z ∈ QuantSeries.disk (4*R), ‖logDisk f U i z - c*(z.1 + z.2)‖ ≤ 4*K)
    (x : Coord a i) :
    Empirical.Represented R K i i x x (QuantSeries.pairing R (logDisk f U i) i i x x) := by
  have hc (z : ℂ) (_ : ‖z‖ ≤ 4*R) : AnalyticAt ℂ (fun t => c*t) z :=
    (analyticAt_const (v:=c)).mul analyticAt_id
  refine missing_axes_represented hR U i d _ _ hc hc ?_ x
  intro z hz
  rw [← mul_add]
  exact h z hz

#print axioms pairing_removeAxes
#print axioms missing_axes_represented
#print axioms missing_linear_represented
end OPAC038.Torus.Iterated.Fitted.Outside
