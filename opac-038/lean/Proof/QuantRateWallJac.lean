import QuantRateWall

/-! The top Jacobian in the active coordinates, with the missing trace
coordinate restored before evaluating the derivatives. -/
noncomputable section
open MeasureTheory Finset Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled TransportFix
open Compact.Slice Stage.Volume
variable {a : Sample} {R t C : ℝ} {D : Angles a} {z : Product a}

def topDerivs (U : Fields a R) (z : Product a) (k : Fin (topDim a + 1)) : ℂ :=
  deriv (Coupled.ext (U.u (first a))) (restorePair (0,z (first a)) k : ℂ)

theorem top_derivs_rate (hR : 10^6 ≤ R) (U : Fields a R)
    (hu : ‖U.u (first a)‖ ≤ C * step a.M^2)
    (ht : 0 < t) (hb : D.b = t*R) (hz : active D R t z) (k : Fin (topDim a+1)) :
    ‖topDerivs U z k‖ ≤ C * step a.M^2 / 2 := by
  have e := coords_first a (byBlock a) (coords a (byBlock a) z).1 (coords a (byBlock a) z).2
  simp only [Prod.mk.eta,MeasurableEquiv.symm_apply_apply] at e
  have hx : z (first a) ∈ sectionBox (topDim a) R := by
    rw [e]; exact (trace_boxes D ht hb).2 hz.2.1
  apply top_deriv_rate hR U hu
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (cube_iff.mp hx k).trans (by linarith)

theorem top_jac_rate (hR : 10^6 ≤ R) (U : Fields a R)
    (hu : ‖U.u (first a)‖ ≤ C * step a.M^2)
    (ht : 0 < t) (hb : D.b = t*R) (hz : active D R t z) :
    ‖Empirical.jac (topDerivs U z) - 1‖ ≤ C * step a.M^2 := by
  have b : ‖U.u (first a)‖ ≤ 1/2 :=
    ((norm_le_pi_norm U.u _).trans U.bound).trans (by norm_num)
  have slope := top_derivs_rate hR U hu ht hb hz
  by_cases sm : C * step a.M^2 ≤ 1/2
  · exact Empirical.jac_bound (Nat.succ_pos _) _ sm slope
  have e (k : Fin (topDim a + 1)) : ‖topDerivs U z k‖ ≤ (1:ℝ)/2 / 2 := by
    let A := (1/2:ℝ)/step a.M^2
    have pos := (step_small (Saddle.initial a.h) a.S.toSampling).1
    have eq : A*step a.M^2 = 1/2 := div_mul_cancel₀ _ (by positivity)
    rw [← eq]
    exact top_derivs_rate hR U (b.trans_eq eq.symm) ht hb hz k
  exact (Empirical.jac_bound (Nat.succ_pos _) _ le_rfl e).trans (le_of_not_ge sm)

#print axioms top_derivs_rate
#print axioms top_jac_rate
end OPAC038.Torus.Iterated.Fitted.Outside
