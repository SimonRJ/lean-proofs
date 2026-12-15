import QuantRateWallJac
import QuantDepthNodes
import QuantLogSource

/-! The zero-angle chart exactly on the active grid. All top and
later coordinates are in the open inner cutoff, so both derivatives
and values are the original analytic ones. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Clipped
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}

theorem active_top_coord (z : Product a) :
    (coords a (byBlock a) z).1 = z (first a) := by
  have e := coords_first a (byBlock a) (coords a (byBlock a) z).1 (coords a (byBlock a) z).2
  simp only [Prod.mk.eta,MeasurableEquiv.symm_apply_apply] at e
  exact e.symm

theorem active_tail_coord (z : Product a) (k : Fin (tail a)) :
    (coords a (byBlock a) z).2 k = z (byBlock a k).1.succ (byBlock a k).2 := by
  have e := coords_rest a (byBlock a) (coords a (byBlock a) z).1 (coords a (byBlock a) z).2
    (byBlock a k).1 (byBlock a k).2
  simp only [Prod.mk.eta,MeasurableEquiv.symm_apply_apply,Sigma.eta,Equiv.symm_apply_apply] at e
  exact e.symm

def laterDerivs (U : Fields a R) (z : Product a) (k : Fin (tail a)) : ℂ :=
  deriv (Coupled.ext (U.u (byBlock a k).1.succ)) ((coords a (byBlock a) z).2 k : ℂ)

theorem correction_eq_jac {n : ℕ} (d : Fin n → ℂ) :
    Mollify.correction (le_refl n) d = Empirical.jac d := by
  rw [Mollify.correction,Empirical.jac,sum_div]
  refine sum_congr rfl fun i _ => ?_
  have h : Mollify.mean (le_refl n) (Mollify.vec i) = (n:ℝ)⁻¹ := by
    rw [Mollify.mean_apply]
    change (n:ℝ)⁻¹ * (∑ j : Fin n, if j=i then (1:ℝ) else 0) = _
    simp
  rw [h,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_mul_inv,div_eq_mul_inv,mul_comm]

namespace Widths
variable (w : Widths a f R) (U : Fields a R) (z : Product a)

def centralArg : Space a :=
  let xy := coords a (byBlock a) z
  Spin.argument a (topTurns a f) (w.geom U).scales xy.2 xy.1

def centralX (f : ℕ → ℕ) (z : Product a) :=
  restorePair (0,stretch (fun _ => topTurns a f) (z (first a)))

def centralY :=
  stretch (w.geom U).scales (coords a (byBlock a) z).2

theorem centralArg_eq :
    w.centralArg U z = Input.embed 0 (centralX f z) (w.centralY U z) := by
  simp only [centralArg,Spin.argument,active_top_coord,Input.embed,AddCircle.coe_zero]
  rfl

variable (hz : active (w.geom U).D R (topTurns a f) z)
include hz

theorem central_source :
    (w.geom U).D.source (w.geom U).radii (centralX f z) (w.centralY U z) := by
  have h := hz.2.1
  rw [active_top_coord] at h
  refine ⟨sum_restorePair _,h.1,h.2,?_⟩
  intro k
  change |(w.geom U).scales k * (coords a (byBlock a) z).2 k| < (w.geom U).scales k * R
  have p : 0 < (w.geom U).scales k := (w.geom U).hs _
  rw [abs_mul,abs_of_pos p]
  exact mul_lt_mul_of_pos_left (hz.1 k) p

theorem central_top_lt (k : Fin (topDim a+1)) :
    |restorePair (0,z (first a)) k| < R := by
  have h : |centralX f z k| < topTurns a f * R := (w.central_source U z hz).2.2.1 k
  rw [centralX,restore_stretch,abs_mul,abs_of_pos w.ht] at h
  exact lt_of_mul_lt_mul_left h w.ht.le

theorem central_centre :
    (w.geom U).D.centre (w.centralArg U z).1 = 0 := by
  rw [centralArg_eq,(w.geom U).D.source_centre (w.central_source U z hz),AddCircle.coe_zero]

theorem central_top (k : Fin (topDim a+1)) :
    (w.geom U).D.top k (w.centralArg U z).1 =
      (topTurns a f:ℂ) * Coupled.ext (U.u (first a)) (restorePair (0,z (first a)) k) := by
  have h := ((w.geom U).D.source_core (w.central_source U z hz) 0).1
  rw [← centralArg_eq] at h
  rw [(w.geom U).D.top_narrow h,w.central_centre U z hz,sub_zero,centralArg_eq]
  simp only [Input.embed,AddCircle.coe_zero,add_zero,turns,centralX,restore_stretch]
  exact w.top_inner U k (w.central_top_lt U z hz k).le

theorem central_jac_split :
    ((w.geom U).D.contour (rank_eq a)).jac (w.centralArg U z) =
      (∏ k, (1 + topDerivs U z k)) * (∏ k, (1 + laterDerivs U z k)) *
        Empirical.jac (topDerivs U z) := by
  let g := w.geom U
  have df (k : Fin (topDim a+1)) :
      HasDerivAt (fun y : ℝ => g.D.topFn k (y : UnitAddCircle))
        (topDerivs U z k) (centralX f z k) := by
    rw [centralX,restore_stretch]
    exact Cutoff.inner_derivative w.one w.ht w.small _ (U.holo _) (w.central_top_lt U z hz k)
  have dg (k : Fin (tail a)) :
      HasDerivAt (fun y : ℝ => g.D.laterFn k (y : UnitAddCircle))
        (laterDerivs U z k) (w.centralY U z k) :=
    Cutoff.inner_derivative w.one (w.later (byBlock a k).1).2.1
      (w.later (byBlock a k).1).2.2 _ (U.holo _) (hz.1 k)
  have cap (k : Fin (topDim a+1)) : ‖topDerivs U z k‖ ≤ (1:ℝ)/2 := by
    have hx : ‖(restorePair (0,z (first a)) k:ℂ)‖ ≤ 4*R := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      linarith only [w.central_top_lt U z hz k,w.one]
    have b := wall_dd_rate w.large U (first a) hx hx
    rw [TransportFix.dd,if_pos rfl] at b
    exact b.trans (by linarith only [(norm_le_pi_norm U.u (first a)).trans U.bound])
  rw [centralArg_eq,← correction_eq_jac]
  exact (g.D.local_jacobian (rank_eq a) (w.central_source U z hz) 0 df dg le_rfl cap).1

#print axioms central_top
#print axioms central_jac_split
end Widths
end OPAC038.Torus.Iterated.Fitted.Outside
