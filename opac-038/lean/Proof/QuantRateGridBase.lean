import QuantRateReflectDisk
import QuantExteriorIdentity
import QuantRateBilinearBase
import QuantRateBody

/-! Conjugation on the product support and the actual reference integrals.
The divided difference on a collision is treated at its analytic value. -/
noncomputable section
open MeasureTheory Finset Metric
open scoped ComplexConjugate
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Coupled.Reality TransportFix

variable {a : Sample} {R : ℝ} {f : ℕ → ℕ}

private theorem base_node_inner (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a)
    {z : ℂ} (hz : ‖z‖ ≤ R) : ‖FiniteSource.node U.u i z‖ ≤ 16*R+1 := by
  have t := (Coupled.ext_norm (U.u i) z).trans ((norm_le_pi_norm U.u i).trans U.bound)
  exact (norm_add_le _ _).trans (by linarith only [hR,t,hz])

theorem logDisk_reflection_on (hR : 10^6 ≤ R) (U : Fields a R)
    (sym : Symmetric U.u) (b : (fittedSource a f).Branches R)
    (i : Index a) : QuantSeries.ReflectedKernel R (logDisk f U i) := by
  have hr : 1 ≤ R := by linarith
  intro z w hz hw
  have h (z : ℂ) (hz : ‖z‖ ≤ 16*R) :
      Coupled.ext (U.u i) (mirror z) = (-1:ℂ) * conj (Coupled.ext (U.u i) z) := by
    simpa [mirror] using sym i z hz
  have q : Complex.log (1 + dd (Coupled.ext (U.u i)) (mirror z) (mirror w)) =
      conj (Complex.log (1 + dd (Coupled.ext (U.u i)) z w)) := by
    rw [dd_mirror hr (U.holo i) h (by linarith) hw,neg_neg,one_mul]
    have hl := Complex.log_conj _ (Complex.slitPlane_arg_ne_pi
      (Complex.mem_slitPlane_of_norm_lt_one ((dd_short hR U i
        (x:=z) (y:=w) (by linarith) (by linarith)).trans_lt (by norm_num))))
    simpa only [map_add,map_one] using hl
  simp only [logDisk,missingLog,map_add,q]
  congr 1
  change (fittedSource a f).sineLog i (FiniteSource.node U.u i (mirror z))
    (FiniteSource.node U.u i (mirror w)) = _
  rw [FiniteSource.node_mirror sym i (by linarith : ‖z‖ ≤ 16*R),
    FiniteSource.node_mirror sym i (by linarith : ‖w‖ ≤ 16*R)]
  exact FiniteSource.sine_mirror b i (base_node_inner hR U i hz) (base_node_inner hR U i hw)

theorem rawInteraction_reflection_on (hR : 10^6 ≤ R) (U : Fields a R)
    (sym : Symmetric U.u) (b : (fittedSource a f).Branches R)
    (i j : Index a) (ne : i ≠ j) :
    QuantSeries.ReflectedKernel R (rawInteraction f U i j) := by
  intro z w hz hw
  simp only [rawInteraction,FiniteSource.node_mirror sym i (by linarith : ‖z‖ ≤ 16*R),
    FiniteSource.node_mirror sym j (by linarith : ‖w‖ ≤ 16*R),FiniteSource.oriented]
  split
  · exact FiniteSource.cross_mirror b (by assumption) (base_node_inner hR U i hz) (base_node_inner hR U j hw)
  · exact FiniteSource.cross_mirror b (lt_of_le_of_ne (le_of_not_gt (by assumption)) ne.symm)
      (base_node_inner hR U j hw) (base_node_inner hR U i hz)

open FittedReference

theorem mean_mirror_eq (hR : 1 ≤ R) (i : Index a) (F G : ℂ → ℂ)
    (h : ∀ z, ‖z‖ ≤ R → F (mirror z) = conj (G z)) :
    (∫ z, F z ∂laws a R i) = conj (∫ z, G z ∂laws a R i) := by
  conv_lhs => rw [← (FittedReference.symm a hR i).integral_comp mirror_emb F]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [support a hR i] with z hz
  exact h z hz

theorem pair_mirror_eq (hR : 1 ≤ R) (i j : Index a) (F : ℂ × ℂ → ℂ)
    (h : QuantSeries.ReflectedKernel R F) :
    (∫ x, ∫ y, F (x,y) ∂laws a R j ∂laws a R i) =
      conj (∫ x, ∫ y, F (x,y) ∂laws a R j ∂laws a R i) := by
  apply mean_mirror_eq hR i
  intro x hx
  exact mean_mirror_eq hR j _ _ (fun y hy => h x y hx hy)

theorem body_reflection_on (hR : 1 ≤ R) (U : Fields a R)
    (sym : Symmetric U.u) (i : Index a) (x : ℂ) (hx : ‖x‖ ≤ R) :
    let value := fun y => -((fittedSource a f).height i:ℂ) *
      (ExteriorProduct.angle f U i y * Complex.I) + (a.fittedPlan.ks.get i:ℂ) * y^2/2
    value (mirror x) = conj (value x) := by
  simp only [ExteriorProduct.angle, FiniteSource.node_mirror sym i (by linarith : ‖x‖ ≤ 16*R)]
  simp [mirror,map_ofNat]

#print axioms mean_mirror_eq
#print axioms pair_mirror_eq
#print axioms body_reflection_on
end OPAC038.Torus.Iterated.Fitted.Outside

namespace OPAC038.Torus.Iterated.Fitted
open Shift Outside Outside.FittedReference Coupled Coupled.Reality

variable {a : Sample} {R : ℝ} {f : ℕ → ℕ}

namespace Spin.QuantLog

theorem B_reflection_on (p : PreparedColumn a f R) (s : Solution a f R) (i j : Index a) :
    QuantSeries.ReflectedKernel R (B f s.U i j) := by
  rw [B]
  split
  · exact logDisk_reflection_on p.safe.widths.large s.U s.symmetry p.safe.branch i
  · exact rawInteraction_reflection_on p.safe.widths.large s.U s.symmetry p.safe.branch i j
      (by assumption)

theorem pairBase_real (p : PreparedColumn a f R) (s : Solution a f R) :
    pairBase f s.U = conj (pairBase f s.U) := by
  simp only [pairBase,map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rw [map_mul,map_mul,map_natCast,map_natCast]
    exact congrArg (fun t => (a.fittedPlan.ks.get i:ℂ)*(a.fittedPlan.ks.get j:ℂ)*t) (pair_mirror_eq p.safe.widths.one i j _ (B_reflection_on p s i j))
  · exact (map_zero _).symm

#print axioms B_reflection_on
#print axioms pairBase_real
end Spin.QuantLog

namespace Outside.Formula

theorem singleBase_real (p : PreparedColumn a f R) (s : Solution a f R) :
    singleBase f s.U = conj (singleBase f s.U) := by
  rw [singleBase,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_natCast]
  exact congrArg (fun t => (a.fittedPlan.ks.get i:ℂ)*t) (mean_mirror_eq p.safe.widths.one i (oneBody f s.U i) (oneBody f s.U i)
    (fun x hx => body_reflection_on (f:=f) p.safe.widths.one s.U s.symmetry i x hx))

#print axioms singleBase_real
end Outside.Formula
end OPAC038.Torus.Iterated.Fitted
