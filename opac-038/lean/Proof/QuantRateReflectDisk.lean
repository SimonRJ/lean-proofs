import QuantRateReflectLaw

/-! Exact conjugation of paired within-block and between-block kernels.
The divided difference on a collision is treated at its analytic value. -/
noncomputable section
open MeasureTheory Finset Metric
open scoped ComplexConjugate
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Coupled.Reality TransportFix

variable {a : Sample} {R : ℝ} {f : ℕ → ℕ}

private theorem node_inner (hR : 10^6 ≤ R) (U : Fields a R) (i : Index a)
    {z : ℂ} (hz : ‖z‖ ≤ R) : ‖FiniteSource.node U.u i z‖ ≤ 16*R+1 := by
  have t := (Coupled.ext_norm (U.u i) z).trans ((norm_le_pi_norm U.u i).trans U.bound)
  exact (norm_add_le _ _).trans (by linarith only [hR,t,hz])

theorem logDisk_reflects (hR : 10^6 ≤ R) (U : Fields a R)
    (sym : Symmetric U.u) (b : (fittedSource a f).Branches R)
    (i : Index a) (x : Coord a i) :
    QuantSeries.pairing R (logDisk f U i) i i (-x) (-x) =
      conj (QuantSeries.pairing R (logDisk f U i) i i x x) := by
  have hr : 1 ≤ R := by linarith
  refine QuantSeries.pairing_reflects hr ?_ _ _ _ _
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
  exact FiniteSource.sine_mirror b i (node_inner hR U i hz) (node_inner hR U i hw)

theorem rawInteraction_reflects (hR : 10^6 ≤ R) (U : Fields a R)
    (sym : Symmetric U.u) (b : (fittedSource a f).Branches R)
    (i j : Index a) (ne : i ≠ j) (x : Coord a i) (y : Coord a j) :
    QuantSeries.pairing R (rawInteraction f U i j) i j (-x) (-y) =
      conj (QuantSeries.pairing R (rawInteraction f U i j) i j x y) := by
  refine QuantSeries.pairing_reflects (by linarith : 1 ≤ R) ?_ _ _ _ _
  intro z w hz hw
  simp only [rawInteraction,FiniteSource.node_mirror sym i (by linarith : ‖z‖ ≤ 16*R),
    FiniteSource.node_mirror sym j (by linarith : ‖w‖ ≤ 16*R),FiniteSource.oriented]
  split
  · exact FiniteSource.cross_mirror b (by assumption) (node_inner hR U i hz) (node_inner hR U j hw)
  · exact FiniteSource.cross_mirror b (lt_of_le_of_ne (le_of_not_gt (by assumption)) ne.symm)
      (node_inner hR U j hw) (node_inner hR U i hz)

#print axioms logDisk_reflects
#print axioms rawInteraction_reflects
end OPAC038.Torus.Iterated.Fitted.Outside

