import QuantDepthRadius

/-! In a narrow configuration with a prescribed pivot discrepancy,
a second retained coordinate is determined by all the other angles.
A finite union over its possible labels suffices. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Clipped
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

namespace Faces
variable {n : ℕ} {b : ℝ}

theorem ae_equilibrium (hb : Cut b) (i j : Fin n) (ij : i ≠ j) (t : ℝ) :
    ∀ᵐ U : T n, Active b U → j ∈ inside b U → rel (U i - pivot b U) ≠ t := by
  let P := fun U : T n => U i - (t:UnitAddCircle)
  let S := fun U : T n => ∑ k ∈ univ.erase j, psi b (rel (U k - P U))
  let F := fun U : T n => P U + ((-S U:ℝ):UnitAddCircle)
  have mp : Measurable P := (measurable_pi_apply i).sub measurable_const
  have ms : Measurable S := Finset.measurable_sum _ fun k _ =>
    (psi_cont hb).measurable.comp
      (fixed_rel_measurable.comp ((measurable_pi_apply k).sub mp))
  have mf : Measurable F := mp.add ((AddCircle.continuous_mk' _).measurable.comp ms.neg)
  have ind (U V : T n) (h : ∀ k, k ≠ j → U k = V k) : F U = F V := by
    have ep : P U = P V := by unfold P; rw [h i ij]
    have es : S U = S V := by
      unfold S
      refine sum_congr rfl (fun k hk => ?_)
      rw [h k (mem_erase.mp hk).1,ep]
    unfold F
    rw [ep,es]
  filter_upwards [ae_coord_ne j F mf ind] with U hu
  intro act hj eq
  have ep : P U = pivot b U := by
    unfold P
    rw [← eq,cast_rel]
    abel
  have hv : |rel (U j - pivot b U)| ≤ b := by
    rw [abs_rel,← dist_eq_norm]
    exact (mem_filter.mp hj).2
  have g := Clipped.equilibrium hb act
  rw [← add_sum_erase _ _ (mem_univ j),Clipped.local_eq hb hv] at g
  have es : rel (U j - pivot b U) = -S U := by
    unfold S
    rw [ep]
    exact eq_neg_of_add_eq_zero_left g
  apply hu
  unfold F
  rw [← es,cast_rel,ep]
  abel

theorem ae_pivot_offset (hn : 2 ≤ n) (hb : Cut b) (i : Fin n) (t : ℝ) :
    ∀ᵐ U : T n, Active b U → rel (U i - pivot b U) ≠ t := by
  have h : ∀ᵐ U : T n, ∀ j, i ≠ j → Active b U → j ∈ inside b U →
      rel (U i - pivot b U) ≠ t := by
    refine ae_all_iff.mpr fun j => ?_
    by_cases e : i=j
    · exact ae_of_all _ (fun _ he => False.elim (he e))
    exact (ae_equilibrium hb i j e t).mono fun _ h _ => h
  filter_upwards [h] with U hu
  intro act
  have c := outliers hb act
  rw [card_compl,Fintype.card_fin] at c
  have e : ((inside b U).erase i).Nonempty := by
    apply card_pos.mp
    by_cases z : i ∈ inside b U
    · rw [card_erase_of_mem z]; omega
    · rw [erase_eq_of_not_mem z]; omega
  obtain ⟨j,hj⟩ := e
  exact hu j (mem_erase.mp hj).1.symm act (mem_erase.mp hj).2

theorem ae_pivot (hn : 2 ≤ n) (hb : Cut b) :
    ∀ᵐ U : T n, Active b U → ∀ i, dist (U i) (pivot b U) ≠ b := by
  have h₁ := ae_all_iff.mpr fun i => ae_pivot_offset hn hb i b
  have h₂ := ae_all_iff.mpr fun i => ae_pivot_offset hn hb i (-b)
  filter_upwards [h₁,h₂] with U hu hv
  intro act i eq
  have h : |rel (U i - pivot b U)| = b := by rw [abs_rel,← dist_eq_norm,eq]
  rcases le_total 0 (rel (U i - pivot b U)) with hz|hz
  · exact hu i act ((abs_of_nonneg hz).symm.trans h)
  · rw [abs_of_nonpos hz] at h
    exact hv i act (by linarith only [h])

end Faces

theorem Geometry.ae_frameRegular {a : Sample} (g : Geometry a) :
    ∀ᵐ x : Circles a, g.FrameRegular x := by
  have hn : 2 ≤ topDim a + 1 := by
    rw [dim_top]
    exact le_trans (by norm_num : 2 ≤ 400) (Saddle.first_room a.h a.S.toSampling).1
  have hp := g.D.small.pos
  have small := g.dn
  have main : ∀ᵐ U : T (topDim a + 1), rad U ≠ g.D.b/16 ∧
      (U ∈ g.D.narrow → ∀ k, dist (U k) (g.D.centre U) ≠ g.D.b) := by
    filter_upwards [Faces.ae_radius (by omega : 0 < topDim a + 1)
      (by positivity : 0 < g.D.b/16) (by linarith only [small]),
      Faces.ae_pivot hn g.D.small] with U hu hv
    refine ⟨hu,?_⟩
    intro h
    rw [g.D.centre_narrow h]
    exact hv (g.D.narrow_active h)
  exact (Measure.tendsto_eval_ae_ae (μ:= fun i : Index a => (volume : Measure (T (width a i))))
    (i:=first a)).eventually main

#print axioms Faces.ae_equilibrium
#print axioms Faces.ae_pivot
#print axioms Geometry.ae_frameRegular
end OPAC038.Torus.Iterated.Fitted.Outside

