import QuantFrameBase

/-! A coordinate cannot agree with a measurable function of the
other angles on a set of positive Haar measure. This proof shifts
one circle by a real variable and exchanges the two almost-everywhere
quantifiers. The exceptional real shifts form a countable set. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Finset UnitAddTorus Real
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled Clipped
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
local instance depthCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

namespace Faces
variable {n : ℕ}

theorem ae_turn_ne (c : UnitAddCircle) : ∀ᵐ t : ℝ, (t:UnitAddCircle) ≠ c := by
  rw [ae_iff]
  apply measure_mono_null _ ((Set.countable_range (fun j : ℤ => rel c + (j:ℝ))).measure_zero volume)
  intro t ht
  have he : (t:UnitAddCircle) = c := not_ne_iff.mp ht
  have hz : ((t-rel c:ℝ):UnitAddCircle) = 0 := by rw [AddCircle.coe_sub,cast_rel,he]; exact sub_self c
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
  refine ⟨k,?_⟩
  simp at hk
  change rel c + (k:ℝ) = t
  linarith only [hk]

def bump (i : Fin n) (t : ℝ) : T n := fun j => if j=i then (t:UnitAddCircle) else 0

theorem ae_coord_ne (i : Fin n) (F : T n → UnitAddCircle) (hm : Measurable F)
    (h : ∀ U V : T n, (∀ j, j ≠ i → U j = V j) → F U = F V) :
    ∀ᵐ U : T n, U i ≠ F U := by
  let P := fun (U : T n) (t : ℝ) => (U + bump i t) i ≠ F (U + bump i t)
  have mb : Continuous (bump i) := by
    apply continuous_pi
    intro j
    by_cases hj : j=i
    · simp only [bump,hj,if_true]
      exact AddCircle.continuous_mk' _
    · simp only [bump,if_neg hj]
      exact continuous_const
  have me : MeasurableSet {U | U i ≠ F U} :=
    (measurableSet_eq_fun (measurable_pi_apply i) hm).compl
  have mp : MeasurableSet {z : T n × ℝ | P z.1 z.2} :=
    me.preimage (measurable_fst.add (mb.measurable.comp measurable_snd))
  have aa : ∀ᵐ U : T n, ∀ᵐ t : ℝ, P U t := by
    refine ae_of_all _ (fun U => ?_)
    filter_upwards [ae_turn_ne (F U - U i)] with t ht
    intro e
    have fr : F (U+bump i t) = F U := h _ _ (by
      intro j hj; simp only [Pi.add_apply,bump,if_neg hj,add_zero])
    apply ht
    rw [fr] at e
    simp only [Pi.add_apply,bump,if_true] at e
    exact eq_sub_of_add_eq (by rw [add_comm,e])
  obtain ⟨t,ht⟩ := ((ae_ae_comm (p:=P) mp).mp aa).exists
  have ps : MeasurePreserving (fun U : T n => U + bump i t) :=
    measurePreserving_add_right volume _
  rw [← ps.map_eq]
  exact (ae_map_iff ps.measurable.aemeasurable me).mpr ht

theorem ae_pair_ne (i j : Fin n) (h : i ≠ j) (b : ℝ) :
    ∀ᵐ U : T n, dist (U i) (U j) ≠ b := by
  have u (t : ℝ) : ∀ᵐ U : T n, U i ≠ U j + (t:UnitAddCircle) :=
    ae_coord_ne i _ ((measurable_pi_apply j).add measurable_const)
      (by intro U V huv; rw [huv j h.symm])
  filter_upwards [u b,u (-b)] with U h₁ h₂
  intro k
  have eq : |rel (U i - U j)| = b := by rw [abs_rel,← dist_eq_norm,k]
  have ne (t : ℝ) (e : rel (U i - U j) = t) : U i = U j + (t:UnitAddCircle) := by
    rw [← e,cast_rel]
    abel
  rcases le_total 0 (rel (U i-U j)) with l|l
  · exact h₁ (ne b ((abs_of_nonneg l).symm.trans eq))
  · exact h₂ (ne (-b) (by rw [abs_of_nonpos l] at eq; linarith))

#print axioms ae_pair_ne
#print axioms ae_coord_ne
end Faces
end OPAC038.Torus.Iterated.Fitted.Outside

