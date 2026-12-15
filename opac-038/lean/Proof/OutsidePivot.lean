import OutsideLift

noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Stage.Volume Compact.Slice Clipped
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {d m : ℕ} {t R : ℝ}


theorem active_lifts {k : ℕ} (e : Fin k ≃ Fin (d+1) ⊕ Fin m)
    (ht : 0 < t) (cut : Cut (t*R)) (few : m < d+1)
    (z : Raw d m) (dom : z ∈ topStrip d m t)
    (act : Active (t*R) (injectTop e t z))
    (sm : ∀ i, dist (retained t (z.1,z.2.2) i) (pivot (t*R) (injectTop e t z)) ≤ t*R) :
    pivot (t*R) (injectTop e t z) = shiftedPivot t cut few z ∧
    (∀ i, rel (retained t (z.1,z.2.2) i - pivot (t*R) (injectTop e t z)) =
         t * restorePair (deletedTrace (clipAngle t cut few) z.2.1,z.2.2) i) ∧
    z.2.2 ∈ level d (deletedTrace (clipAngle t cut few) z.2.1) R := by
  let U := injectTop e t z
  let u := pivot (t*R) U
  let X := fun i => rel (retained t (z.1,z.2.2) i - u)
  let Z := fun i => rel (spin t (z.1,z.2.2) + z.2.1 i - u)
  have bound (i) : |X i| ≤ t*R := by
    rw [show X i = rel (_) from rfl,abs_rel,← dist_eq_norm]
    exact sm i
  refine actual_lifts ht cut few z dom X Z u bound ?_ ?_ ?_
  · funext i
    simp only [turns,X,cast_rel,sub_add_cancel]
  · intro i
    simp only [turns,Z,cast_rel,sub_add_cancel]
  · let f := fun i => psi (t*R) (rel (U i - u))
    have eq : ∑ i, f i = 0 := Clipped.equilibrium cut act
    rw [← Equiv.sum_comp e.symm f,Fintype.sum_sum_type] at eq
    have main (i : Fin (d+1)) : f (e.symm (Sum.inl i)) = X i := by
      have id : U (e.symm (Sum.inl i)) = retained t (z.1,z.2.2) i := by
        exact MeasurableEquiv.piCongrLeft_apply_apply e.symm (β:=fun _ : Fin k => UnitAddCircle)
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (d+1) ⊕ Fin m => UnitAddCircle)).symm
            (retained t (z.1,z.2.2), (fun _ => spin t (z.1,z.2.2)) + z.2.1)) (Sum.inl i)
      unfold f
      rw [id]
      exact local_eq cut (bound i)
    have tail (i : Fin m) : f (e.symm (Sum.inr i)) = psi (t*R) (Z i) := by
      have id : U (e.symm (Sum.inr i)) = spin t (z.1,z.2.2) + z.2.1 i := by
        exact MeasurableEquiv.piCongrLeft_apply_apply e.symm (β:=fun _ : Fin k => UnitAddCircle)
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (d+1) ⊕ Fin m => UnitAddCircle)).symm
            (retained t (z.1,z.2.2), (fun _ => spin t (z.1,z.2.2)) + z.2.1)) (Sum.inr i)
      unfold f
      rw [id]
    simp only [main,tail] at eq
    exact eq

#print axioms active_lifts
end OPAC038.Torus.Iterated.Fitted.Outside
