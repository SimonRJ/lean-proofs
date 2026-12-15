import OutsideBalance

noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Stage.Volume Compact.Slice Clipped
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {d m : ℕ} {t R : ℝ}

/-- On a labelled top cell, the actual small representatives have to be
the coordinates of the balanced moving slice. The pivot is not assumed
to be any of the retained angles or their arithmetic mean. -/
theorem actual_lifts (ht : 0 < t) (cut : Cut (t*R)) (few : m < d+1)
    (z : Raw d m) (dom : z ∈ topStrip d m t)
    (X : Vector (d+1)) (Z : Vector m) (u : UnitAddCircle)
    (sm : ∀ i, |X i| ≤ t*R)
    (front : (fun i => turns X i + u) = retained t (z.1,z.2.2))
    (back : ∀ i, turns Z i + u = spin t (z.1,z.2.2) + z.2.1 i)
    (eq : (∑ i, X i) + (∑ i, psi (t*R) (Z i)) = 0) :
    u = shiftedPivot t cut few z ∧
    (∀ i, X i = t * restorePair (deletedTrace (clipAngle t cut few) z.2.1,z.2.2) i) ∧
    z.2.2 ∈ level d (deletedTrace (clipAngle t cut few) z.2.1) R := by
  let x := stretch (fun _ => t) z.2.2
  let Y := restorePair (0,x)
  have hx : x ∈ domain d := dom.2.2
  rw [retained_eq] at front
  have diff (i : Fin d) : X i.succ - X 0 = Y i.succ - Y 0 := by
    have a : X i.succ - X 0 ∈ Set.Ioc (-1/2:ℝ) (-1/2+1) := by
      have l := abs_le.mp (sm i.succ)
      have r := abs_le.mp (sm 0)
      constructor <;> linarith only [l.1,l.2,r.1,r.2,cut.small]
    have c : Y i.succ - Y 0 ∈ Set.Ioc (-1/2:ℝ) (-1/2+1) := by
      rw [show Y i.succ - Y 0 = differences d x i from (differences_restore _ _).symm]
      exact hx i (Set.mem_univ _)
    apply coe_injective a c
    have q := congrArg (fun f : T (d+1) => f i.succ - f 0) front
    simp only [centred,turns,add_sub_add_right_eq_sub] at q
    rw [AddCircle.coe_sub,AddCircle.coe_sub]
    exact q
  let δ := X 0 - Y 0
  have all (i : Fin (d+1)) : X i = Y i + δ := by
    unfold δ
    cases i using Fin.cases with
    | zero => ring
    | succ i => linarith only [diff i]
  have rot : (δ:UnitAddCircle) = spin t (z.1,z.2.2) - u := by
    have base : (X 0 : UnitAddCircle) + u = ↑(Y 0) + spin t (z.1,z.2.2) := congrFun front 0
    rw [show δ = X 0 - Y 0 from rfl,AddCircle.coe_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (base.trans (add_comm _ _))
  have del (i : Fin m) : psi (t*R) (Z i) = psi (t*R) (Mollify.pick z.2.1 i + δ) := by
    apply psi_eq
    have w : (↑(Mollify.pick z.2.1 i) : UnitAddCircle) = z.2.1 i :=
      congrFun (Mollify.picked _) i
    rw [AddCircle.coe_add,w,rot,← add_sub_assoc,add_comm,← back i,add_sub_cancel_right]
    rfl
  have sumY : ∑ i, Y i = 0 := sum_restorePair (0,x)
  have sumX : (∑ i, X i) = ((d+1:ℕ):ℝ) * δ := by
    simp_rw [all]
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sumY,zero_add]
  rw [sumX,sum_congr rfl (fun i _ => del i)] at eq
  have off : δ = offset cut few z.2.1 := offset_unique cut few eq
  have lift (i : Fin (d+1)) :
      X i = t * restorePair (deletedTrace (clipAngle t cut few) z.2.1,z.2.2) i := by
    rw [all i,off,← restore_offset,mul_add,mul_div_cancel₀ _ ht.ne']
    exact congrArg (· + offset cut few z.2.1) (restore_stretch t z.2.2 i)
  refine ⟨?_,lift,cube_iff.mpr ?_⟩
  · rw [shiftedPivot,← off,rot,sub_sub_cancel]
  · intro i
    have w := sm i
    rw [lift,abs_mul,abs_of_pos ht] at w
    exact le_of_mul_le_mul_left w ht

#print axioms actual_lifts
end OPAC038.Torus.Iterated.Fitted.Outside
