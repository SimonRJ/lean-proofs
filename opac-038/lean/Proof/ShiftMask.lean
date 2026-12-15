import TailClosure

/-!
# The actual clipped-pivot partition of the torus

The pivot is only known to be continuous on the active set. All level
sets below restrict it first to the closed short-arc region.
-/

noncomputable section
open Real Finset UnitAddTorus
namespace OPAC038.Shift
open Torus Clipped

variable {N m : ℕ} {R : ℝ}

theorem rad_continuous : Continuous (rad (N:=N)) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro U V
  rw [Real.dist_eq,NNReal.coe_one,one_mul]
  exact rad_lip U V

theorem front_continuous (hn : N ≤ m) :
    Continuous (fun U : T m => U ∘ Fin.castLE hn) :=
  continuous_pi fun i => continuous_apply (Fin.castLE hn i)

theorem narrow_closed (hn : N ≤ m) (R : ℝ) :
    IsClosed {U : T m | rad (U ∘ Fin.castLE hn) ≤ R/16} :=
  isClosed_le (rad_continuous.comp (front_continuous hn)) continuous_const

theorem dist_pivot_continuous (pn : 0 < N) (c : Cut R) (i : Fin N) :
    ContinuousOn (fun V : T N => dist (V i) (pivot R V)) {V | rad V ≤ R/16} := by
  let A : Set (T N) := {V | rad V ≤ R/16}
  have part : A ⊆ {V | Active R V} := by
    intro V hv
    exact active_of_lt pn (lt_of_le_of_lt (show rad V ≤ R/16 from hv) (by linarith [c.pos]))
  have fe : ContinuousOn (fun V : T N => V i) A := (continuous_apply i).continuousOn
  have ge : ContinuousOn (pivot (N:=N) R) A := (pivot_continuous c).mono part
  simp only [dist_eq_norm]
  exact (fe.sub ge).norm

theorem region_closed (pn : 0 < N) (c : Cut R) (i : Fin N) :
    IsClosed {V : T N | rad V ≤ R/16 ∧ dist (V i) (pivot R V) ≤ R} := by
  have closed : IsClosed {V : T N | rad V ≤ R/16} := isClosed_le rad_continuous continuous_const
  exact closed.isClosed_le (dist_pivot_continuous pn c i) (continuousOn_const (c:=R))

theorem inlier_closed (hn : N ≤ m) (pn : 0 < N) (c : Cut R) (i : Fin N) :
    IsClosed {U : T m | let V := U ∘ Fin.castLE hn
                        rad V ≤ R/16 ∧ i ∈ inside R V} := by
  have h := (region_closed pn c i).preimage (front_continuous hn)
  simpa only [Set.preimage_setOf_eq,inside,mem_filter,mem_univ,true_and] using h

theorem topGood_closed (hn : N ≤ m) (pn : 0 < N) (c : Cut R) :
    IsClosed {U : T m | let V := U ∘ Fin.castLE hn
                        rad V ≤ R/16 ∧ inside R V = Finset.univ} := by
  have eq : {U : T m | let V := U ∘ Fin.castLE hn
                       rad V ≤ R/16 ∧ inside R V = Finset.univ} =
      ⋂ i : Fin N, {U : T m | let V := U ∘ Fin.castLE hn
                              rad V ≤ R/16 ∧ i ∈ inside R V} := by
    ext U
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · rintro ⟨a,b⟩ i
      exact ⟨a,by rw [b];exact mem_univ _⟩
    · intro e
      refine ⟨(e ⟨0,pn⟩).1,?_⟩
      exact Finset.ext fun i => ⟨fun _ => mem_univ _,fun _ => (e i).2⟩
  rw [eq]
  exact isClosed_iInter (inlier_closed hn pn c)

theorem topMask_measurable (hn : N ≤ m) (pn : 0 < N) (c : Cut R) :
    MeasurableSet {U : Torus.T m | let V := U ∘ Fin.castLE hn
                                   ¬ (rad V ≤ R/16 ∧ inside R V = Finset.univ)} :=
  (topGood_closed hn pn c).measurableSet.compl

/-- Each particular narrow label choice is measurable, including the
    choice with no outliers. -/
theorem narrow_labels_measurable (hn : N ≤ m) (pn : 0 < N) (c : Cut R)
    (I : Finset (Fin N)) :
    MeasurableSet {U : T m | let V := U ∘ Fin.castLE hn
                             rad V ≤ R/16 ∧ inside R V = I} := by
  let A : Set (T m) := {U | rad (U ∘ Fin.castLE hn) ≤ R/16}
  let B (i : Fin N) : Set (T m) := {U | U ∈ A ∧ i ∈ inside R (U ∘ Fin.castLE hn)}
  have mb (i : Fin N) : MeasurableSet (B i) := (inlier_closed hn pn c i).measurableSet
  have mc (i : Fin N) : MeasurableSet {U : T m | U ∈ B i ↔ i ∈ I} := by
    by_cases e : i ∈ I
    · simpa only [e,iff_true,Set.setOf_mem_eq] using mb i
    · simpa only [e,iff_false,Set.compl_setOf] using (mb i).compl
  have eq : {U : T m | let V := U ∘ Fin.castLE hn
                       rad V ≤ R/16 ∧ inside R V = I} =
      A ∩ ⋂ i : Fin N, {U : T m | U ∈ B i ↔ i ∈ I} := by
    ext U
    simp only [B,Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq]
    constructor
    · rintro ⟨a,b⟩
      refine ⟨a,fun i => ?_⟩
      rw [b,and_iff_right (show U ∈ A from a)]
    · rintro ⟨a,b⟩
      exact ⟨a,Finset.ext fun i => (and_iff_right a).symm.trans (b i)⟩
  rw [eq]
  exact (narrow_closed hn R).measurableSet.inter (MeasurableSet.iInter mc)

end OPAC038.Shift

