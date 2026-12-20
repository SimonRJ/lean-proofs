import OutsidePush

/-!
# The angular majorant when the entire top block is deleted

All angles have their full probability measure. The empty retained
vector belongs to the zero-dimensional cube, whose volume is one.
-/
noncomputable section
open MeasureTheory Finset Real UnitAddTorus
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Compact.Slice
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

def wideAngular (k : ℕ) (R u : ℝ) : T k → ℝ :=
  fun _ => ordinary k 0 k R u 0

theorem wideAngular_nn (k : ℕ) (R u : ℝ) (x : T k) : 0 ≤ wideAngular k R u x :=
  ordinary_nn _ _ _ _ _ _

theorem wideAngular_measurable (k : ℕ) (R u : ℝ) :
    Measurable (wideAngular k R u) := measurable_const

theorem zero_box (k : ℕ) (R u : ℝ) :
    (∫ z in cube 0 R, ordinary k 0 k R u z) = ordinary k 0 k R u 0 := by
  have eq : cube 0 R = (Set.univ : Set (Vector 0)) := by
    ext z
    rw [cube_iff]
    exact iff_of_true (fun i => Fin.elim0 i) (Set.mem_univ _)
  have full : (volume : Measure (Vector 0)) Set.univ = 1 := by
    change (volume : Measure (Fin 0 → ℝ)) Set.univ = 1
    rw [volume_pi,Measure.pi_univ]
    simp
  have const : ordinary k 0 k R u = fun _ => ordinary k 0 k R u 0 :=
    funext fun x => congrArg (ordinary k 0 k R u) (Subsingleton.elim x 0)
  conv_lhs => rw [eq,Measure.restrict_univ,const,integral_const,Measure.real,full,
    ENNReal.toReal_one,one_smul]

theorem wideAngular_bound {a : Sample} {k : ℕ} {R u : ℝ}
    (hk : k ∈ a.fittedPlan.ks) (pos : 1 ≤ k) (big : 10^6 ≤ R)
    (lo : 0 ≤ u) (hi : u ≤ 1/2304) :
    Integrable (wideAngular k R u) ∧ (∫ x, wideAngular k R u x) ≤
      exp (4*((k:ℝ)*k)) * boxMass k R := by
  have b := (box_control (a:=a) hk (Nat.zero_add k) pos big lo hi).estimate
  rw [zero_box] at b
  refine ⟨integrable_const _,?_⟩
  unfold wideAngular
  rw [integral_const,measureReal_univ_eq_one,one_smul]
  exact b

#print axioms zero_box
#print axioms wideAngular_bound
end OPAC038.Torus.Iterated.Fitted.Outside

