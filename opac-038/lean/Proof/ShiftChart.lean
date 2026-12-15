import ShiftDepth

/-!
# The common-gate chart under the node-by-node displacement bounds

The later labels are allowed displacements proportional to their own
depths. The same hypotheses also ensure the global spread bounds and
the exact Laurent moments of the deformed torus.
-/
noncomputable section
open MeasureTheory Real Finset UnitAddTorus
namespace OPAC038.Shift
open Tilt Tilt.Sweep Torus Torus.Deformation Torus.Chart Torus.Spread Clipped Outlier
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

variable {N m n M u : ℕ} {R H : ℝ} {t : List ℕ}
    {F : Fin m → UnitAddCircle → ℂ} {L : NNReal}

theorem field_uniform (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (len : (N::t).sum = m) (hn : N ≤ m) (c : Cut R)
    (top : ∀ i : Fin N, ∀ z, ‖F (Fin.castLE hn i) z‖ ≤ R/1000000)
    (later : ∀ j z, ‖F (rear hn j) z‖ ≤ Pivot.depth M (N::t) (rear hn j) / (8*π))
    (i : Fin m) (z : UnitAddCircle) :
    ‖F i z‖ ≤ 1/8000 := by
  by_cases hi : i.val < N
  · have e : Fin.castLE hn (⟨i.val,hi⟩ : Fin N) = i := Fin.ext rfl
    rw [← e]
    exact (top _ _).trans (by linarith only [c.small])
  · let j : Fin (m-N) := ⟨i.val-N,by have := i.isLt;omega⟩
    have e : rear hn j = i := by
      apply Fin.ext
      change N+(i.val-N)=i.val
      omega
    have a := (Pivot.tiny h S (ks:=N::t) (i:=i) (by rw [len];exact i.isLt)).2
    have b := later j z
    rw [e] at b
    apply b.trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [a,TransportPhase.pi_one]

theorem clipped_chart (h : Saddle.threshold ≤ u) (S : Sampling (index u) n M)
    (len : (N::t).sum = m) (hn : N ≤ m) (npos : 0 < N) (c : Cut R)
    (top : ∀ i : Fin N, ∀ z, ‖F (Fin.castLE hn i) z‖ ≤ R/1000000)
    (later : ∀ j z, ‖F (rear hn j) z‖ ≤ Pivot.depth M (N::t) (rear hn j) / (8*π))
    (lip : ∀ i, LipschitzWith L (F i)) :
    ∃ Q : Param m, Q.radius = Mollify.shifted (Mollify.field hn R F) (Pivot.base M (N::t)) ∧
      Q.jac = Mollify.derivDet (Mollify.field hn R F) ∧
      (∀ U, ‖Q.jac U‖ ≤ (1+2*(16/R*(1/8000)+17/4*L))^m) ∧
      (∀ U, Near Q U 9) ∧ (∀ U ∈ Pivot.core m, Near Q U (1/400)) ∧
      (∀ e, (∫ U, mon (Q.radius U) e U * Q.jac U) = (Character.delta m e:ℂ)) ∧
      (∀ U p j, ‖laterNodes hn (Q.radius U) U p j‖ ≤ exp (-(3*(M:ℝ)^(-(2:ℝ)/3)/4))) := by
  have small : ‖turn‖*(1/8000) ≤ 1/1000 := by
    rw [turn_size]
    linarith only [Real.pi_le_four]
  obtain ⟨Q,radial,det,bound,glob,near⟩ := Mollify.field_chart h S len hn npos c
    (field_uniform h S len hn c top later) lip small
  refine ⟨Q,radial,det,bound,glob,near,Q.moments,?_⟩
  intro U p j
  rw [radial]
  exact later_depth S hn len R F U p later j

end OPAC038.Shift
