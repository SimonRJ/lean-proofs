import AllIntegralVariable
import AllIntegralVariableRank

/-! Uniform integral estimates for arbitrary tilt schedules. -/
noncomputable section
open Real
namespace OPAC038
open Tilt Tilt.Growth Tilt.Sweep Tilt.Layout WindowLaw Reduction

theorem comparison_at_scale (σ : Tilt.ScaleData) (ε : ℝ) (hε : 0 < ε) :
    ∃ m q : ℕ, ∀ u n M : ℕ, m ≤ M → q ≤ u → Tilt.Flex.Sampling σ (index u) n M →
      ∃ row : List ℕ, Valid n row ∧ row.getLast? = some 1 ∧
        16*M ≤ 25*(rank row * rank row) ∧ 200*(rank row)^2 ≤ 129*M ∧
        (rank row:ℝ) ≤ (1+Growth.step M)*(4/5*√(M:ℝ))+1 ∧
        ∀ f, Profile n f → Tilt.Flex.Admissible σ (index u) M f →
          ∃ X : ℝ, 0 < X ∧ |(A n row f:ℝ) - X| ≤ ε*X ∧
            |(B n row f:ℝ) - (rank row:ℝ)^2*(A n row f:ℝ)| ≤ ε*√(n:ℝ)*X := by
  obtain ⟨m,q,H⟩ := Adapt.Torus.Iterated.Fitted.Outside.free_errors σ ε hε
  refine ⟨m,q+Saddle.threshold,?_⟩
  intro u n M hm hu d
  have big : Saddle.threshold ≤ u := by omega
  obtain ⟨t,g⟩ := Adapt.Tilt.Growth.recipe σ (Saddle.initial big) d
  let P := plan g (Adapt.Tilt.Saddle.analyticHeights σ big d g)
  obtain ⟨x,y,h⟩ := Adapt.Tilt.Layout.build σ d P
  let a := Adapt.Shift.Sample.mk σ u n M t big d g x y h
  exact ⟨P.row x y,h.valid,h.last,h.lower,
    Adapt.Torus.Iterated.Bands.sharp_rank σ a,VariableRank.plan_bound σ big d g _ h,
    H a hm (by change q ≤ u;omega)⟩

#print axioms comparison_at_scale
end OPAC038
