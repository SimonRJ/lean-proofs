import AllIntegralBand

/-! Propagation from a selected degree to every degree in a prescribed
geometric band. This is an individual column assertion. There is no
claim about the number of columns passing the tests at each degree. -/
noncomputable section
open Real
namespace OPAC038
open Tilt Tilt.Growth Tilt.Sweep Tilt.Layout WindowLaw Reduction

theorem comparison_in_bands (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℕ, ∀ u : ℕ, q ≤ u → ∀ n : ℕ, Tilt.band (scale (index u)) n →
      ∃ (M : ℕ) (row : List ℕ), M*M ≤ n+M ∧ n ≤ M*M+M ∧
        Valid n row ∧ row.getLast? = some 1 ∧ 16*M ≤ 25*(rank row * rank row) ∧
        200*(rank row)^2 ≤ 129*M ∧
        ∀ f, Profile n f → 1 ≤ f 1 → reject (index u) f = false →
          ∃ X : ℝ, 0 < X ∧ |(A n row f:ℝ) - X| ≤ ε*X ∧
            |(B n row f:ℝ) - (rank row:ℝ)^2*(A n row f:ℝ)| ≤ ε*√(n:ℝ)*X := by
  obtain ⟨m,q,H⟩ := BandCopy.OPAC038.Torus.Iterated.Fitted.Outside.accepted_errors ε hε
  refine ⟨m+q+Saddle.threshold,?_⟩
  intro u hu n hn
  have big : Saddle.threshold ≤ u := by omega
  have enough : 64 ≤ index u := by unfold index;have := Saddle.initial big;omega
  obtain ⟨h₁,h₂⟩ := scale_big enough
  obtain ⟨M,l,r⟩ := nearest n
  obtain ⟨h₃,h₄,h₅⟩ := square_bounds h₁ hn l r
  have d : DegreeWindow (index u) n M := ⟨enough,hn,h₄,h₅,h₃,l,r⟩
  obtain ⟨t,g⟩ := BandCopy.OPAC038.Tilt.Growth.recipe (Saddle.initial big) d
  let P := plan g (BandCopy.OPAC038.Tilt.Saddle.analyticHeights big d g)
  obtain ⟨x,y,h⟩ := BandCopy.OPAC038.Tilt.Layout.build d P
  let a := BandCopy.OPAC038.Shift.Sample.mk u n M t big d g x y h
  have mm : m ≤ M := by unfold index at h₂ h₄;omega
  exact ⟨M,P.row x y,l,r,h.valid,h.last,h.lower,
    BandCopy.OPAC038.Torus.Iterated.Bands.sharp_rank a,H a mm (by change q ≤ u;omega)⟩

#print axioms comparison_in_bands
end OPAC038
