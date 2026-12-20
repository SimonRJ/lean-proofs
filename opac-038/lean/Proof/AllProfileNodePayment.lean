import AllProfileNode

/-! Interblock payment with the actual deformed power sums and the
actual displaced node moduli. No rank, width, trace, separation or band
condition remains to be supplied by the caller. -/
noncomputable section
open Filter Real Finset Topology MeasureTheory
namespace OPAC038.AllScale
open Tilt.ExactDegree Tilt.Arc Tilt.Comparison Tilt.Sweep
open Coupled Reduction WindowLaw Tilt.Layout
variable {γ D : ℝ} {e : ℕ → List ℕ}

theorem node_payment (hg : 0 < γ) (hu : γ < 1) (spec : Limit.SectionTwo γ e) (hd : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∃ t : List ℕ, Chain γ n (N n+B n) t ∧
    (∃ x y : ℕ, Hfirst n t ≤ y ∧ y < Hfirst n t + N n ∧
      e n = Fit.shape (N n) (B n) x y (expand (rest n t))) ∧
    ∀ f, Profile n f → rejected n f = false →
    ∀ (laws : Labels n t → Measure ℂ) [∀ i, IsProbabilityMeasure (laws i)],
    (∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ D) →
    ∀ u v : Labels n t → Disk D, ‖u‖ ≤ 1/8 → ‖v‖ ≤ 1/8 →
    ∀ i : Fin (B n :: t).length, ∀ j : Labels n t, j < i.succ →
    ∀ x y : ℂ, ‖x‖ ≤ D → ‖y‖ ≤ D →
    let s := source n t (e n) f
    let d := s.depth i.succ
    let a := nodeDepth s v i.succ x
    let w := nodeDepth s v j y
    ∀ z : Tilt.Arc.C, weylLog z (exp (-(a-w))) + paymentFactor (tolerance γ) *
      (V z d + M n/(s.previous i.succ)^2 * Tilt.Sweep.U z d) ≤
        deficit z (exp (-(a+w))) f (deformed n t (e n) f laws u) (lowEnd n) := by
  filter_upwards [section_payment hg hu spec hd,node_bounds hg hu hd] with n h b
  obtain ⟨t,chain,shape,p⟩ := h
  refine ⟨t,chain,shape,?_⟩
  intro f hf ok laws _ supp u v bu bv i j lt x y hx hy s d a w z
  obtain ⟨l,m⟩ := b t chain (e n) f hf ok i j lt v bv x y hx hy
  have r : s.previous i.succ = (before n t i:ℝ) := prev _ _ _ _ _
  rw [r]
  exact p f hf ok laws supp u bu i a w l m z

#print axioms node_payment
end OPAC038.AllScale

