import AllProfileDeformed

/-! All sufficiently large degrees, all accepted columns, every
positive-multiplicity power and every interblock comparison. The earlier
coordinate may move to either side of modulus one. -/
noncomputable section
open Filter Real Finset Topology MeasureTheory
namespace OPAC038.AllScale
open Tilt.ExactDegree Tilt.Arc Tilt.Comparison Tilt.Sweep
open Coupled Reduction WindowLaw Tilt.Layout
variable {γ D : ℝ} {e : ℕ → List ℕ}

theorem radial_window {d a w : ℝ} (hg : 0 < γ) (hu : γ < 1) (pd : 0 < d)
    (later : |a-d| ≤ d/4) (earlier : |w| ≤ tolerance γ*d/4) :
    d/2 ≤ a+w ∧ a+w ≤ 2*d ∧
      (1-tolerance γ)*(a+w) ≤ a-w ∧ a-w ≤ 2*d := by
  obtain ⟨l,u⟩ := abs_le.mp later
  obtain ⟨b,c⟩ := abs_le.mp earlier
  have p : 0 < tolerance γ := by unfold tolerance;linarith only [hu]
  have q : tolerance γ ≤ 1 := by unfold tolerance;linarith only [hg]
  have v := mul_le_mul_of_nonneg_right q pd.le
  have m : d/2 ≤ a+w := by linarith only [v,l,b]
  exact ⟨m,by linarith only [v,u,c,pd],
    by linarith only [mul_le_mul_of_nonneg_left m p.le,c],by linarith only [v,u,b,pd]⟩

theorem section_payment (hg : 0 < γ) (hu : γ < 1) (spec : Limit.SectionTwo γ e) (hd : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∃ t : List ℕ, Chain γ n (N n+B n) t ∧
    (∃ x y : ℕ, Hfirst n t ≤ y ∧ y < Hfirst n t + N n ∧
      e n = Fit.shape (N n) (B n) x y (expand (rest n t))) ∧
    ∀ f, Profile n f → rejected n f = false →
    ∀ (laws : Labels n t → Measure ℂ) [∀ i, IsProbabilityMeasure (laws i)],
    (∀ i, ∀ᵐ y ∂laws i, ‖y‖ ≤ D) → ∀ u : Labels n t → Disk D, ‖u‖ ≤ 1/8 →
    ∀ i : Fin (B n :: t).length, let d := depth n (t.length+1) (i.val+1)
    ∀ a w : ℝ, |a-d| ≤ d/4 → |w| ≤ tolerance γ*d/4 →
    ∀ z : Tilt.Arc.C, weylLog z (exp (-(a-w))) + paymentFactor (tolerance γ) *
      (V z d + M n/(before n t i:ℝ)^2 * Tilt.Sweep.U z d) ≤
        deficit z (exp (-(a+w))) f (deformed n t (e n) f laws u) (lowEnd n) := by
  filter_upwards [ready hg hu,spec,section_pair hg hu spec,deformed_trace hg hu hd] with n h r p s
  obtain ⟨_,t,chain,x,y,lo,hi,g,_⟩ := r.1
  refine ⟨t,chain,⟨x,y,lo,hi,g⟩,?_⟩
  intro f hf ok laws _ supp u bu i d a w later earlier z
  have eq : rank (e n) = N n+B n+t.sum := by rw [g,chain_rank]
  have close := s t chain (e n) f hf ok laws supp u bu
  have pd : 0 < d := depth_pos h (by omega)
  obtain ⟨q,b,c,v⟩ := radial_window hg hu pd later earlier
  exact p t chain eq f hf ok _ close i _ _ q b c v z

#print axioms radial_window
#print axioms section_payment
end OPAC038.AllScale

