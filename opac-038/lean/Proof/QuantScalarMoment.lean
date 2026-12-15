import QuantScalar

/-! Transfer from the ideal moments to the actual renormalised
later weights. The two errors are each charged half the tolerance. -/
noncomputable section
open Real Finset
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Spin Tilt Tilt.Sweep Tilt.Growth WindowLaw Coupled

def IdealMoments : Prop :=
  ∀ {B : ℝ}, 0 < B → ∀ d : ℕ, ∃ m : ℕ, ∀ a : Sample, m ≤ a.M →
    ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ i : Fin a.tail.length, ∀ r : ℕ, r = 1 ∨ r = 2 →
      let s := fittedSource a f
      let p := laterRatio a i
      |(∑ k, (s.multiplicity k:ℝ) * frac p ((s.frequency k:ℝ)*laterDepth a i) *
        ((s.frequency k:ℝ)*laterDepth a i)^r) -
      (a.M:ℝ)/Saddle.alpha * (if r = 1 then log (1+p) else widthJ p)| ≤
        (a.M:ℝ)/(B*Saddle.T a.M^d)

def ScalarMoments : Prop :=
  ∀ {B : ℝ}, 0 < B → ∀ d : ℕ, ∃ m : ℕ, ∀ a : Sample, m ≤ a.M →
    ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
      ∀ i : Fin a.tail.length, ∀ r : ℕ, r = 1 ∨ r = 2 →
      let s := fittedSource a f
      let p := laterRatio a i
      |(∑ k, (s.multiplicity k:ℝ) * (s.realWeight k i.succ / s.aligned k) *
        ((s.frequency k:ℝ)*laterDepth a i)^r) -
      (a.M:ℝ)/Saddle.alpha * (if r = 1 then log (1+p) else widthJ p)| ≤
        (a.M:ℝ)/(B*Saddle.T a.M^d)

theorem scalar_moment (h : IdealMoments) : ScalarMoments := by
  intro B hB d
  obtain ⟨m₁,H₁⟩ := scalar_replace (by positivity : 0 < 2*B) d
  obtain ⟨m₂,H₂⟩ := h (by positivity : 0 < 2*B) d
  refine ⟨m₁+m₂,?_⟩
  intro a am f hf reg i r hr
  have q := H₁ a (by omega) f hf reg i r (by omega) (by omega)
  have w := H₂ a (by omega) f hf reg i r hr
  let s := fittedSource a f
  let t := ∑ k, (s.multiplicity k:ℝ) * frac (laterRatio a i) ((s.frequency k:ℝ)*laterDepth a i) *
    ((s.frequency k:ℝ)*laterDepth a i)^r
  dsimp only
  refine (abs_sub_le _ t _).trans ((add_le_add q w).trans_eq ?_)
  have tp : 0 < Saddle.T a.M := by linarith only [a.large]
  field_simp
  <;> ring

#print axioms scalar_moment
end OPAC038.Torus.Iterated.Fitted.Outside

