import AllIntegralLift

/-! For the joint test there is no upper restriction on the fixed
point count. The only excluded profiles are those rejected by the
column tests or having no singleton. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled

variable {a : Sample} {f : ℕ → ℕ} {R : ℝ}


open Character Reflection EqualBlock

theorem accepted {a : Sample} {f : ℕ → ℕ}
    (hf : Profile a.n f) (one : 1 ≤ f 1) (ok : reject (index a.u) f = false) :
    Sweep.Admissible (index a.u) a.M f := by
  have h : 64 ≤ a.u := by have := a.h;unfold Saddle.threshold at this;omega
  have u := Sweep.paid h a.S.toSampling hf ok
  exact ⟨one,estimates a.S.toSampling f hf (Bool.or_eq_false_iff.mp ok).1,
    u,Pairs.product_bound h a.S.toSampling u⟩

theorem accepted_errors (ε : ℝ) (hε : 0 < ε) :
    ∃ m q : ℕ, ∀ a : Sample, m ≤ a.M → q ≤ a.u → ∀ f, Profile a.n f →
      1 ≤ f 1 → reject (index a.u) f = false → ∃ X : ℝ, 0 < X ∧
        |(A a.n a.row f:ℝ) - X| ≤ ε*X ∧
        |(B a.n a.row f:ℝ) - (rank a.row:ℝ)^2*(A a.n a.row f:ℝ)| ≤
          ε*√(a.n:ℝ)*X := by
  obtain ⟨m,q,H⟩ := free_errors ε hε
  exact ⟨m,q,fun a am aq f hf one ok => H a am aq f hf (accepted hf one ok)⟩

theorem accepted_ratios (ε : ℝ) (hε : 0 < ε) :
    ∃ m q : ℕ, ∀ a : Sample, m ≤ a.M → q ≤ a.u → ∀ f, Profile a.n f →
      1 ≤ f 1 → reject (index a.u) f = false →
        Limit.Ratios (A a.n a.row f) (B a.n a.row f) ((rank a.row:ℝ)^2) (ε*√(a.n:ℝ)) := by
  obtain ⟨m,q,H⟩ := free_ratios ε hε
  exact ⟨m,q,fun a am aq f hf one ok => H a am aq f hf (accepted hf one ok)⟩

#print axioms accepted
#print axioms accepted_errors
#print axioms accepted_ratios
end OPAC038.Torus.Iterated.Fitted.Outside
