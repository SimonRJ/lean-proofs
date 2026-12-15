import AllSequence
import AllFlexDiagonal
import AllTypical
import LimitContour

/-! For the rows of Section 2, a sequential criterion suffices. The
exceptional set is explicit and independent of the row. The contour
need only work at a fixed tolerance on each single sequence of columns. -/
noncomputable section
open Real Filter Topology
namespace OPAC038.Limit
open Singletons WindowLaw Reduction SignCharacter

open Character Torus Torus.Iterated EqualBlock Reflection
open MeasureTheory UnitAddTorus Tilt.ExactDegree
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb
variable {e : ℕ → List ℕ} {γ x : ℝ}

theorem Asymptotic.uniform (h : Asymptotic e x) : UniformComparison e := by
  obtain ⟨bad,ε,hb,he,H⟩ := h.comparison
  have s := he.abs.const_mul 2
  rw [abs_zero,mul_zero] at s
  refine ⟨bad,fun n => 2*|ε n|,hb,s,?_⟩
  filter_upwards [H] with n hn
  intro f hf ok
  obtain ⟨one,r⟩ := hn f hf ok
  obtain ⟨p,b⟩ := r.cancel (by positivity)
  refine ⟨one,(A n (e n) f:ℝ),p,?_,?_⟩
  · rw [sub_self,abs_zero]
    exact mul_nonneg (abs_nonneg _) p.le
  rw [abs_of_nonneg (show 0 ≤ 2*|ε n| by positivity),mul_assoc 2]
  exact b

def ChartAt (n : ℕ) (row : List ℕ) (f : P) (η : ℝ) : Prop :=
  ∃ (ks : List ℕ) (i j : ℕ) (D : Stage.Param (T i × T j) (rank row))
    (C : Set (T i × T j)) (X : ℝ),
    ks.sum = rank row ∧ matchesAt (target row) 0 ks ∧
    Relative (Stage.density n f row ks D) (Stage.pair D) C X ((rank row:ℝ)^2) η

def SequentialCharts (e : ℕ → List ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ f : ℕ → P, ∀ᶠ n in atTop,
    Profile n (f n) → rejected n (f n) = false → ChartAt n (e n) (f n) η

theorem uniform_at (h : SequentialCharts e) (η : ℝ) (hp : 0 < η) :
    ∀ᶠ n in atTop, ∀ f, Profile n f → rejected n f = false → ChartAt n (e n) f η := by
  classical
  let Q (n : ℕ) (f : P) := Profile n f → rejected n f = false → ChartAt n (e n) f η
  have aux (n : ℕ) : ∃ f : P, Q n f → ∀ g, Q n g := by
    by_cases q : ∀ g, Q n g
    · exact ⟨fun _ => 0,fun _ => q⟩
    obtain ⟨g,t⟩ := not_forall.mp q
    exact ⟨g,fun a => (t a).elim⟩
  choose f r using aux
  exact (h η hp f).mono r

theorem charts_of_sequences (hg : 0 < γ) (hu : γ < 1) (a : SectionTwo γ e)
    (h : SequentialCharts e) : Charts e (γ/alpha) := by
  let Q (n : ℕ) (η : ℝ) (row : List ℕ) :=
    row = e n ∧ ∀ f, Profile n f → rejected n f = false → ChartAt n row f η
  have v (η : ℝ) (p : 0 < η) : ∀ᶠ n in atTop, ∃ row, Q n η row :=
    (uniform_at h η p).mono fun n u => ⟨e n,rfl,u⟩
  obtain ⟨η,r,small,hc⟩ := choose_rows Q v
  refine ⟨a.mono fun _ s => s.2.1,a.mono fun _ s => s.2.2,
    AllScale.rank_asymptotic hg hu (a.mono fun _ s => s.1),rejected,η,null_fraction,small,?_⟩
  filter_upwards [hc] with n hn
  intro f hf ok
  refine ⟨(clean f ok).1,?_⟩
  rw [abs_of_pos hn.1]
  have b := hn.2.2 f hf ok
  rw [hn.2.1] at b
  exact b

theorem proposition_two_of_sequences
    (h : ∀ γ : ℝ, 0 < γ → γ < 1 → ∀ e, SectionTwo γ e → SequentialCharts e) :
    PropositionTwo := by
  intro γ hg hu
  obtain ⟨e,a,_⟩ := boundary_rows γ hg hu
  exact ⟨e,a,(charts_of_sequences hg hu a (h _ hg hu _ a)).asymptotic.uniform⟩

#print axioms Asymptotic.uniform
#print axioms proposition_two_of_sequences
end OPAC038.Limit
