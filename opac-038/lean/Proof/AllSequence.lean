import AllComparison
import AllIntegralErrors
import AllScaleRows

/-! The two *different* degree quantifiers. First choose the exact rows
of Section 2 at every degree. Separately produce a sequence of existing
fitted samples with relative errors tending to zero uniformly in columns. -/
noncomputable section
open Real Filter Topology
namespace OPAC038.Limit
open Singletons WindowLaw Reduction SignCharacter

open Tilt Tilt.Sweep Torus.Iterated.Fitted Torus.Iterated.Fitted.Outside

theorem boundary_rows (γ : ℝ) (hp : 0 < γ) (hi : γ < 1) :
    ∃ e : ℕ → List ℕ, SectionTwo γ e ∧
      Tendsto (fun n => ((e n).length:ℝ) / (n:ℝ)^((1:ℝ)/4)) atTop (𝓝 (√(γ/alpha))) := by
  obtain ⟨e,h,_⟩ := AllScale.rows γ hp hi
  exact ⟨e,h,SectionTwo.length_limit h hp hi⟩

theorem cofinal_comparison :
    ∃ a : ℕ → Shift.Sample, Tendsto (fun k => (a k).n) atTop atTop ∧
      (∀ k, 534*p (a k).n ≤ 1000*(a k).profiles.length) ∧
      ∀ k f, Profile (a k).n f → Sweep.Regular (index (a k).u) (a k).M f →
        CentralComparison (a k).n (a k).row f (1/((k:ℝ)+1)) := by
  have step (k : ℕ) : ∃ a : Shift.Sample, k ≤ a.n ∧
      534*p a.n ≤ 1000*a.profiles.length ∧ ∀ f, Profile a.n f →
      Sweep.Regular (index a.u) a.M f → CentralComparison a.n a.row f (1/((k:ℝ)+1)) := by
    have ht : 0 < 1/((k:ℝ)+1) := by positivity
    obtain ⟨m,q,G⟩ := small_errors _ ht
    obtain ⟨a,hn,hu,_,mass,_,_⟩ := calibrated_samples 1 one_pos (max k (m*m+m+1)) q
    have am : m ≤ a.M := by
      by_contra! bad
      have hs := a.S.toSampling.upperSquare
      have u := Nat.mul_le_mul bad.le bad.le
      omega
    refine ⟨a,(le_max_left _ _).trans hn,mass,?_⟩
    intro f hf reg
    unfold CentralComparison
    rw [abs_of_pos ht]
    exact G a am hu f hf reg
  choose a h using step
  exact ⟨a,tendsto_atTop_mono (fun k => (h k).1) tendsto_id,
    fun k => (h k).2.1,fun k => (h k).2.2⟩

#print axioms boundary_rows
#print axioms cofinal_comparison
end OPAC038.Limit
