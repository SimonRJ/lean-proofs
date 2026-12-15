import AllRareSampleBase
import ShiftAverage

/-! Construct a fitted sample meeting any prescribed rejection budget
as well as independent lower bounds for its size and scale index. -/
noncomputable section
open Real Finset
namespace OPAC038.Tilt.Sweep
open Singletons

open Growth Layout

theorem rare_sample_of
    (tail : ∀ d : ℕ, (∑ x ∈ Finset.univ.filter (fun x : Box (width d) => reject d (decode x) = true),
      law (scale d) x) ≤ 1/(2000*((d:ℝ)+1)))
    (k : ℕ) (hk : 1000 ≤ k) (A B : ℕ) :
    ∃ a : Shift.Sample, B ≤ a.n ∧ A ≤ a.u ∧
      k*((columns a.n).filter (reject (index a.u))).length ≤ p a.n := by
  let u := 64 + Saddle.threshold + A + B + k
  have hu : Saddle.threshold ≤ u := by unfold u;omega
  have e : 64 ≤ index u ∧ 16*B ≤ index u ∧ k ≤ index u := by unfold index u;omega
  obtain ⟨n,M,S,rare⟩ := joint_choice e.1 hk e.2.2 (tail (index u))
  have b : B ≤ n := by
    have v := S.banded.1
    have t := (scale_big S.big).2
    have z := Nat.le_self_pow (by decide : 2 ≠ 0) (scale (index u))
    omega
  obtain ⟨L,g⟩ := recipe (Saddle.initial hu) S.toSampling
  obtain ⟨x,y,r⟩ := Layout.build S.toSampling (plan g (Saddle.analyticHeights hu S.toSampling g))
  exact ⟨⟨u,n,M,L,hu,S,g,x,y,r⟩,b,show A ≤ u by unfold u;omega,rare⟩

#print axioms rare_sample_of
end OPAC038.Tilt.Sweep
