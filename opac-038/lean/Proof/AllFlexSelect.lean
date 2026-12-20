import AllIntegralVariableBase
import AllExactScaleBase

/-! A choice principle for filling every sufficiently large integer scale.
The proposed property P must be independent of the scale selection.
The onset in u may depend on the whole sequence of scales. -/
noncomputable section
open Filter Real Topology
namespace OPAC038.Tilt.ExactDegree

theorem length_atTop : Tendsto lengthScale atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [Limit.grow_sqrt.eventually (eventually_ge_atTop (2*(b:ℝ)))] with n hn
  have a : 2*(b:ℝ) ≤ √(n:ℝ) := hn
  exact_mod_cast (by linarith only [a,length_lower n] : (b:ℝ) ≤ lengthScale n)

/-- The overlap in successive integer blocks eventually covers any
scale, even after restriction to indices that are multiples of 4096. -/
theorem cover_large_scale (b y : ℕ) (hy : 2^(32768*(b+800)) ≤ y) :
    ∃ u ≥ b, 2^(8*Sweep.index u) ≤ y ∧ y ≤ 2^(8*Sweep.index u+Sweep.index u/100) := by
  let u := Nat.log 2 y / 32768
  have e := Nat.le_log_of_pow_le (by decide : 1 < 2) hy
  have l : b+800 ≤ u := by unfold u;omega
  have lo : 8*Sweep.index u ≤ Nat.log 2 y := by unfold Sweep.index u;omega
  have hi : Nat.log 2 y < 8*Sweep.index u+Sweep.index u/100 := by
    unfold Sweep.index u
    omega
  exact ⟨u,by omega,Nat.pow_le_of_le_log (ne_of_gt (lt_of_lt_of_le (by positivity) hy)) lo,
    (Nat.lt_pow_of_log_lt (by decide : 1 < 2) hi).le⟩

theorem select_on (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) (P : ℕ → Prop)
    (h : ∀ σ : ScaleData, ∀ᶠ u in atTop, ∀ n : ℕ, σ.scale (Sweep.index u) = L n → P n) :
    ∀ᶠ n in atTop, P n := by
  classical
  let bad (d n : ℕ) := 2^(8*d) ≤ L n ∧ L n ≤ 2^(8*d+d/100) ∧ ¬ P n
  have choose_scale (d : ℕ) : ∃ y : ℕ, 2^(8*d) ≤ y ∧ y ≤ 2^(8*d+d/100) ∧
      ((∃ n, bad d n) → ∃ n, y = L n ∧ ¬ P n) := by
    by_cases e : ∃ n, bad d n
    · obtain ⟨n,lo,hi,w⟩ := e
      exact ⟨L n,lo,hi,fun _ => ⟨n,rfl,w⟩⟩
    · exact ⟨2^(8*d),le_rfl,Nat.pow_le_pow_right (by decide) (by omega),
        fun z => (e z).elim⟩
  choose scale bounds using choose_scale
  let σ : ScaleData := ⟨scale,fun d => (bounds d).1,fun d => (bounds d).2.1⟩
  obtain ⟨b,H⟩ := eventually_atTop.1 (h σ)
  filter_upwards [hL.eventually (eventually_ge_atTop (2^(32768*(b+800))))] with n hn
  obtain ⟨u,hu,lo,hi⟩ := cover_large_scale b (L n) hn
  by_contra w
  obtain ⟨j,eq,v⟩ := (bounds (Sweep.index u)).2.2 ⟨n,lo,hi,w⟩
  exact v (H u hu j eq)

theorem select_uniform (P : ℕ → Prop)
    (h : ∀ σ : ScaleData, ∀ᶠ u in atTop, ∀ n : ℕ, σ.scale (Sweep.index u) = lengthScale n → P n) :
    ∀ᶠ n in atTop, P n :=
  select_on lengthScale length_atTop P h

#print axioms length_atTop
#print axioms cover_large_scale
#print axioms select_on
#print axioms select_uniform
end OPAC038.Tilt.ExactDegree
