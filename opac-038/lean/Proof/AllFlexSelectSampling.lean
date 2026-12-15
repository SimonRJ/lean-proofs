import AllFlexSelect
import AllFlexMomentBase

/-! Transfer scale-uniform estimates to every large degree, preserving
the nearest-square choice and any prior eventual conditions on n. -/
noncomputable section
open Filter Real Topology
namespace OPAC038.Tilt.ExactDegree
open Sweep

theorem length_band (n : ℕ) : band (lengthScale n) n := by
  have t := pow_le_pow_left₀ (by positivity) (length_lower n) 2
  rw [div_pow,Real.sq_sqrt (by positivity)] at t
  have l : (n:ℝ) ≤ 8*(lengthScale n:ℝ)^2 := by linarith only [t,Nat.cast_nonneg (α:=ℝ) n]
  exact ⟨length_sq n,by exact_mod_cast l⟩

theorem sampling_of_length (σ : ScaleData) {d n M : ℕ} (h : 64 ≤ d)
    (eq : σ.scale d = lengthScale n) (lo : M*M ≤ n+M) (hi : n ≤ M*M+M) :
    Flex.Sampling σ d n M := by
  have b : band (σ.scale d) n := eq.symm ▸ length_band n
  obtain ⟨x,y,z⟩ := square_bounds (Flex.scale_big σ h).1 b lo hi
  exact ⟨h,b,y,z,x,lo,hi⟩

theorem eventually_at_scale (σ : ScaleData) {Q : ℕ → Prop} (h : ∀ᶠ n in atTop, Q n) :
    ∀ᶠ u in atTop, ∀ n : ℕ, σ.scale (index u) = lengthScale n → Q n := by
  obtain ⟨b,H⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (64+b)] with u hu
  intro n eq
  apply H
  have big := (Flex.scale_big σ (show 64 ≤ index u by unfold index;omega)).2
  rw [eq] at big
  unfold index at big
  have q := Nat.le_self_pow (by decide : 2 ≠ 0) (lengthScale n)
  have v := length_sq n
  omega

theorem select_sampling (P : ℕ → Prop)
    (h : ∀ σ : ScaleData, ∀ᶠ u in atTop, ∀ n M : ℕ, σ.scale (index u) = lengthScale n →
      Flex.Sampling σ (index u) n M → P n) :
    ∀ᶠ n in atTop, P n := by
  apply select_uniform P
  intro σ
  filter_upwards [h σ,eventually_ge_atTop (64:ℕ)] with u H hu
  intro n eq
  obtain ⟨M,lo,hi⟩ := nearest n
  exact H n M eq (sampling_of_length σ (by unfold index;omega) eq lo hi)

#print axioms length_band
#print axioms sampling_of_length
#print axioms eventually_at_scale
#print axioms select_sampling
end OPAC038.Tilt.ExactDegree
