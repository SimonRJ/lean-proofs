import SpinDecay

/-! Scale separation suffices for the mixed power logarithms. We do
not postulate a pairwise bound on any weighted sum. For i<j we only
need the exponential damping on the j side. -/
noncomputable section
open Finset Real
namespace OPAC038.Torus.Iterated.Fitted.Spin
variable {ι : Type} [LinearOrder ι]
variable {I : Finset ι} {K : Finset ℕ} {z : ℕ → ι → ℂ}
variable {b : ℕ → ℝ} {d u Y : ι → ℝ} {H δ : ℝ}

structure Damp (I : Finset ι) (K : Finset ℕ) (z : ℕ → ι → ℂ) (b : ℕ → ℝ)
    (d u Y : ι → ℝ) (H δ : ℝ) : Prop where
  hH : 0 ≤ H
  hδ : 0 ≤ δ
  depth : ∀ i ∈ I, 0 ≤ d i
  slope : ∀ i ∈ I, 0 ≤ u i
  fluct : ∀ i ∈ I, 0 ≤ Y i
  coeff : ∀ k ∈ K, 0 ≤ b k ∧ (k:ℝ)*b k ≤ H
  single : ∀ k ∈ K, ∀ i ∈ I,
     ‖z k i‖ ≤ u i * Y i * k * exp (-(k:ℝ) * d i / 2)
  geometry : ∀ i ∈ I, ∀ j ∈ I, i < j →
    0 < d j ∧ 16 * H * u i * u j ≤ δ * (d j)^2

namespace Damp
variable (h : Damp I K z b d u Y H δ)
include h

theorem cross {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (lt : i < j) :
    (∑ k ∈ K, b k * (‖z k i‖ * ‖z k j‖)) ≤ δ / 2 * ((Y i)^2 + (Y j)^2) := by
  have ui := h.slope i hi
  have uj := h.slope j hj
  have yi := h.fluct i hi
  have yj := h.fluct j hj
  have hp := h.hH
  obtain ⟨pos,sep⟩ := h.geometry i hi j hj lt
  calc
    _ ≤ ∑ k ∈ K, H * (u i * Y i * (u j * Y j)) *
        (k * exp (-(k:ℝ) * d j / 2)) := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨bp,kb⟩ := h.coeff k hk
      have cap : ‖z k i‖ ≤ u i * Y i * k := by
        apply (h.single k hk i hi).trans
        apply mul_le_of_le_one_right (by positivity)
        rw [exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (h.depth i hi))
          (by norm_num)
      have both := mul_le_mul cap (h.single k hk j hj) (norm_nonneg _) (by positivity)
      apply (mul_le_mul_of_nonneg_left both bp).trans
      have v := mul_le_mul_of_nonneg_right kb
        (show 0 ≤ (u i * Y i * (u j * Y j)) * (k * exp (-(k:ℝ)*d j/2)) by positivity)
      convert v using 1 <;> ring
    _ ≤ H * (u i * Y i * (u j * Y j)) * (16 / (d j)^2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (decay_series K pos) (by positivity)
    _ = (16 * H * u i * u j / (d j)^2) * (Y i * Y j) := by ring
    _ ≤ δ * (Y i * Y j) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr sep) (by positivity)
    _ ≤ _ := by
      have t := mul_nonneg h.hδ (sq_nonneg (Y i - Y j))
      linarith only [t]

theorem mixed (small : ∀ k ∈ K, ∑ i ∈ I, ‖z k i‖ ≤ 1/2) :
    ‖∑ k ∈ K, (b k : ℂ) * logMix I (z k)‖ ≤
      (3/2) * (I.card * δ) * ∑ i ∈ I, (Y i)^2 := by
  refine logMix_from_pairs I K z b (fun k hk => (h.coeff k hk).1) small
    (fun i => (Y i)^2) (fun _ _ => sq_nonneg _) h.hδ ?_
  intro i hi j hj ne
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact h.cross hi hj lt
  · simp_rw [mul_comm ‖z _ i‖ ‖z _ j‖,add_comm (Y i ^ 2) (Y j ^ 2)]
    exact h.cross hj hi lt
end Damp

#print axioms Damp.cross
#print axioms Damp.mixed
end OPAC038.Torus.Iterated.Fitted.Spin

