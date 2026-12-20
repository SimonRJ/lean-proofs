import QuantAverageCore

/-! Off-diagonal estimate for removing the trace denominators. -/
noncomputable section
open Real Finset MeasureTheory
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Moments WindowLaw Coupled Spin FittedReference

variable {a : Sample} {f : ℕ → ℕ} {B : ℝ}
theorem fitted_avg_pair (h : (fittedSource a f).Hierarchy B)
    (i : Index a) (z : ℂ) (hz : ‖z‖ ≤ B) (j : Index a) (μ : Index a → Measure ℂ)
    [∀ i, IsProbabilityMeasure (μ i)] (hy : ∀ᵐ y ∂μ j, ‖y‖ ≤ B)
    (p : ↥(powers a f)) :
    let s := fittedSource a f
    ‖s.A p i z‖ * ‖s.avgA μ p j‖ ≤ (2*(B+1))^2 * |s.width i| * |s.width j| *
      (s.frequency p:ℝ)^2 * Real.exp (-(s.frequency p:ℝ)*s.depth (max i j)/4) := by
  let s := fittedSource a f
  have dp (k : Index a) : 0 ≤ s.depth k := by
    by_cases hk : k = s.top
    · rw [hk,h.topZero]
    exact (h.depth k hk).le
  have de : s.depth (max i j) ≤ s.depth i + s.depth j := by
    rcases le_total i j with a|b
    · rw [max_eq_right a];exact le_add_of_nonneg_left (dp i)
    rw [max_eq_left b];exact le_add_of_nonneg_right (dp j)
  have k := Nat.cast_nonneg (α:=ℝ) (s.frequency p)
  have be := h.nonneg
  have ex : Real.exp (-(s.frequency p:ℝ)*s.depth i/4) *
      Real.exp (-(s.frequency p:ℝ)*s.depth j/4) ≤
      Real.exp (-(s.frequency p:ℝ)*s.depth (max i j)/4) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left de k]
  dsimp only
  refine (mul_le_mul (fitted_A h p i hz) (s.avgA_le μ p j hy (fun y b => fitted_A h p j b)) (norm_nonneg _)
    ((norm_nonneg _).trans (fitted_A h p i hz))).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left ex (by positivity :
    0 ≤ (2*(B+1))^2 * |s.width i| * |s.width j| * (s.frequency p:ℝ)^2))
  exact le_of_eq (by dsimp only [s]; ring)


set_option maxHeartbeats 900000 in
theorem average_cross (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        let s := fittedSource a f
        ∀ (u : Index a → Disk R), ‖u‖ ≤ 1/8 →
        ∀ i z, ‖z‖ ≤ 40*R → ∀ j, i ≠ j →
        ‖∑ k, s.priced (laws a R) u k i z j‖ ≤ 1/(64*(blocks a:ℝ)) := by
  have hr : 1 ≤ R := by linarith
  let C := 2*(40*R+1)
  have cp : 0 < C := by unfold C; linarith
  obtain ⟨m₁,H₁⟩ := fitted_hierarchy R hr
  obtain ⟨m₂,H₂⟩ := fitted_hierarchy (40*R) (by linarith)
  obtain ⟨m₃,H₃⟩ := fitted_gap (by positivity : 0 < 4096*650*(2*C)^2) 14
  refine ⟨m₁+m₂+m₃,?_⟩
  intro a am bd f hf reg s u bu i z hz j ne
  letI : ∀ i, IsProbabilityMeasure (laws a R i) := prob a hr
  have h₁ : s.Hierarchy R := H₁ a (by omega) bd f hf reg
  have h₂ : s.Hierarchy (40*R) := H₂ a (by omega) bd f hf reg
  have lt : min i j < max i j := by
    rcases lt_or_gt_of_ne ne with l|l
    · rwa [min_eq_left l.le,max_eq_right l.le]
    rwa [min_eq_right l.le,max_eq_left l.le]
  have gt : max i j ≠ s.top := ne_of_gt ((first_le a (min i j)).trans_lt lt)
  have dp := h₂.depth (max i j) gt
  have wb : |s.width (max i j)| ≤ s.depth (max i j) := by
    have ha := h₂.widths (max i j) gt
    unfold FiniteSource.amplitude at ha
    linarith only [ha,dp,mul_nonneg (abs_nonneg (s.width (max i j))) h₂.nonneg]
  have ni : 0 < (s.size i:ℝ) := by
    have l : 16 ≤ s.size i := a.all_large (List.get_mem a.ks i)
    exact_mod_cast (show 0 < s.size i by omega)
  have bp : 0 < (blocks a:ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (first a).isLt : 0 < blocks a)
  have b := s.priced_cross (laws a R) u dp (Nat.cast_nonneg (α:=ℝ) (cutoff (index a.u)))
    (fitted_injective a f) (fitted_column_cap reg) i z j ni
    (h₁.lower _ (support a hr) u bu)
    (fitted_avg_pair h₂ i z hz j (laws a R) ((support a hr j).mono (fun y hy => by linarith)))
  have gap := (H₃ a (by omega) f hf reg (min i j) (max i j) lt).1
  have cost : (s.size i:ℝ)^2 * (4*‖∑ k, s.priced (laws a R) u k i z j‖) ≤
      256*(cutoff (index a.u):ℝ)*(2*C)^2*|s.width (min i j)| * |s.width (max i j)|/s.depth (max i j)^2 := by
    have eq : |s.width (min i j)| * |s.width (max i j)| = |s.width i| * |s.width j| := by
      rcases le_total i j with l|l
      · rw [min_eq_left l,max_eq_right l]
      rw [min_eq_right l,max_eq_left l,mul_comm]
    rw [mul_assoc _ |s.width (min i j)|,eq]
    convert mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 4) using 1 <;> (try unfold C) <;> ring
  have t := sec_price (Nat.cast_nonneg (α:=ℝ) a.M) (by linarith only [a.large])
    ni bp dp (abs_nonneg _) (abs_nonneg _) (gap_cutoff a) (gap_blocks a) (gap_size a f i) gap wb cost
  rw [show 1/(64*(blocks a:ℝ)) = 1/(16*(blocks a:ℝ))/4 by field_simp;ring]
  linarith only [t]

#print axioms average_cross

end OPAC038.Torus.Iterated.Fitted.Outside
