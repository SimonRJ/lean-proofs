import QuantCrossBound
import QuantCrossSum

/-!
# Off-diagonal power part of the actual fitted secant

The threshold precedes the sample and all regular profiles. The estimate
holds for two independent disk fields and on the entire radius-40R
spatial disk, with no assumption of smallness on the secant.
-/
noncomputable section
open Real Finset MeasureTheory
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Tilt Tilt.Sweep Tilt.Growth Tilt.Moments WindowLaw Coupled Spin FittedReference

set_option maxHeartbeats 900000 in
theorem fitted_secant_power (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        let s := fittedSource a f
        ∀ (u v : Index a → Disk R), ‖u‖ ≤ 1/8 → ‖v‖ ≤ 1/8 →
        ∀ i z, ‖z‖ ≤ 40*R → ∀ j y, ‖y‖ ≤ 40*R → i ≠ j →
        ‖∑ k, s.coeff (laws a R) u v k i z * s.A k j y‖ ≤ 1/(16*(blocks a:ℝ)) := by
  have hr : 1 ≤ R := by linarith
  let C := 2*(40*R+1)
  have cp : 0 < C := by unfold C; linarith
  obtain ⟨m₁,H₁⟩ := fitted_hierarchy R hr
  obtain ⟨m₂,H₂⟩ := fitted_hierarchy (40*R) (by linarith)
  obtain ⟨m₃,H₃⟩ := fitted_gap (by positivity : 0 < 4096*650*C^2) 14
  refine ⟨m₁+m₂+m₃,?_⟩
  intro a am bd f hf reg s u v bu bv i z hz j y hy ne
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
  have b := s.sec_sum (laws a R) u v dp (Nat.cast_nonneg (α:=ℝ) (cutoff (index a.u)))
    (fitted_injective a f) (fitted_column_cap reg) i z j y ni
    (h₁.lower _ (support a hr) u bu) (h₁.lower _ (support a hr) v bv)
    (fitted_A_pair h₂ i z hz j y hy)
  have gap := (H₃ a (by omega) f hf reg (min i j) (max i j) lt).1
  refine sec_price (Nat.cast_nonneg (α:=ℝ) a.M) (by linarith only [a.large])
    ni bp dp (abs_nonneg _) (abs_nonneg _) (gap_cutoff a) (gap_blocks a) (gap_size a f i) gap wb ?_
  have eq : |s.width (min i j)| * |s.width (max i j)| = |s.width i| * |s.width j| := by
    rcases le_total i j with l|l
    · rw [min_eq_left l,max_eq_right l]
    rw [min_eq_right l,max_eq_left l,mul_comm]
  refine b.trans_eq ?_
  rw [mul_assoc _ |s.width i|,mul_assoc _ |s.width (min i j)|,eq]

#print axioms fitted_secant_power

end OPAC038.Torus.Iterated.Fitted.Outside

