import QuantAverage
import QuantMixedPair

/-! Carry an extra power of the logarithmic scale through the block
sum. The uniform threshold does not depend on the chosen later block. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

open Tilt.Moments
set_option maxHeartbeats 900000 in
theorem average_cross_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        let s := fittedSource a f
        ∀ (u : Index a → Disk R), ‖u‖ ≤ 1/8 →
        ∀ i z, ‖z‖ ≤ 40*R → ∀ j, i ≠ j →
        ‖∑ k, s.priced (laws a R) u k i z j‖ ≤ step a.M/(blocks a:ℝ) := by
  have hr : 1 ≤ R := by linarith
  let C := 2*(40*R+1)
  have cp : 0 < C := by unfold C; linarith
  obtain ⟨m₁,H₁⟩ := fitted_hierarchy R hr
  obtain ⟨m₂,H₂⟩ := fitted_hierarchy (40*R) (by linarith)
  obtain ⟨m₃,H₃⟩ := fitted_gap (by positivity : 0 < 4096*650*C^2) 16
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
  let T := Saddle.T a.M
  have gap : 4096*650*(C*T)^2*T^14*|s.width (min i j)| ≤ s.depth (max i j) := by
    have e : 4096*650*C^2*T^16*|s.width (min i j)| ≤ s.depth (max i j) :=
      (H₃ a (by omega) f hf reg (min i j) (max i j) lt).1
    exact le_trans (le_of_eq (by ring)) e
  have cost : (s.size i:ℝ)^2 * (T^2*‖∑ k, s.priced (laws a R) u k i z j‖) ≤
      256*(cutoff (index a.u):ℝ)*(C*T)^2*|s.width (min i j)| * |s.width (max i j)|/s.depth (max i j)^2 := by
    have eq : |s.width (min i j)| * |s.width (max i j)| = |s.width i| * |s.width j| := by
      rcases le_total i j with l|l
      · rw [min_eq_left l,max_eq_right l]
      rw [min_eq_right l,max_eq_left l,mul_comm]
    rw [mul_assoc _ |s.width (min i j)|,eq]
    convert mul_le_mul_of_nonneg_left b (sq_nonneg T) using 1 <;> (try unfold C) <;> ring
  have t := sec_price (Nat.cast_nonneg (α:=ℝ) a.M) (by linarith only [a.large])
    ni bp dp (abs_nonneg _) (abs_nonneg _) (gap_cutoff a) (gap_blocks a) (gap_size a f i) gap wb cost
  have tp : 0 < T := by unfold T;linarith only [a.large]
  have r := step_small (Saddle.initial a.h) a.S.toSampling
  have aux : 1 ≤ T^2 * step a.M := by
    obtain ⟨hc,he,hw⟩ := Saddle.cube_facts (Saddle.large a.h a.S.toSampling)
    have xx : Saddle.cube a.M ≤ T^2 := by
      unfold T
      rw [← he,← pow_mul]
      exact le_self_pow₀ (by linarith only [hc]) (by decide)
    rw [← hw,mul_comm (step a.M)]
    exact mul_le_mul_of_nonneg_right xx r.1.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < T^2)
  rw [← mul_div_assoc]
  exact t.trans ((one_div_le_one_div_of_le bp (by linarith only [bp] : (blocks a:ℝ) ≤ 16*blocks a)).trans
    (div_le_div_of_nonneg_right aux bp.le))

theorem average_diagonal_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        let s := fittedSource a f
        ∀ (u : Index a → Disk R), ‖u‖ ≤ 1/8 →
          ∀ i : Index a, i ≠ first a → ∀ z : ℂ, ‖z‖ ≤ 40*R →
            ‖∑ k, s.priced (laws a R) u k i z i‖ ≤ 80000*(40*R+1)^2 * step a.M := by
  obtain ⟨m₁,h₁⟩ := fitted_safe R hR
  obtain ⟨m₂,h₂⟩ := fitted_hierarchy (40*R) (by linarith)
  refine ⟨m₁+m₂,?_⟩
  intro a hm bd f hf reg
  dsimp only
  intro u hu i hi z hz
  change Fin (a.tail.length+1) at i
  induction i using Fin.cases with
  | zero => exact False.elim (hi rfl)
  | succ i =>
    have hl := average_step bd reg (h₁ a (by omega) bd f hf reg)
      (h₂ a (by omega) bd f hf reg) u hu i hz
    exact hl


theorem later_denominator_rate (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ (i : Index a), i ≠ first a → ∀ z : ℂ, ‖z‖ ≤ 40*R →
          let s := fittedSource a f
          ‖(∑ k, s.num k i z / s.P (laws a R) (0 : Index a → Disk R) k) -
            (∑ k, s.num k i z)‖ ≤ (80000*(40*R+1)^2 + 1) * step a.M := by
  have hr : 1 ≤ R := by linarith
  obtain ⟨m₁,h₁⟩ := average_diagonal_rate R hR
  obtain ⟨m₂,h₂⟩ := average_cross_rate R hR
  obtain ⟨m₃,h₃⟩ := fitted_hierarchy R hr
  refine ⟨m₁+m₂+m₃,?_⟩
  intro a hm bd f hf reg i ni z hz s
  letI : ∀ j, IsProbabilityMeasure (laws a R j) := prob a hr
  let u : Index a → Disk R := 0
  have hu : ‖u‖ ≤ 1/8 := by simp [u]
  have nz (k) : s.P (laws a R) u k ≠ 0 := by
    have e := (h₃ a (by omega) bd f hf reg).lower (laws a R) (support a hr) u hu k
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) e)
  rw [s.priced_sum (laws a R) i z nz]
  have p (j : Index a) : ‖∑ k, s.priced (laws a R) u k i z j‖ ≤
      (if i=j then 80000*(40*R+1)^2 * step a.M else 0) + step a.M/(blocks a:ℝ) := by
    have st := (step_small (Saddle.initial a.h) a.S.toSampling).1
    by_cases e : i = j
    · subst j
      rw [if_pos rfl]
      exact (h₁ a (by omega) bd f hf reg u hu i ni z hz).trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg e,zero_add]
      exact h₂ a (by omega) bd f hf reg u hu i z hz j e
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => p j)).trans ?_)
  have bp : 0 < (blocks a:ℝ) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (first a).isLt : 0 < blocks a)
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change 80000*(40*R+1)^2 * step a.M + (blocks a:ℝ) * (step a.M/(blocks a:ℝ)) ≤ _
  rw [mul_div_cancel₀ _ bp.ne',add_mul,one_mul]

#print axioms average_cross_rate
#print axioms later_denominator_rate
end OPAC038.Torus.Iterated.Fitted.Outside

