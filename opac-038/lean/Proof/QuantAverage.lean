import QuantAverageDiagonal
import QuantAverageCross
import QuantScalarTaylor
import QuantPairBase

/-! Removing the exact trace denominators, with a separate allocation
to the block itself and to all other blocks together. -/
noncomputable section
open MeasureTheory Finset UnitAddTorus Real Metric
namespace OPAC038.Torus.Iterated.Fitted.Outside
open Shift Stage.ClippedProduct Stage.Volume Spin Compact.Slice
open Tilt Tilt.Sweep Tilt.Growth WindowLaw
attribute [local instance] Real.fact_zero_lt_one circleMeasure circleProb

open Coupled FittedReference
variable {a : Sample} {f : ℕ → ℕ}

theorem later_denominator (R : ℝ) (hR : 10^6 ≤ R) :
    ∃ m : ℕ, ∀ a : Sample, m ≤ a.M → 200*(WindowLaw.rank a.row)^2 ≤ 129*a.M →
      ∀ f, Profile a.n f → Sweep.Regular (index a.u) a.M f →
        ∀ (i : Index a), i ≠ first a → ∀ z : ℂ, ‖z‖ ≤ 40*R →
          let s := fittedSource a f
          ‖(∑ k, s.num k i z / s.P (laws a R) (0 : Index a → Disk R) k) -
            (∑ k, s.num k i z)‖ ≤ 1/32 := by
  have hr : 1 ≤ R := by linarith
  obtain ⟨m₁,h₁⟩ := average_diagonal R hR
  obtain ⟨m₂,h₂⟩ := average_cross R hR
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
      (if i=j then 1/64 else 0) + 1/(64*(blocks a:ℝ)) := by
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
  change 1/64 + (blocks a:ℝ) * (1/(64 * (blocks a:ℝ))) ≤ 1/32
  rw [show (blocks a:ℝ)*(1/(64*(blocks a:ℝ)))=1/64 by field_simp;ring]
  norm_num

theorem later_power_jet (R : ℝ) (hR : 10^6 ≤ R) : LaterPowerJet R := by
  obtain ⟨m,h⟩ := later_denominator R hR
  obtain ⟨n,k⟩ := powerJet_taylor R hR
  refine ⟨m+n,?_⟩
  intro a hm bd f hf reg i z hz
  have t := h a (by omega) bd f hf reg i.succ (Fin.succ_ne_zero _) z hz
  have q := k a (by omega) f hf reg i z hz
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add t q).trans (by norm_num))

#print axioms later_denominator
#print axioms later_power_jet
end OPAC038.Torus.Iterated.Fitted.Outside

