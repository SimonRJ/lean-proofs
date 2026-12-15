import AllConditioning
import AllProfileLower
import AllProfileOnes

/-! The law of a prescribed degree has at least inverse-polynomial mass. -/
noncomputable section
open Real Finset Filter Topology
namespace OPAC038.Tilt.ExactDegree
open Singletons
variable {N L n : ℕ}

theorem conditioning :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      c / ((n:ℝ)+1)^4096 ≤ (p n:ℝ) *
        (Z (lengthScale n) n * exp (-((n:ℝ)/lengthScale n))) := by
  obtain ⟨c,hc,h⟩ := AllProfile.partition_lower
  exact ⟨c*exp (-(Limit.alpha^2)),by positivity, fun n hn => mass_lower hc hn (h n)⟩

theorem divide_mass (d : ℕ) {c t v u w : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hv : 0 ≤ v) (hu : 0 < u) (small : v*w*t^(d+1) ≤ 1)
    (large : c/t^d ≤ u*w) : v/u ≤ (1/c)/t := by
  rw [show (1/c)/t = 1/(c*t) by field_simp,div_le_div_iff₀ hu (by positivity)]
  have e := (div_le_iff₀ (by positivity : 0 < t^d)).mp large
  calc
    _ ≤ v*((u*w*t^d)*t) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e ht.le) hv
    _ = v*w*t^(d+1)*u := by rw [pow_succ];ring
    _ ≤ 1*u := mul_le_mul_of_nonneg_right small hu.le

theorem rare_of_weighted (bad : ℕ → (ℕ → ℕ) → Bool)
    (h : ∀ᶠ n : ℕ in atTop,
      (((columns n).filter (bad n)).length:ℝ) *
        (Z (lengthScale n) n * exp (-((n:ℝ)/lengthScale n))) * ((n:ℝ)+1)^4097 ≤ 1) :
    Tendsto (Limit.badShare bad) atTop (𝓝 0) := by
  obtain ⟨c,hc,H⟩ := conditioning
  have g : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n : ℕ => (1/c) / ((n:ℝ)+1)) atTop (𝓝 0) from tendsto_const_nhds.div_atTop g)
  · filter_upwards with n
    unfold Limit.badShare Limit.pct
    positivity
  · filter_upwards [h,eventually_gt_atTop 0] with n hn np
    exact divide_mass 4096 hc (by positivity) (Nat.cast_nonneg _) (Limit.positive_p n) hn (H n np)

#print axioms conditioning
#print axioms rare_of_weighted
end OPAC038.Tilt.ExactDegree
