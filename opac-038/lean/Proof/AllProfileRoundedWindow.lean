import AngularSurplus

/-! Cutoff and reciprocal band placement at a rounded mass. -/
noncomputable section
open Real Finset
namespace OPAC038.Tilt.ExactDegree.Rounded
open Sweep
variable {M : ℕ} {x t : ℝ}

def Window (M : ℕ) (t : ℝ) : Prop :=
  (M:ℝ)^(-(2:ℝ)/3)/2 ≤ t ∧ t ≤ 2*(M:ℝ)^(-(1:ℝ)/3)

theorem window_of_gap (one : 1 ≤ (M:ℝ)) (xl : -(2:ℝ)/3 ≤ x) (xh : x ≤ -(1:ℝ)/3)
    (lo : (M:ℝ)^x ≤ 2*t) (hi : t ≤ 2*(M:ℝ)^x) : Window M t := by
  exact ⟨by linarith only [rpow_le_rpow_of_exponent_le one xl,lo],
    hi.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le one xh) (by norm_num))⟩

theorem window_bounds (one : 1 ≤ (M:ℝ)) (large : 2000 ≤ (M:ℝ)^((1:ℝ)/3))
    (v : Window M t) :
    0 < t ∧ t ≤ 1/1000 ∧ 1 ≤ 2*t*(M:ℝ)^((2:ℝ)/3) ∧ t*(M:ℝ)^((1:ℝ)/3) ≤ 2 := by
  have m : 0 < (M:ℝ) := by linarith only [one]
  obtain ⟨lo,hi⟩ := v
  have p : 0 < t := lt_of_lt_of_le (by positivity) lo
  rw [neg_div,rpow_neg m.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at hi
  refine ⟨p,by linarith only [hi,mul_le_mul_of_nonneg_left large p.le],?_,hi⟩
  rw [neg_div,rpow_neg m.le] at lo
  apply (div_le_iff₀ (by positivity : 0 < (M:ℝ)^((2:ℝ)/3))).mp
  rw [one_div]
  linarith only [lo]

theorem band_cut (one : 1 ≤ (M:ℝ)) (large : 2000 ≤ (M:ℝ)^((1:ℝ)/3))
    (reach : 8*(M:ℝ)^((2:ℝ)/3) ≤ (standard M:ℝ)) (v : Window M t) :
    4*bandIndex t ≤ standard M ∧ 1/2 ≤ (bandIndex t:ℝ)*t ∧
      (bandIndex t:ℝ)*t ≤ 1 ∧ (M:ℝ)^((1:ℝ)/3) ≤ 4*(bandIndex t:ℝ) := by
  obtain ⟨p,small,c,l⟩ := window_bounds one large v
  have hi : (bandIndex t:ℝ)*t ≤ 1 :=
    (le_div_iff₀ p).mp (Nat.floor_le (by positivity : 0 ≤ 1/t))
  have up := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one (1/t))
  have mid : 1/2 ≤ (bandIndex t:ℝ)*t := by unfold bandIndex;linarith only [small,up]
  have cut : 4*(bandIndex t:ℝ) ≤ standard M := by
    apply le_of_mul_le_mul_right _ p
    linarith only [c,hi,mul_le_mul_of_nonneg_right reach p.le]
  refine ⟨by exact_mod_cast cut,mid,hi,?_⟩
  apply le_of_mul_le_mul_right _ p
  linarith only [l,mid]

#print axioms band_cut
end OPAC038.Tilt.ExactDegree.Rounded

