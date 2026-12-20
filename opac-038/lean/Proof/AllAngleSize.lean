import AllExactScaleBase
import AllExactScaleSlack

/-! Tests for all angular directions cost only polynomially many rows.
The numerical scale is independent of any chosen direction or width. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Chord
variable {ι : Type} [Fintype ι] {L n : ℕ} {a : ι → Fin n → ℝ} {f : ℕ → ℕ}


theorem length_room : ∀ᶠ n : ℕ in atTop, 4*lengthScale n ≤ n := by
  filter_upwards [eventually_ge_atTop (256:ℕ)] with n hn
  by_contra! bad
  have h := length_sq n
  have g := Nat.mul_self_le_mul_self bad.le
  have p := Nat.mul_le_mul_right n hn
  have q := Nat.mul_lt_mul_of_pos_left bad (show 0 < n by omega)
  nlinarith only [h,p,g,q,mul_lt_mul_of_pos_right bad (by omega : 0 < 4*lengthScale n)]

theorem angle_card : ∀ᶠ n : ℕ in atTop,
    Fintype.card (Chord.Ix (lengthScale n)) ≤ (n+1)^4 := by
  filter_upwards [length_room,eventually_ge_atTop (2^40:ℕ)] with n h hn
  have k := count_tests (length_positive (by omega : 0 < n))
    (N:=8*(lengthScale n)^2) rfl
  simp only [Index,Fintype.card_sum,Fintype.card_fin] at k
  refine le_trans (b:=2^40*(lengthScale n)^3) (by omega) ?_
  rw [pow_succ' (n+1) 3]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)

theorem length_le {n : ℕ} (hn : 0 < n) : (lengthScale n:ℝ) ≤ 2*√(n:ℝ) := by
  have m : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have d := div_le_self (sqrt_nonneg (n:ℝ)) (show 1 ≤ Limit.alpha from Saddle.alpha_bounds.1)
  linarith only [m,d,(length_bounds n).2]

/-- Beyond this threshold the band tests may lose two endpoints. -/
theorem angle_room : ∀ᶠ n : ℕ in atTop, ∀ (ι : Type) [Fintype ι],
    (2+slack ι n)^9 ≤ (lengthScale n:ℝ) →
    2^23*(2+slack ι n) ≤ (√(n:ℝ))^((1:ℝ)/3) := by
  filter_upwards [Limit.grow_sqrt.eventually (eventually_ge_atTop ((2:ℝ)^210)),
    eventually_gt_atTop (0:ℕ)] with n hm hn
  intro J inst h
  let M := √(n:ℝ)
  change (2:ℝ)^210 ≤ M at hm
  have one : 1 ≤ M := by linarith only [hm]
  have r : 0 ≤ M := by linarith only [one]
  apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (1:ℝ)/3 * ((9:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left (h.trans (length_le hn)) (by positivity :
      0 ≤ ((2:ℝ)^23)^9)).trans ?_
  change ((2:ℝ)^23)^9 * (2*M) ≤ M^3
  have o : 2*((2:ℝ)^23)^9 ≤ M^2 :=
    (by linarith only [hm] : 2*((2:ℝ)^23)^9 ≤ M).trans (le_self_pow₀ one (by decide))
  linarith only [mul_le_mul_of_nonneg_right o r]

#print axioms angle_card
#print axioms angle_room
end OPAC038.Tilt.ExactDegree
