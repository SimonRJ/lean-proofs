import AllAngleSize
import AllAngleClip

/-! A common floor at every real frequency scale between the cube
root of the square-root parameter and the parameter itself. -/
noncomputable section
open Real Finset Topology Filter
namespace OPAC038.Tilt.ExactDegree
open Chord
variable {ι : Type} [Fintype ι] {L n : ℕ} {a : ι → Fin n → ℝ} {f : ℕ → ℕ}


def angleConstant := amp / 8388608

theorem angleConstant_pos : 0 < angleConstant := div_pos amp_pos (by norm_num)

def bandZone (n : ℕ) (y : ℝ) := (Icc 2 n).filter (fun k : ℕ => y ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2*y)

theorem level_compare (z : Chord.Circle) {y : ℝ} {s : ℕ} (hy : 0 ≤ y) (u : y ≤ 4*s) :
    (min 1 (y * ‖z.val-1‖))^2 ≤ 16*(level s z.val)^2 := by
  have h : min 1 (y * ‖z.val-1‖) ≤ 4*level s z.val := by
    unfold level
    rcases le_total 1 ((s:ℝ)*‖z.val-1‖) with l|l
    · rw [min_eq_left l]
      exact (min_le_left _ _).trans (by norm_num)
    rw [min_eq_right l,← mul_assoc]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right u (norm_nonneg _))
  refine (pow_le_pow_left₀ (le_min zero_le_one (by positivity)) h 2).trans_eq ?_
  ring

theorem angular_bands : ∀ᶠ n : ℕ in atTop, ∀ (J : Type) [Fintype J] (a : J → Fin n → ℝ)
    (f : ℕ → ℕ), Profile n f → passes (lengthScale n) (family a) f →
    (∀ j, ∃ i, a i = weights (lengthScale n) n j) →
    (2+slack J n)^9 ≤ (lengthScale n:ℝ) →
    ∀ y : ℝ, (√(n:ℝ))^((1:ℝ)/3) ≤ y → y ≤ √(n:ℝ) → ∀ z : Chord.Circle,
      angleConstant*√(n:ℝ)*(min 1 (y*‖z.val-1‖))^2 ≤
        ∑ k ∈ bandZone n y, (Sweep.cycles f k:ℝ)*(D z.val k)^2 := by
  filter_upwards [angle_room,length_room,eventually_gt_atTop (0:ℕ)] with n hroom hlen hn
  intro J inst a f hf pass cov tiny y hy uy z
  let s := ⌊y/2⌋₊
  have large := (hroom J tiny).trans hy
  have sp := slack_nonnegative J n
  have yp : 0 < y := by linarith only [large,sp]
  have a₁ : (s:ℝ) ≤ y/2 := Nat.floor_le (by positivity)
  have a₂ : y/2 < (s:ℝ)+1 := Nat.lt_floor_add_one _
  have b : y ≤ 4*(s:ℝ) := by linarith only [a₂,large,sp]
  have hs : 0 < s := by exact_mod_cast (by linarith only [b,yp] : (0:ℝ) < s)
  have big : 2^20*(2+slack J n) ≤ (s:ℝ) := by linarith only [large,sp,b]
  have hi : s ≤ lengthScale n := by
    exact_mod_cast (by linarith only [a₁,uy,length_lower n] : (s:ℝ) ≤ lengthScale n)
  have core := angular_clipped (length_positive hn) hlen pass cov hf z s hs hi big
  have incl : Ico (2*s+2) (4*s) ⊆ bandZone n y := by
    intro k hk
    obtain ⟨u,v⟩ := mem_Ico.mp hk
    have u' : 2*(s:ℝ)+2 ≤ k := by exact_mod_cast u
    have v' : (k:ℝ) < 4*s := by exact_mod_cast v
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      by linarith only [a₂,u'],by linarith only [a₁,v']⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg incl (by intros;positivity))
  have ap := amp_pos
  have q := mul_le_mul (length_lower n) (level_compare z yp.le b) (sq_nonneg _) (by positivity)
  unfold angleConstant
  linarith only [core,mul_le_mul_of_nonneg_left q ap.le]

#print axioms angular_bands
end OPAC038.Tilt.ExactDegree
