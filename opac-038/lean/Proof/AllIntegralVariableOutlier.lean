import AllFlexMoment
import TailClosure

/-! The support witness on an arbitrary tilt scale. -/
noncomputable section
open Real Finset
namespace OPAC038.Flex.Outlier
open Tilt OPAC038.Outlier
variable (σ : ScaleData) {d : ℕ} {f : ℕ → ℕ} {J : ℕ}
def band (d J : ℕ) := Ico (J+1) (Tilt.Flex.Moments.cutoff σ d+1)
def cost (d J : ℕ) (f : ℕ → ℕ) (x : ℝ) :=
  ∑ k ∈ band σ d J, (f k:ℝ) * loss (omegaK k*x)

theorem room (_hd : 64 ≤ d) : 4*σ.scale d ≤ Tilt.Flex.Moments.cutoff σ d := by
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem detect (hd : 64 ≤ d) (g : Tilt.Flex.Estimates σ d f) (j : J ≤ σ.scale d) (x : ℝ) :
    Chord.amp * σ.scale d * (Chord.level (σ.scale d) (unit x).val)^2 ≤ 262144 * cost σ d J f x := by
  have l : 2^d ≤ σ.scale d := (Nat.pow_le_pow_right (by decide) (by omega : d ≤ 8*d)).trans (σ.low d)
  have v := g.angular (unit x) (σ.scale d) l le_rfl
  have m : Ico (2*σ.scale d) (4*σ.scale d) ⊆ band σ d J := by
    intro k hk
    have t := room σ hd
    have p : 0 < σ.scale d := lt_of_lt_of_le (by positivity) l
    rw [band,mem_Ico]
    rw [mem_Ico] at hk
    omega
  have y : ∑ k ∈ Ico (2*σ.scale d) (4*σ.scale d), (f k:ℝ)*Chord.D (unit x).val k ^2 ≤
      2 * cost σ d J f x := by
    unfold cost
    rw [Finset.mul_sum]
    apply le_trans (b:=∑ k ∈ Ico (2*σ.scale d) (4*σ.scale d), 2*((f k:ℝ)*loss (omegaK k*x)))
    · apply sum_le_sum
      intro k _
      rw [chord_identity]
      exact le_of_eq (by ring)
    · exact sum_le_sum_of_subset_of_nonneg m (fun _ _ _ =>
        mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (nonneg _)))
  linarith only [v,y]



#check @OPAC038.Outlier.detect
#check @detect
#print axioms detect
end OPAC038.Flex.Outlier
