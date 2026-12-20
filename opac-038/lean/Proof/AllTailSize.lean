import JointSelection

/-! Both families of tests have at least as many rows as there are
coordinates. The gain in the exponential moment therefore grows with d. -/
noncomputable section
open Finset Real
namespace OPAC038.Tilt.Tail
variable {N L : ℕ}

open Arc

theorem sharp_budget {ι : Type} [Fintype ι] {d : ℕ} (h : width d ≤ Fintype.card ι) :
    (d:ℝ)+1 ≤ exp (budget ι/8) := by
  have q : (d+1)^8 ≤ width d := calc
    _ ≤ (2^d)^8 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=d)) _
    _ = scale d := by rw [scale,← pow_mul,Nat.mul_comm]
    _ ≤ width d := by have := Nat.le_self_pow (by decide : 2 ≠ 0) (scale d);unfold width;omega
  have p : ((d:ℝ)+1)^8 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast q.trans h
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (exp_pos _).le
  rw [← exp_nat_mul,show ((8:ℕ):ℝ)*(budget ι/8) = budget ι by push_cast;ring,
    budget,exp_log (by positivity)]
  linarith only [p,Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]

theorem coarse (d : ℕ) :
    (d:ℝ)+1 ≤ exp (budget (Index (Chord.Ix (scale d)) (width d))/8) := by
  apply sharp_budget
  simp only [Index,Fintype.card_sum,Fintype.card_fin]
  omega

theorem fine (d : ℕ) :
    (d:ℝ)+1 ≤ exp (budget (TestId (width d))/8) := by
  apply sharp_budget
  rw [Fintype.card_prod,Fintype.card_fin]
  apply Nat.le_mul_of_pos_right
  simp only [Points,Chord.Grid,Chord.Side,Fintype.card_prod,Fintype.card_fin]
  positivity

#print axioms sharp_budget
#print axioms coarse
#print axioms fine
end OPAC038.Tilt.Tail
