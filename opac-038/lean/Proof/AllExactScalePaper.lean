import AllExactScaleBound

/-! Simultaneous support, cycle cap and Abel estimates for all degrees.
The prefix estimates hold beyond the low-frequency cutoff as well. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Tilt.ExactDegree
open Limit


structure PaperBounds (d n : ℕ) (f : ℕ → ℕ) : Prop where
  cap : ∀ k : ℕ, (k:ℝ)*f k ≤ CMT d n
  absent : ∀ k : ℕ, CMT d n < k → f k = 0
  abel : ∀ j : ℕ, 0 < j → j ≤ n →
    |(weight j f:ℝ) - (j:ℝ)*(√(n:ℝ)/Limit.alpha)| ≤ CMT d n * √(j:ℝ) + 2*(j:ℝ)^2
  cycles_cap : ∀ k : ℕ, (k:ℝ)*Sweep.cycles f k ≤ CMT d n
  cycles_absent : ∀ k : ℕ, CMT d n < k → Sweep.cycles f k = 0
  cycles_abel : ∀ j : ℕ, 0 < j → j ≤ n →
    |(weight j (Sweep.cycles f):ℝ) - (j:ℝ)*(√(n:ℝ)/Limit.alpha)| ≤
      CMT d n * √(j:ℝ) + 2*(j:ℝ)^2 + 1

theorem paper_bounds {ι : ℕ → Type} [∀ n,Fintype (ι n)] (d : ℕ)
    (size : ∀ᶠ n in atTop, Fintype.card (ι n) ≤ (n+1)^d) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : ι n → Fin n → ℝ) (f : ℕ → ℕ),
      Profile n f → 1 ≤ f 1 → passes (lengthScale n) (family a) f → PaperBounds d n f := by
  filter_upwards [cap_log d size, eventually_gt_atTop (0:ℕ)] with n t hn
  intro a f hf one pass
  have hp := length_positive hn
  have cap (k : ℕ) : (k:ℝ)*f k ≤ CMT d n :=
    (cycle_cap hp pass hf le_rfl k).trans t
  have absent (k : ℕ) (hk : CMT d n < k) : f k = 0 :=
    cap_support hp pass hf le_rfl k (t.trans_lt hk)
  have abel (j : ℕ) (hj : 0 < j) (jle : j ≤ n) :
      |(weight j f:ℝ) - (j:ℝ)*(√(n:ℝ)/Limit.alpha)| ≤ CMT d n * √(j:ℝ) + 2*(j:ℝ)^2 := by
    apply shift_bound hj
    refine (abel_pass hp pass hj jle).trans ?_
    rw [mul_right_comm (lengthScale n:ℝ)]
    have q := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
      (Nat.cast_nonneg (α:=ℝ) (lengthScale n))).trans t
    exact add_le_add (mul_le_mul_of_nonneg_right q (sqrt_nonneg _)) le_rfl
  have cycle_le (k : ℕ) : Sweep.cycles f k ≤ f k := by unfold Sweep.cycles;split <;> omega
  refine ⟨cap,absent,abel,fun k => (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cycle_le k))
    (Nat.cast_nonneg _)).trans (cap k),fun k hk => Nat.eq_zero_of_le_zero
      ((cycle_le k).trans_eq (absent k hk)),?_⟩
  intro j hj jle
  have e : (weight j (Sweep.cycles f):ℝ) + 1 = weight j f := by
    exact_mod_cast prefix_cycles f one j hj
  have q := abs_le.mp (abel j hj jle)
  exact abs_le.mpr ⟨by linarith only [q.1,e],by linarith only [q.2,e]⟩

theorem PaperBounds.low_prefix {d n : ℕ} {f : ℕ → ℕ} (h : PaperBounds d n f)
    (j : ℕ) (hj : 0 < j) (hi : j ≤ lowEnd n) :
    |(weight j (Sweep.cycles f):ℝ) - (j:ℝ)*(√(n:ℝ)/Limit.alpha)| ≤
      CMT d n * √(j:ℝ) + 2*(j:ℝ)^2 + 1 :=
  h.cycles_abel j hj (hi.trans (low_le_degree n))

#print axioms paper_bounds
#print axioms PaperBounds.low_prefix
end OPAC038.Tilt.ExactDegree
