import QuantRateCount

/-! The original fitted samples occupy separated intervals. The
cofinal result cannot be applied in all degrees simply by changing
the quantifier on the lower bound. -/
noncomputable section
open Filter
namespace OPAC038.Obstruction
open Tilt Tilt.Sweep Shift

/-- For any desired lower bound, there is an entire interval [N,2N]
which cannot contain the degree of a fitted sample. -/
theorem missing_intervals (b : ℕ) :
    ∃ N : ℕ, b ≤ N ∧ 0 < N ∧ ∀ n : ℕ, N ≤ n → n ≤ 2*N → ∀ a : Sample, a.n ≠ n := by
  let t := scale (index b)
  have ht : 0 < t := by unfold t scale; positivity
  have hb : b ≤ t := calc
    b ≤ 8*index b := by unfold index;omega
    _ ≤ t := Nat.lt_two_pow_self (n:=8*index b) |>.le
  refine ⟨9*t^2,?_,by positivity,?_⟩
  · exact hb.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) t).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 9)))
  intro n lo hi a eq
  have al : scale (index a.u)^2 ≤ 16*a.n := a.S.banded.1
  have au : a.n ≤ 8*scale (index a.u)^2 := a.S.banded.2
  rcases le_or_gt a.u b with u|u
  · have h : scale (index a.u) ≤ t :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold index;omega : 8*index a.u ≤ 8*index b)
    have g := Nat.pow_le_pow_left h 2
    have tt : 0 < t^2 := by positivity
    omega
  · have h : t*32 ≤ scale (index a.u) := by
      have big : 8*index b+5 ≤ 8*index a.u := by unfold index;omega
      have k := Nat.pow_le_pow_right (by decide : 0 < 2) big
      rw [pow_add] at k
      exact k
    have g := Nat.pow_le_pow_left h 2
    rw [mul_pow] at g
    have tt : 0 < t^2 := by positivity
    omega

theorem not_all_degrees :
    ¬ (∀ᶠ n : ℕ in atTop, ∃ a : Sample, a.n = n) := by
  intro h
  obtain ⟨b,hb⟩ := eventually_atTop.1 h
  obtain ⟨N,hN,_,gap⟩ := missing_intervals b
  obtain ⟨a,e⟩ := hb N hN
  exact gap N le_rfl (by omega) a e

#print axioms missing_intervals
#print axioms not_all_degrees
end OPAC038.Obstruction
