import AllTestsBase
import AllFamilyCore

/-! The enlarged angular test array still has polynomial size, allowing
the logarithmic budget and exact-degree estimates to apply. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Tilt.ExactDegree
open Limit


private theorem more_card_bound {ι : Type} [Fintype ι] {n : ℕ} (D : ℕ)
    (hn : 4 ≤ n) (h : Fintype.card ι ≤ (n+1)^17) :
    Fintype.card (MoreAt ι n D) ≤ (n+1)^(103+D) := by
  let s := (n+1)^17
  have a : n+1 ≤ s := Nat.le_self_pow (by decide : 17 ≠ 0) _
  have b : Fintype.card ι ≤ s := h
  have c : Fintype.card (Index ι n) + 1 ≤ 4*s := by
    unfold Index
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
    omega
  have d : Fintype.card ι ≤ s*(n+1)^D :=
    b.trans (Nat.le_mul_of_pos_right s (pow_pos (Nat.succ_pos n) D))
  unfold MoreAt
  rw [Fintype.card_sum, Fintype.card_fin]
  refine le_trans (b := 5*(s*(n+1)^D)) ?_ ?_
  · have z := Nat.mul_le_mul_right ((n+1)^D) c
    rw [mul_assoc] at z
    exact (Nat.add_le_add d z).trans_eq ((show ∀ i : ℕ, i + 4*i = 5*i by intro i;omega) _)
  · have g : 5 ≤ (n+1)^86 :=
      (show 5 ≤ n+1 by omega).trans (Nat.le_self_pow (by decide : 86 ≠ 0) _)
    unfold s
    rw [← pow_add, show (103:ℕ)+D = 86+(17+D) by omega, pow_add (n+1) 86]
    exact Nat.mul_le_mul_right _ g

theorem tests_card_at (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, Fintype.card (MoreAt (Tests n) n D) ≤ (n+1)^(103+D) := by
  filter_upwards [tests_size,eventually_ge_atTop (4:ℕ)] with n h hn
  exact more_card_bound D hn h

set_option exponentiation.threshold 5000 in
theorem tests_card : ∀ᶠ n : ℕ in atTop, Fintype.card (More (Tests n) n) ≤ (n+1)^4200 :=
  tests_card_at 4097

#print axioms tests_card_at
#print axioms tests_card
end OPAC038.Tilt.ExactDegree
