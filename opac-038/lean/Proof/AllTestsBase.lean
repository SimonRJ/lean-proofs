import AllAngleSize
import AllMomentArcBase

/-! One angular test family at the exact degree, with all integer
clipping levels and the fine arc net. -/
noncomputable section
open Topology Filter Real
namespace OPAC038.Tilt.ExactDegree
open Limit

abbrev Tests (n : ℕ) := Chord.Ix (lengthScale n) ⊕ (Fin (n+1) × AllMoment.ArcIndex n)

theorem arc_card : ∀ᶠ n : ℕ in atTop, Fintype.card (AllMoment.ArcIndex n) ≤ (n+1)^15 := by
  filter_upwards [eventually_ge_atTop (2^52:ℕ)] with n hn
  have p : 1 ≤ n := by omega
  have h := Sweep.count (N:=n^2) (one_le_pow₀ p)
  have b : Fintype.card (AllMoment.ArcIndex n) ≤ Fintype.card (Arc.TestId (n^2)) := by
    simp only [AllMoment.ArcIndex,Arc.TestId,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2≠0) n)
  refine le_trans (b := 2^52*(n^2)^7) (by omega) ?_
  rw [← pow_mul,pow_succ' (n+1) 14]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 14)

theorem tests_size : ∀ᶠ n : ℕ in atTop, Fintype.card (Tests n) ≤ (n+1)^17 := by
  filter_upwards [angle_card,arc_card,eventually_ge_atTop (1:ℕ)] with n ha hb hn
  have a := ha.trans (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 16))
  have b : (n+1)*Fintype.card (AllMoment.ArcIndex n) ≤ (n+1)^16 := by
    rw [pow_succ' (n+1) 15]
    exact Nat.mul_le_mul_left (n+1) hb
  simp only [Tests,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at a b ⊢
  rw [pow_succ' (n+1) 16]
  refine (Nat.add_le_add a b).trans ?_
  rw [← two_mul]
  exact Nat.mul_le_mul_right _ (by omega)

#print axioms arc_card
#print axioms tests_size
end OPAC038.Tilt.ExactDegree
