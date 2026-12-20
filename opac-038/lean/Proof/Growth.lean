import Moment

/-!
# Growth of the first weighted sum of partition counts

The second difference of the sequence S recovers p. A uniform lower bound
for p(j) in terms of S(j) gives a multiplicative estimate on an entire
interval. We keep the lower growth factor rational, with one denominator
for the interval, so the proof uses only natural-number arithmetic.
-/

namespace OPAC038.Growth

/-- One step of the induction on consecutive terms u, v, w.
The square of the proposed relative increment is at most z/v
whenever v is positive. -/
private theorem step (a t u v w z : Nat) (ht : 0 < t)
    (prev : (a+t)*u ≤ t*v) (cur : w+u = 2*v+z)
    (curvature : a*a*v ≤ t*t*z) :
    (a+t)*v ≤ t*w := by
  have hp := Nat.mul_le_mul_left t prev
  have hc : (a+t)*(t*w) + (a+t)*(t*u) =
      (a+t)*(t*v) + (a+t)*(t*v) + (a+t)*(t*z) := by
    rw [← Nat.mul_add, ← Nat.mul_add, cur, Nat.two_mul]
    simp only [Nat.mul_add]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a+t by omega)
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm,
    Nat.mul_comm] at hp hc curvature ⊢
  omega

/-- The squared numerator is 1643524, strictly below 1644000. -/
private theorem square_bound (j C H v z : Nat)
    (hj : j+C ≤ H*H) (hb : 1644*v ≤ 1000*(j+C)*z) :
    1282*1282*v ≤ (1000*H)*(1000*H)*z := by
  calc
    1282*1282*v ≤ (1000*1644)*v :=
      Nat.mul_le_mul_right _ (by decide)
    _ = 1000*(1644*v) := Nat.mul_assoc _ _ _
    _ ≤ 1000*(1000*(j+C)*z) := Nat.mul_le_mul_left _ hb
    _ ≤ 1000*(1000*(H*H)*z) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj))
    _ = (1000*H)*(1000*H)*z := by ac_rfl

/-- Multiply the one-step bounds without dividing by any term. -/
private theorem accumulate (F : Nat → Nat) (n a t : Nat)
    (hs : ∀ j, j < n → (a+t)*F j ≤ t*F (j+1))
    (k d : Nat) (h : k+d ≤ n) :
    (a+t)^d * F k ≤ t^d * F (k+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      (a+t)^(d+1) * F k = (a+t)*((a+t)^d * F k) := by
        rw [Nat.pow_succ, Nat.mul_comm ((a+t)^d), Nat.mul_assoc]
      _ ≤ (a+t)*(t^d * F (k+d)) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = t^d*((a+t)*F (k+d)) := Nat.mul_left_comm _ _ _
      _ ≤ t^d*(t*F (k+d+1)) := Nat.mul_le_mul_left _ (hs _ (by omega))
      _ = t^(d+1)*F (k+(d+1)) := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.add_assoc]

/-- Lower growth estimate from a second difference and a prefix bound. -/
theorem sequence_growth (F P : Nat → Nat) (hz : F 0 = 0)
    (recurrence : ∀ j, F (j+2) + F j = 2 * F (j+1) + P (j+1))
    (n C H D : Nat) (hH : 0 < H) (hn : n+C ≤ H*H) (hd : D ≤ n)
    (hb : ∀ j, j ≤ n → 1644 * F j ≤ 1000 * (j+C) * P j) :
    (1282+1000*H)^D * F (n-D) ≤ (1000*H)^D * F n := by
  have hs : ∀ j, j < n → (1282+1000*H) * F j ≤ (1000*H) * F (j+1) := by
    intro j hj
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      exact step _ _ _ _ _ _ (Nat.mul_pos (by decide) hH) (ih (by omega))
        (recurrence j) (square_bound _ _ _ _ _ (by omega) (hb (j+1) (by omega)))
  have h := accumulate F n 1282 (1000*H) hs (n-D) D (by omega)
  rw [Nat.sub_add_cancel hd] at h
  exact h

open OPAC038.Moment OPAC038.Singletons

/-- Apply the growth estimate to the weighted partition sum S. -/
theorem growth (n C H D : Nat) (hH : 0 < H) (hn : n+C ≤ H*H) (hd : D ≤ n)
    (hb : ∀ j, j ≤ n → 1644 * S j ≤ 1000 * (j+C) * p j) :
    (1282+1000*H)^D * S (n-D) ≤ (1000*H)^D * S n :=
  sequence_growth S p S_zero recurrence n C H D hH hn hd hb

end OPAC038.Growth
