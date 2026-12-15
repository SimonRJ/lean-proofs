import Growth

namespace OPAC038.TailCore
open Moment Singletons

/-- Numerical combination of the two-sided bounds on S with the
amplified growth over the length of the shift. -/
theorem convert (n j C : Nat)
    (hscale : 1646000000*(n+C) ≤ 1646156928*(j-C)) (hj : C < j)
    (hlo : 1644 * S n ≤ 1000 * (n+C) * p n)
    (hhi : 1000 * j * p j ≤ 1646 * S j + 1000 * C * p j)
    (hg : 2158 * S j ≤ 1000 * S n) :
    1000 * p j ≤ 464 * p n := by
  have hscaled := Nat.mul_le_mul_right (p n) hscale
  have hdiff : 1000 * ((j-C)*p j) ≤ 1646 * S j := by
    rw [Nat.sub_mul]
    rw [Nat.mul_assoc 1000 j, Nat.mul_assoc 1000 C] at hhi
    omega
  rw [Nat.mul_assoc 1000] at hlo
  rw [Nat.mul_assoc, Nat.mul_assoc 1646156928] at hscaled
  have h1 : 3547752 * (1000 * ((j-C)*p j)) ≤
      1646000000*((n+C)*p n) := by omega
  have h2 : (j-C) * (1000 * p j) ≤ (j-C) * (464 * p n) := by
    rw [Nat.mul_left_comm (j-C) 1000, Nat.mul_left_comm (j-C) 464]
    omega
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- A reusable cancellation inequality for the positive common factor
in a lower bound on a power ratio. -/
theorem cancel (x y u v : Nat) (hx : 0 < x) (h : 2158*x ≤ 1000*y)
    (s : y*v ≤ x*u) : 2158*v ≤ 1000*u := by
  apply Nat.le_of_mul_le_mul_left _ hx
  calc
    x * (2158*v) = (2158*x)*v := by ac_rfl
    _ ≤ (1000*y)*v := Nat.mul_le_mul_right _ h
    _ = 1000*(y*v) := Nat.mul_assoc _ _ _
    _ ≤ 1000*(x*u) := Nat.mul_le_mul_left _ s
    _ = x*(1000*u) := by ac_rfl

/-- The square window |n-M²| ≤ M includes the rounded degree of Part I. -/
theorem bound (M n C : Nat) (hM : 100000 ≤ M) (hC : C ≤ M)
    (hn : M*M ≤ n+M) (hn' : n ≤ M*M+M)
    (hs : ∀ j, 1644 * S j ≤ 1000 * (j+C) * p j ∧
        1000 * j * p j ≤ 1646 * S j + 1000 * C * p j)
    (hr : 2158 * (1000*(M+2))^(3*M/5+1) ≤
        1000 * (1282+1000*(M+2))^(3*M/5+1)) :
    1000 * p (n-(3*M/5+1)) ≤ 464 * p n := by
  let D := 3*M/5+1
  have sq := Nat.mul_le_mul_right M hM
  have hd : D ≤ n := by unfold D; omega
  have hh : n+C ≤ (M+2)*(M+2) := by
    rw [Nat.add_mul, Nat.mul_add M, Nat.mul_add 2]; omega
  have amp := Growth.growth n C (M+2) D (by omega) hh hd (fun j _ => (hs j).1)
  have hg := cancel ((1000*(M+2))^D) ((1282+1000*(M+2))^D) (S n) (S (n-D))
    (Nat.pow_pos (by omega)) hr amp
  apply convert n (n-D) C _ _ (hs n).1 (hs (n-D)).2 hg
  · unfold D; omega
  · unfold D; omega

end OPAC038.TailCore
