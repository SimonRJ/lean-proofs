import Std

/-!
## A rational power estimate

Work entirely in natural numbers. In each of 128 equal blocks retain
terms of orders 0, 1 and 2 from the binomial expansion. This keeps
the final constant comparison small enough for kernel computation.
-/

namespace OPAC038.Binomial

/-- At x = n b and y = (n-1) b this is 2a² + 2nab + n(n-1)b². -/
def quad (a x y : Nat) := a*a + a*a + (a*x + a*x) + x*y

private theorem quad_step (a b y : Nat) :
    quad a (y+b+b) (y+b) * a + (y+b)*y*b = quad a (y+b) y * (a+b) := by
  simp only [quad,Nat.mul_add,Nat.add_mul]
  ac_rfl

/-- The first three terms are a lower bound for the full binomial power. -/
theorem binomial_second (a b n : Nat) :
    quad a ((n+1)*b) (n*b) * a^(n+1) ≤ (a*a+a*a)*(a+b)^(n+1) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul,Nat.zero_mul,Nat.pow_one,quad,Nat.mul_zero,
      Nat.add_zero,Nat.mul_add,Nat.add_mul]
    exact Nat.le_of_eq (by ac_rfl)
  | succ n ih =>
    have step : quad a ((n+1+1)*b) ((n+1)*b)*a ≤ quad a ((n+1)*b) (n*b)*(a+b) := by
      simp only [Nat.succ_mul]
      exact Nat.le.intro (quad_step a b (n*b))
    calc
      _ = (quad a ((n+1+1)*b) ((n+1)*b)*a) * a^(n+1) := by
        rw [Nat.pow_succ a (n+1)]
        ac_rfl
      _ ≤ (quad a ((n+1)*b) (n*b)*(a+b)) * a^(n+1) :=
        Nat.mul_le_mul_right _ step
      _ = (quad a ((n+1)*b) (n*b)*a^(n+1)) * (a+b) := by ac_rfl
      _ ≤ ((a*a+a*a)*(a+b)^(n+1))*(a+b) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ (a+b) (n+1),Nat.mul_assoc]

private theorem scaled_quad (a x y d : Nat) :
    quad (d*a) (d*x) (d*y) = (d*d)*quad a x y := by
  simp only [quad,Nat.mul_add]
  ac_rfl

private theorem quad_mono {x y m a : Nat} (hx : m ≤ x) (hy : m ≤ y) :
    quad a m m ≤ quad a x y := by
  have h := Nat.mul_le_mul_left a hx
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add h h))
    (Nat.mul_le_mul hx hy)

private theorem lower_quad {a d u t x y : Nat}
    (hu : u*a ≤ d*y) (hxy : y ≤ x) (ht : t*d+t*d ≤ quad d u u) :
    (a*a)*(t*d+t*d) ≤ (d*d)*quad a x y := by
  calc
    _ ≤ (a*a)*quad d u u := Nat.mul_le_mul_left _ ht
    _ = quad (d*a) (u*a) (u*a) := by
      rw [Nat.mul_comm d a,Nat.mul_comm u a,scaled_quad]
    _ ≤ quad (d*a) (d*x) (d*y) :=
      quad_mono (Nat.le_trans hu (Nat.mul_le_mul_left _ hxy)) hu
    _ = _ := scaled_quad a x y d


/-- A rational lower bound for the quotient of the powers in one block. -/
theorem block {a b n d u t : Nat} (ha : 0 < a) (hd : 0 < d)
    (hu : u*a ≤ d*(n*b)) (ht : t*d+t*d ≤ quad d u u) :
    t*a^(n+1) ≤ d*(a+b)^(n+1) := by
  have h := lower_quad hu (Nat.mul_le_mul_right b (Nat.le_succ n)) ht
  have hp := Nat.mul_pos (Nat.add_pos_left (Nat.mul_pos ha ha) (a*a)) hd
  refine Nat.le_of_mul_le_mul_left ?_ hp
  calc
    _ = (a*a)*(t*d+t*d)*a^(n+1) := by
      simp only [Nat.add_mul,Nat.mul_add]
      ac_rfl
    _ ≤ ((d*d)*quad a ((n+1)*b) (n*b))*a^(n+1) := Nat.mul_le_mul_right _ h
    _ = (d*d)*(quad a ((n+1)*b) (n*b)*a^(n+1)) := Nat.mul_assoc _ _ _
    _ ≤ (d*d)*((a*a+a*a)*(a+b)^(n+1)) := Nat.mul_le_mul_left _ (binomial_second a b n)
    _ = _ := by ac_rfl

/-- Raise a certified one-block ratio to k and cross-multiply the constants. -/
theorem power_ratio {a c n k d t p q : Nat}
    (hd : 0 < d) (h : t*a^n ≤ d*c^n) (hk : p*d^k ≤ q*t^k) :
    p*a^(n*k) ≤ q*c^(n*k) := by
  have hpow := Nat.pow_le_pow_left h k
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at hpow
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos hd (n := k))
  calc
    _ = p*d^k*a^(n*k) := by ac_rfl
    _ ≤ q*t^k*a^(n*k) := Nat.mul_le_mul_right _ hk
    _ = q*(t^k*a^(n*k)) := Nat.mul_assoc _ _ _
    _ ≤ q*(d^k*c^(n*k)) := Nat.mul_le_mul_left _ hpow
    _ = _ := by ac_rfl

/-- Unused factors have ratio at least one. -/
theorem extend_ratio {a c m n p q : Nat} (hac : a ≤ c) (hmn : m ≤ n)
    (h : p*a^m ≤ q*c^m) : p*a^n ≤ q*c^n := by
  rw [← Nat.add_sub_of_le hmn, Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left hac _)


/-- For M ≥ 10¹⁰ the full ratio is at least 2158/1000. No real-valued
    estimates for the logarithm or exponential are invoked. -/
theorem ratio (M : Nat) (hm : 10000000000 ≤ M) :
    2158 * (1000*(M+2))^(3*M/5+1) ≤
      1000 * (1282+1000*(M+2))^(3*M/5+1) := by
  let a := 1000*(M+2)
  let n := 3*M/640 - 1
  have hu : 6009374*a ≤ 1000000000*(n*1282) := by unfold a n; omega
  have fit : (n+1)*128 ≤ 3*M/5+1 := by unfold n; omega
  have small : 1006027430*a^(n+1) ≤ 1000000000*(a+1282)^(n+1) := by
    exact block (by unfold a; omega) (by decide) hu (by decide)
  have big : 2158*a^((n+1)*128) ≤ 1000*(a+1282)^((n+1)*128) :=
    power_ratio (by decide) small (by decide)
  rw [Nat.add_comm 1282]
  exact extend_ratio (Nat.le_add_right a 1282) fit big

end OPAC038.Binomial
