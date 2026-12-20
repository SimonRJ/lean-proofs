import Moment

/-!
# A divisor hyperbola identity and explicit truncation error

All sums are from one to the indicated limit. A double count gives
∑_{j≤m} σ(j) = ∑_{k≤m} tri(⌊m/k⌋). The error of truncating the latter
at A is at most m²/A. This uses only inequalities of natural numbers.
-/

namespace OPAC038.Divisor

open OPAC038.Moment

theorem sum_congr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, 0 < i → i ≤ n → f i = g i) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi hn => h i hi (by omega)), h (n+1) (by omega) (by omega)]

theorem extend {a n : Nat} (f : Nat → Nat) (ha : a ≤ n)
    (h : ∀ i, a < i → f i = 0) : total n f = total a f := by
  induction n with
  | zero =>
    have : a = 0 := by omega
    rw [this]
  | succ n ih =>
    by_cases he : a = n+1
    · rw [he]
    · rw [total, ih (by omega), h (n+1) (by omega), Nat.add_zero]

theorem cut {a n : Nat} (f : Nat → Nat) (ha : a ≤ n) :
    total n (fun i => if i ≤ a then f i else 0) = total a f := by
  rw [extend _ ha (by intro i hi; exact if_neg (by omega))]
  apply sum_congr
  intro i _ hi
  exact if_pos hi

theorem interchange (n m : Nat) (f : Nat → Nat → Nat) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero =>
    change 0 = total m (fun _ => 0)
    induction m with
    | zero => rfl
    | succ m ih => rw [total, ← ih, Nat.add_zero]
  | succ n ih =>
    rw [total, ih]
    exact (total_add _ (fun j => total n (fun i => f i j)) (f (n+1))).symm

theorem const_sum (n a : Nat) : total n (fun _ => a) = n * a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.add_mul, Nat.one_mul]

/-- The divisors d counted with weight d in the first m divisor sums. -/
theorem multiples (m d : Nat) :
    total m (fun j => if j % d = 0 then d else 0) = m / d * d := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [total, ih, Nat.succ_div, Nat.add_mul]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split <;> simp

theorem rectangular_sigma {j m : Nat} (hj : 0 < j) (hm : j ≤ m) :
    sigma j = total m (fun i => if j % i = 0 then i else 0) := by
  apply Eq.symm
  apply extend _ hm
  intro i h
  rw [Nat.mod_eq_of_lt h, if_neg (by omega)]

/-- The same count, enumerating lattice points k·d ≤ m and weighting by d. -/
theorem hyperbola (m : Nat) :
    total m (fun k => tri (m / k)) = total m (fun d => m / d * d) := by
  let f (k d : Nat) := if k * d ≤ m then d else 0
  calc
    _ = total m (fun k => total m (f k)) := by
      apply sum_congr
      intro k hk _
      have bound := Nat.div_le_self m k
      unfold tri
      rw [← cut (fun i => i) bound]
      apply sum_congr
      intro d _ _
      dsimp [f]
      simp only [Nat.le_div_iff_mul_le hk, Nat.mul_comm d k]
    _ = total m (fun d => total m (fun k => f k d)) := interchange m m f
    _ = _ := by
      apply sum_congr
      intro d hd _
      rw [← const_sum, ← cut (fun _ => d) (Nat.div_le_self m d)]
      apply sum_congr
      intro k _ _
      dsimp [f]
      simp only [Nat.le_div_iff_mul_le hd]

theorem «prefix» (m : Nat) :
    total m sigma = total m (fun i => tri (m/i)) := by
  let f (j i : Nat) := if j % i = 0 then i else 0
  calc
    _ = total m (fun j => total m (f j)) := sum_congr (fun _ h h' => rectangular_sigma h h')
    _ = total m (fun d => total m (fun j => f j d)) := interchange m m f
    _ = total m (fun d => m / d * d) := sum_congr (fun d _ _ => multiples m d)
    _ = _ := (hyperbola m).symm

theorem tri_le_square (q : Nat) : tri q ≤ q*q := by
  by_cases h : q = 0
  · rw [h]
    exact Nat.le_refl _
  have hq : q ≤ q*q := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left q (show 1 ≤ q by omega)
  have ht := tri_eq q
  rw [Nat.mul_add, Nat.mul_one] at ht
  omega

/-- The summand at a+1 is at most m² / (a(a+1)), with divisions cleared. -/
theorem summand (m a : Nat) : a * (a+1) * tri (m/(a+1)) ≤ m*m := by
  let k := m / (a+1)
  calc
    _ ≤ (a+1) * (a+1) * (k*k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right (a+1) (Nat.le_succ a)) (tri_le_square k)
    _ = ((a+1)*k)*((a+1)*k) := by ac_rfl
    _ ≤ m*m := Nat.mul_le_mul (Nat.mul_div_le ..) (Nat.mul_div_le ..)

/-- Descending the truncation threshold costs at most
m²/a - m²/(a+1) for the term newly placed in the tail. -/
theorem telescope (X Y V M a : Nat) (step : a * (a+1) * V ≤ M)
    (ih : (a+1) * X ≤ (a+1) * (Y + V) + M) :
    a * X ≤ a * Y + M := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_succ a)
  have h := Nat.mul_le_mul_left a ih
  rw [← Nat.mul_assoc, Nat.mul_comm a (a+1), Nat.mul_assoc (a+1) a X,
      Nat.mul_add a, ← Nat.mul_assoc a (a+1), Nat.mul_add (a * (a+1))] at h
  rw [Nat.succ_eq_add_one, Nat.mul_add (a+1), Nat.add_mul a 1 M, Nat.one_mul]
  rw [show a * (a+1) * Y = (a+1) * (a*Y) by ac_rfl] at h
  omega

theorem tail_bound (m A : Nat) (ha : 0 < A) :
    A * total m (fun i => tri (m/i)) ≤ A * total A (fun i => tri (m/i)) + m*m := by
  by_cases h : m ≤ A
  · have he : total A (fun i => tri (m/i)) = total m (fun i => tri (m/i)) := by
      apply extend _ h
      intro i hi
      rw [Nat.div_eq_of_lt hi]
      rfl
    rw [he]
    omega
  · have ih := tail_bound m (A+1) (by omega)
    rw [total.eq_2 _ A] at ih
    exact telescope _ _ _ _ _ (summand m A) ih
termination_by m - A
decreasing_by omega

end OPAC038.Divisor
