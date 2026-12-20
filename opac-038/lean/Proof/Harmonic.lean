import Moment

/-!
# A finite harmonic estimate for the triangular sums

All quotients in this file are natural-number division.  The scale q
approximates the reciprocal squares by floor(q / i²) / q.  We evaluate
the 4096-term auxiliary sum in the kernel and bound the rounding errors
symbolically for every m.
-/

namespace OPAC038.Harmonic
open OPAC038.Moment

private theorem next (m i : Nat) (hi : 0 < i) : m ≤ i * (m/i + 1) := by
  have hr := Nat.mod_lt m hi
  have hs := Nat.mod_add_div m i
  rw [Nat.mul_succ]
  omega

theorem lower_term (q m i : Nat) (hi : 0 < i) :
    (q / (i*i)) * (m*m) ≤ q * (2 * tri (m/i) + (m+1)) := by
  have h := Nat.mul_le_mul (next m i hi) (next m i hi)
  rw [Nat.mul_mul_mul_comm i] at h
  have ht : (m/i + 1) * (m/i + 1) ≤ 2 * tri (m/i) + (m+1) := by
    have := Nat.div_le_self m i
    rw [Nat.succ_mul, tri_eq]
    omega
  calc
    _ ≤ (q/(i*i)) * ((i*i) * ((m/i+1) * (m/i+1))) := Nat.mul_le_mul_left _ h
    _ = ((q/(i*i)) * (i*i)) * ((m/i+1) * (m/i+1)) :=
      (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul (Nat.div_mul_le_self q (i*i)) ht

theorem upper_term (q m i : Nat) (hi : 0 < i) :
    q * (2 * tri (m/i)) ≤ (q/(i*i) + 1) * (m*m) + q*m := by
  have h := Nat.mul_le_mul (Nat.mul_div_le m i) (Nat.mul_div_le m i)
  rw [Nat.mul_mul_mul_comm i] at h
  have hu := next q (i*i) (Nat.mul_pos hi hi)
  rw [Nat.mul_comm (i*i)] at hu
  calc
    _ = q * (m/i * (m/i)) + q * (m/i) := by
      rw [tri_eq, Nat.mul_succ, Nat.mul_add]
    _ ≤ ((q/(i*i)+1) * (i*i)) * (m/i * (m/i)) + q*m :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hu) (Nat.mul_le_mul_left q (Nat.div_le_self m i))
    _ = (q/(i*i)+1) * ((i*i) * (m/i * (m/i))) + q*m := by rw [Nat.mul_assoc]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

theorem truncated (q m n : Nat) :
    total n (fun i => q / (i*i)) * (m*m) ≤
      q * (2 * total n (fun i => tri (m/i)) + n * (m+1)) ∧
    q * (2 * total n (fun i => tri (m/i))) ≤
      (total n (fun i => q / (i*i)) + n) * (m*m) + n * (q*m) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hl := lower_term q m (n+1) (Nat.succ_pos _)
    have hu := upper_term q m (n+1) (Nat.succ_pos _)
    rw [total, total]
    simp only [Nat.succ_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul,
      Nat.mul_assoc] at ih hl hu ⊢
    omega

set_option maxRecDepth 60000 in
set_option maxHeartbeats 1000000 in
theorem harmonic_certificate :
    total 4096 (fun i => 10000000000 / (i*i)) = 16446897526 := by
  decide +kernel

/-- The term m² on the upper side reserves space for a tail estimate.
    The coarse additive constant absorbs linear errors, uniformly in m. -/
theorem bounds (m : Nat) :
    1644 * tri m ≤ 1000 * total 4096 (fun i => tri (m/i)) + 1000000000000000000 ∧
    4096 * 1000 * total 4096 (fun i => tri (m/i)) + 1000 * (m*m) ≤
      4096 * (1646 * tri m + 1000000000000000000) := by
  have h := truncated 10000000000 m 4096
  rw [harmonic_certificate] at h
  have ht := tri_eq m
  rw [Nat.mul_succ] at ht
  have hm : 10000000 * m ≤ m*m + 100000000000000 := by
    by_cases he : m ≤ 10000000
    · have := Nat.mul_le_mul_left 10000000 he
      omega
    · have := Nat.mul_le_mul_right m (show 10000000 ≤ m from by omega)
      omega
  omega

end OPAC038.Harmonic
