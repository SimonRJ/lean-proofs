import Moment

/-!
# Finite summation by parts for the divisor convolution

The generic comparison below transfers an additive error C in all
prefix sums to a single error C * w 0 for decreasing natural weights.
This formulation includes the initial index 0 even though the sums
start at index 1. In the partition application w 0 is p n.
-/

namespace OPAC038.Abel

open OPAC038.Moment OPAC038.Singletons

/-- Abel comparison for any two sequences with a common prefix error. -/
theorem comparison (f g w : Nat → Nat) (C : Nat)
    (prefix_bound : ∀ i, total i f ≤ total i g + C)
    (decreasing : ∀ i, w (i+1) ≤ w i) (m : Nat) :
    total m (fun i => f i * w i) ≤ total m (fun i => g i * w i) + C * w 0 := by
  -- Keep the unused prefix slack, weighted at the current endpoint.
  have aux : ∀ n, total n (fun i => f i * w i) + (total n g + C) * w n ≤
      total n (fun i => g i * w i) + total n f * w n + C * w 0 := by
    intro n
    induction n with
    | zero => simp [total]
    | succ n ih =>
      have hd := Nat.mul_le_mul_right (w n - w (n+1)) (prefix_bound n)
      have decomp (a : Nat) : a * w n = a * (w n - w (n+1)) + a * w (n+1) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (decreasing n)]
      rw [decomp (total n g + C), decomp (total n f)] at ih
      simp only [total]
      rw [show total n g + g (n+1) + C = total n g + C + g (n+1) by omega,
        Nat.add_mul (total n g + C), Nat.add_mul (total n f)]
      omega
  have hh := aux m
  have hl := Nat.mul_le_mul_right (w m) (prefix_bound m)
  omega

theorem total_scale (n a : Nat) (f : Nat → Nat) :
    total n (fun i => a * f i) = a * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Nat.mul_add]

theorem scaled_comparison (f g w : Nat → Nat) (a b C : Nat)
    (prefix_bound : ∀ i, a * total i f ≤ b * total i g + C)
    (decreasing : ∀ i, w (i+1) ≤ w i) (m : Nat) :
    a * total m (fun i => f i * w i) ≤ b * total m (fun i => g i * w i) + C * w 0 := by
  have hp : ∀ i, total i (fun j => a * f j) ≤ total i (fun j => b * g j) + C := by
    intro i
    rw [total_scale, total_scale]
    exact prefix_bound i
  have h := comparison _ _ w C hp decreasing m
  simp only [Nat.mul_assoc, total_scale] at h
  exact h

/-- The sharper comparison before enlarging the error by the scale factor. -/
theorem sharp_of_mono (mono : ∀ {a b : Nat}, a ≤ b → p a ≤ p b) (C : Nat)
    (lo : ∀ m, 1644 * tri m ≤ 1000 * total m sigma + C)
    (hi : ∀ m, 1000 * total m sigma ≤ 1646 * tri m + C)
    (eu : ∀ n, n * p n = total n (fun j => sigma j * p (n-j))) (n : Nat) :
    1644 * S n ≤ 1000 * (n * p n) + C * p n ∧
    1000 * (n * p n) ≤ 1646 * S n + C * p n := by
  have dec : ∀ i, p (n-(i+1)) ≤ p (n-i) := fun i => mono (by omega)
  have low := scaled_comparison (fun j => j) sigma (fun i => p (n-i)) 1644 1000 C lo dec n
  have high := scaled_comparison sigma (fun j => j) (fun i => p (n-i)) 1000 1646 C hi dec n
  rw [eu n]
  exact ⟨low, high⟩

theorem sandwich (C : Nat)
    (lo : ∀ m, 1644 * tri m ≤ 1000 * total m sigma + C)
    (hi : ∀ m, 1000 * total m sigma ≤ 1646 * tri m + C)
    (eu : ∀ n, n * p n = total n (fun j => sigma j * p (n-j))) (n : Nat) :
    1644 * S n ≤ 1000 * (n+C) * p n ∧
    1000 * n * p n ≤ 1646 * S n + 1000 * C * p n := by
  obtain ⟨low, high⟩ := sharp_of_mono p_mono C lo hi eu n
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc 1000 n, Nat.mul_assoc 1000 C]
  omega

end OPAC038.Abel
