import Singletons

namespace OPAC038.Moment
open Singletons

def tri (m : Nat) := total m (fun i => i)
def sigma (j : Nat) := total j (fun i => if j % i = 0 then i else 0)
def S (n : Nat) := total n (fun j => j * p (n-j))

theorem tri_eq (m : Nat) : 2 * tri m = m * (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change 2 * (tri m + (m+1)) = (m+1)*((m+1)+1)
    rw [Nat.add_mul, Nat.mul_add m (m+1)]
    omega

@[simp] theorem S_zero : S 0 = 0 := rfl


theorem p_step (n : Nat) : p n ≤ p (n+1) := by
  have h := atLeast_count (n+1) 1 (by omega) (by omega)
  have l := List.length_filter_le (atLeast 1) (columns (n+1))
  rw [h, Nat.add_sub_cancel] at l
  exact l

theorem p_mono {a b : Nat} (h : a ≤ b) : p a ≤ p b := by
  induction b with
  | zero =>
    have e : a=0 := by omega
    simp [e]
  | succ b ih =>
    by_cases hb : a ≤ b
    · exact Nat.le_trans (ih hb) (p_step b)
    · have e : a = b+1 := by omega
      simp [e]

theorem total_shift (f : Nat → Nat) (n : Nat) :
    total (n+1) f = f 1 + total n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, total, Nat.add_assoc]

def cum (j : Nat) := p j + total j (fun i => p (j-i))

theorem cum_step (j : Nat) : cum (j+1) = p (j+1) + cum j := by
  unfold cum
  rw [total_shift]
  simp [Nat.add_sub_add_right]

theorem S_step (j : Nat) : S (j+1) = S j + cum j := by
  unfold S cum
  rw [total_shift]
  simp only [Nat.add_sub_cancel, Nat.add_sub_add_right, Nat.one_mul, Nat.add_mul]
  rw [total_add]
  omega

theorem recurrence (j : Nat) : S (j+2) + S j = 2 * S (j+1) + p (j+1) := by
  change S (j+1+1) + S j = _
  have h₁ := S_step j
  have h₂ := S_step (j+1)
  have h₃ := cum_step j
  omega

end OPAC038.Moment
