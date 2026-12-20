import Character
import Reduction

/-!
# Exact calibration at the standard character

Recover the full formula m₁ − 1 for the shape (n−1,1), including m₁=0.
The proof evaluates the same Laurent coefficient used in the reduction.
-/
namespace OPAC038.Standard
open Character

def mono (t : Nat) (e : Exp) : Int := if e 0 = (t : Int) then 1 else 0

theorem power_one (k : Int) (a : Coeff) (e : Exp) :
    power 1 k a e = a (shift e 0 (-k)) := by
  change (a (shift e 0 (-k)) + 0) = _
  omega

theorem shift_mono (k t : Nat) :
    power 1 (Int.ofNat k) (mono t) = mono (t+k) := by
  funext e
  rw [power_one]
  simp only [mono, shift, if_pos rfl, Int.ofNat_eq_coe]
  simp only [if_true]
  split <;> split <;> first | rfl | omega

theorem shift_iter (k t m : Nat) :
    iterate (power 1 (Int.ofNat k)) (mono t) m = mono (t+k*m) := by
  induction m with
  | zero => simp [iterate]
  | succ m ih =>
    rw [iterate, ih, shift_mono, Nat.mul_succ, Nat.add_assoc]

theorem inside_one : inside 1 = mono 0 := by
  funext e
  change (if ([0] : List Nat).all (fun i => e i == 0) then (1:Int) else 0) = _
  simp [mono]

theorem high_one (f : Nat → Nat) (k : Nat) :
    higherBase 1 f k = mono (weight (k+1) f - f 1) := by
  induction k with
  | zero =>
    rw [higherBase, inside_one]
    simp [weight, total]
  | succ k ih =>
    rw [higherBase, ih, shift_iter]
    have lo : f 1 ≤ weight (k+1) f := by
      have h := total_ge (k+1) (fun i => i * f i) 1 (by decide) (by omega)
      simpa [weight] using h
    have eq : weight (k+2) f = weight (k+1) f + (k+2) * f (k+2) := rfl
    rw [eq]
    apply congrArg mono
    omega

theorem standard_value (n : Nat) (hn : 2 ≤ n) (f : Nat → Nat) (hf : Profile n f) :
    value n [n-1,1] f = (f 1 : Int) - 1 := by
  let e := target [n-1,1]
  have he : e 0 = ((n-1 : Nat) : Int) := rfl
  have hn1 : n-1+1=n := by omega
  have hh : higherBase 1 f (n-1) = mono (n-f 1) := by
    rw [high_one, hn1, hf.2.2]
  have hi : f 1 ≤ n := by
    have h := total_ge n (fun i => i*f i) 1 (by decide) (by omega)
    have h' := hf.2.2
    unfold weight at h'
    simp only [Nat.one_mul] at h
    omega
  by_cases h : 1 ≤ f 1
  · rw [extract n [n-1,1] f (by rfl) h]
    have hb : base n 1 f = mono (n-1) := by
      unfold base
      rw [hh]
      change iterate (power 1 (Int.ofNat 1)) (mono (n-f 1)) (f 1-1) = _
      rw [shift_iter, Nat.one_mul, show n-f 1+(f 1-1)=n-1 by omega]
    change Int.ofNat (f 1) * base n 1 f e - power 1 (-1) (power 1 1 (base n 1 f)) e = _
    rw [hb, power_one, power_one]
    simp [mono, shift, he] <;> omega
  · have hm : f 1 = 0 := by omega
    change outer (iterate (fullPower 1 1) (higher 1 f (n-1)) (f 1)) 1 1 e = _
    rw [hm, iterate, outer_linear, (higher_terms 1 f (n-1)).1,
        (higher_terms 1 f (n-1)).2, hh, hm, power_one]
    have he' : e 0 + 1 = (n : Int) := by omega
    simp [mono, shift, he']

theorem standard_neg (n : Nat) (hn : 2 ≤ n) (f : Nat → Nat) (hf : Profile n f) :
    negative n [n-1,1] f = true ↔ f 1 = 0 := by
  simp only [negative, standard_value n hn f hf, decide_eq_true_eq]
  omega

end OPAC038.Standard
