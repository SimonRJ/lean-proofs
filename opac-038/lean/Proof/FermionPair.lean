import FrobeniusPoly
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Signed matching kernel on exponent lists
Lowering two exponents by the same positive amount has an exact
eigenvalue. The two possible off-diagonal orientations are counted
together before cancellation by a transposition.
-/
noncomputable section
namespace OPAC038.Fermion
open Finset Equiv
variable {m : ℕ}
abbrev Vec (m : ℕ) := Fin m → ℤ
def NN (x : Vec m) : Prop := ∀ i, 0 ≤ x i
instance (x : Vec m) : Decidable (NN x) := by unfold NN; infer_instance
def lower (x : Vec m) (i : Fin m) (k : ℕ) : Vec m :=
  fun h => x h - if h = i then (k:ℤ) else 0
def hit (x y : Vec m) : ℤ := if NN x ∧ x = y then 1 else 0
def sg (σ : Perm (Fin m)) := (Perm.sign σ : ℤ)
def K (x y : Vec m) : ℤ := ∑ σ : Perm (Fin m), sg σ * hit x (y ∘ σ)
def sweep (T : ℕ) (x y : Vec m) (i l : Fin m) :=
  ∑ k ∈ Icc 1 T, hit (lower x i k) (lower y l k)

theorem same_lower (x y : Vec m) (i : Fin m) (k : ℕ) :
    lower x i k = lower y i k ↔ x = y := by
  constructor
  · intro h; funext b; exact sub_left_inj.mp (congrFun h b)
  · rintro rfl; rfl

theorem nn_lower (x : Vec m) (hx : NN x) (i : Fin m) (k : ℕ) :
    NN (lower x i k) ↔ (k:ℤ) ≤ x i := by
  constructor
  · intro h; simpa [lower] using h i
  · intro h b
    by_cases e : b = i
    · subst b; simpa [lower] using h
    · simpa [lower,e] using hx b

theorem diag {T : ℕ} (x y : Vec m) (hx : NN x) (i : Fin m) (ht : x i ≤ T) :
    sweep T x y i i = x i * hit x y := by
  unfold sweep hit
  simp_rw [nn_lower x hx,same_lower]
  by_cases h : x = y
  · have hn := hx i
    subst x
    simp only [and_true]
    rw [if_pos hx,mul_one]
    have e : (Icc 1 T).filter (fun k : ℕ => (k:ℤ) ≤ y i) = Icc 1 (y i).toNat := by
      ext k; simp only [mem_filter,mem_Icc]; omega
    rw [← sum_filter,e,sum_const,Nat.card_Icc,nsmul_eq_mul,mul_one]
    omega
  · simp [h]

def rest (x y : Vec m) (i l : Fin m) : Prop :=
  ∀ h, h ≠ i → h ≠ l → x h = y h
instance (x y : Vec m) (i l : Fin m) : Decidable (rest x y i l) := by
  unfold rest; infer_instance

theorem oriented {T : ℕ} (x y : Vec m) (hx : NN x) (hy : NN y)
    (i l : Fin m) (ne : i ≠ l) (ht : x i ≤ T) :
    sweep T x y i l =
      if rest x y i l ∧ x i + x l = y i + y l ∧ y i < x i then 1 else 0 := by
  let k := (x i - y i).toNat
  have iff (b : ℕ) (hb : b ∈ Icc 1 T) :
      NN (lower x i b) ∧ lower x i b = lower y l b ↔
      (rest x y i l ∧ x i + x l = y i + y l ∧ y i < x i) ∧ b=k := by
    rw [nn_lower x hx]
    constructor
    · rintro ⟨_,e⟩
      have h := congrFun e i
      have g := congrFun e l
      simp [lower,ne,ne.symm] at h g
      have hpos := (mem_Icc.mp hb).1
      refine ⟨⟨?_,by omega,by omega⟩,by unfold k; omega⟩
      intro z u v
      simpa [lower,u,v] using congrFun e z
    · rintro ⟨⟨a,d,g⟩,rfl⟩
      have := hy i
      unfold k
      refine ⟨by omega,?_⟩
      funext z
      by_cases u : z = i
      · subst z; simp [lower,ne]; omega
      by_cases v : z = l
      · subst z; simp [lower,ne.symm]; omega
      simp [lower,u,v,a z u v]
  unfold sweep hit
  split
  · rename_i h
    have hk : k ∈ Icc 1 T := by
      have := hy i; have := h.2.2
      unfold k; rw [mem_Icc]; omega
    rw [sum_eq_single_of_mem k hk]
    · rw [if_pos ((iff k hk).mpr ⟨h,rfl⟩)]
    · intro b hb hn
      exact if_neg (fun v => hn ((iff b hb).mp v).2)
  · rename_i h
    apply sum_eq_zero
    intro b hb
    exact if_neg (fun v => h ((iff b hb).mp v).1)

theorem two_sweeps {T : ℕ} (x y : Vec m) (hx : NN x) (hy : NN y)
    (ht : ∀ i, x i ≤ T) (i l : Fin m) (ne : i ≠ l) :
    sweep T x y i l + sweep T x y l i =
      (if rest x y i l ∧ x i + x l = y i + y l then (1:ℤ) else 0) - hit x y := by
  rw [oriented x y hx hy i l ne (ht i),oriented x y hx hy l i ne.symm (ht l)]
  have r : rest x y l i ↔ rest x y i l :=
    ⟨fun h z u v => h z v u,fun h z u v => h z v u⟩
  rw [add_comm (x l),add_comm (y l)]
  simp only [r]
  by_cases he : x = y
  · subst y; simp [rest,hit,hx]
  simp only [hit, he, and_false, if_false]
  by_cases hr : rest x y i l
  · have neq : x i ≠ y i ∨ x l ≠ y l := by
      by_contra c
      push_neg at c
      apply he
      funext z
      by_cases u : z = i
      · subst z; exact c.1
      by_cases v : z = l
      · subst z; exact c.2
      exact hr z u v
    simp only [hr,true_and]
    split_ifs <;> omega
  · simp [hr]

end OPAC038.Fermion
