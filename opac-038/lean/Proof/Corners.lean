import Reflection
import Reduction

/-!
# Reduction of the final-cell term to block corners

The first index gains a unit and the second loses a unit. For each
non-leading index the diagonal contribution cancels the reversed move
from its immediate predecessor. All other moves there vanish. At leading
indices we retain the diagonal and moves from the ends of runs.
-/
namespace OPAC038.Corners
open Character Reflection

def lead (e : Exp) (i : Nat) : Bool := decide (i = 0 ∨ e (i-1) ≠ e i)
def lastIn (r : Nat) (e : Exp) (j : Nat) : Bool := decide (r ≤ j+1 ∨ e j ≠ e (j+1))
def heads (r : Nat) (e : Exp) := (List.range r).filter (lead e)
def feet (r : Nat) (e : Exp) := (List.range r).filter (lastIn r e)
def line (r : Nat) (a : Coeff) (e : Exp) (i : Nat) : Int :=
  ((List.range r).map (fun j => a (bump e i j))).sum
def off (r : Nat) (a : Coeff) (e : Exp) (i : Nat) : Int :=
  ((feet r e).map (fun j => if i = j then 0 else a (bump e i j))).sum
def corner (r : Nat) (a : Coeff) (e : Exp) : Int :=
  ((heads r e).map (fun i => a e + off r a e i)).sum

theorem diagonal (e : Exp) (i : Nat) : bump e i i = e := by
  funext j
  by_cases h : i=j <;> simp [bump,shift,h] <;> omega

private theorem isolate (r i : Nat) (hi : i<r) (v : Int) :
    ((List.range r).map (fun j => if i=j then v else 0)).sum = v := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : i=r
    · subst r
      have h : ∀ l : List Nat, (∀ j ∈ l, j<i) →
          (l.map (fun j => if i=j then v else 0)).sum = 0 := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons x l ih =>
          intro hh
          have hl := hh x (by simp)
          simp [show i≠x by omega,ih (fun j hj => hh j (by simp [hj]))]
      have hr := h (List.range i) (fun _ hj => List.mem_range.mp hj)
      rw [List.range_succ,List.map_append]
      suffices ∀ l : List Int, (l ++ [v]).sum = l.sum + v by
        simp only [List.map_cons,List.map_nil,if_pos rfl,if_true,this,hr,Int.zero_add]
      intro l
      induction l with
      | nil => simp
      | cons y l ih => simp [ih,Int.add_assoc]
    · rw [List.range_succ,List.map_append]
      have hz (l : List Int) : (l ++ [0]).sum = l.sum := by
        induction l <;> simp_all
      simp [he,hz,ih (by omega)]

theorem sum_plus {α : Type} (l : List α) (u v : α → Int) :
    (l.map (fun i => u i + v i)).sum = (l.map u).sum + (l.map v).sum := by
  induction l with
  | nil => rfl
  | cons i l h => simp only [List.map_cons,List.sum_cons,h]; omega

theorem sum_if {α : Type} (l : List α) (ok : α → Bool) (u : α → Int) :
    (l.map (fun i => if ok i then u i else 0)).sum = ((l.filter ok).map u).sum := by
  induction l with
  | nil => rfl
  | cons i l h => cases hi : ok i <;> simp [hi,h]

theorem blocked_up (e : Exp) (a : Coeff) (q j : Nat)
    (ha : Anti q a) (ht : e q=e (q+1)) (h₁ : q+1 ≠ j) (h₂ : q ≠ j) :
    a (bump e (q+1) j) = 0 := by
  apply collision q ha
  simp [bump,shift,Ne.symm h₁,Ne.symm h₂,ht]

theorem blocked_down (e : Exp) (a : Coeff) (i j : Nat)
    (ha : Anti j a) (ht : e j=e (j+1)) (h₁ : i ≠ j) (h₂ : i ≠ j+1) :
    a (bump e i j) = 0 := by
  apply collision j ha
  simp [bump,shift,h₁,h₂,ht]; omega

theorem cancel_line (e : Exp) (a : Coeff) (q r : Nat)
    (ha : Anti q a) (ht : e q=e (q+1)) (hq : q+1<r) :
    line r a e (q+1) = 0 := by
  have eq : (fun j => a (bump e (q+1) j)) =
      fun j => (if q+1=j then a e else 0) + (if q=j then -a e else 0) := by
    funext j
    by_cases hi : q+1=j
    · subst j; simp [diagonal]
    by_cases hj : q=j
    · subst j; simp [reverse_tie q ha e ht]
    simp [hi,hj,blocked_up e a q j ha ht hi hj]
  rw [line,eq,sum_plus,isolate _ _ hq,isolate _ _ (show q < r by omega)]
  omega

theorem leader_line (e : Exp) (a : Coeff) (i r : Nat)
    (ha : ∀ q, q+1 < r → Anti q a) (hi : i < r) (hlead : lead e i=true) :
    line r a e i = a e + off r a e i := by
  have eq : (fun j => a (bump e i j)) =
      fun j => (if i=j then a e else 0) +
        (if lastIn r e j then (if i=j then 0 else a (bump e i j)) else 0) := by
    funext j
    by_cases hij : i=j
    · subst j; simp [diagonal]
    by_cases hj : lastIn r e j=true
    · simp [hij,hj]
    have ht : e j = e (j+1) := by simp [lastIn] at hj; exact hj.2
    have hq : j+1 < r := by simp [lastIn] at hj; omega
    have h₂ : i ≠ j+1 := by
      intro h
      subst i
      simp [lead,ht] at hlead
    simp [hij,hj,blocked_down e a i j (ha j hq) ht hij h₂]
  rw [line,eq,sum_plus,isolate _ _ hi,sum_if]
  rfl

theorem collapse (r : Nat) (e : Exp) (a : Coeff)
    (ha : ∀ q, q+1 < r → Anti q a) :
    power r (-1) (power r 1 a) e = corner r a e := by
  have eq : ((List.range r).map (line r a e)) =
      (List.range r).map (fun i => if lead e i then a e + off r a e i else 0) := by
    apply List.map_congr_left
    intro i hi
    have hr := List.mem_range.mp hi
    by_cases h : lead e i=true
    · rw [if_pos h]
      exact leader_line _ _ _ _ ha hr h
    rw [if_neg h]
    cases i with
    | zero => simp [lead] at h
    | succ q =>
      simp [lead] at h
      exact cancel_line e a q r (ha q hr) h hr
  have b : power r (-1) (power r 1 a) e = ((List.range r).map (line r a e)).sum := by
    simp only [power,line,bump,Int.neg_neg]
    rfl
  rw [b,eq,sum_if]
  rfl

theorem gap_corners (n : Nat) (row : List Nat) (f : Nat → Nat) :
    let r := row.length-1
    let e := target row
    let a := base n r f
    Reduction.gap n row f = corner r a e - Int.ofNat (f 1) * a e := by
  unfold Reduction.gap
  dsimp only
  rw [collapse _ _ _ (base_anti _ _ _)]

theorem value_corners (n : Nat) (row : List Nat) (f : Nat → Nat)
    (he : row.getLast? = some 1) (hm : 1 ≤ f 1) :
    let r := row.length-1
    let e := target row
    let a := base n r f
    value n row f = Int.ofNat (f 1) * a e - corner r a e := by
  obtain h := Reduction.value_add_gap n row f he hm
  rw [gap_corners] at h
  dsimp only at h ⊢
  omega

end OPAC038.Corners
