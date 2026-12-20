import Fit

/-! A finite two-sided sign law from two specified integer coefficients.
    No choice of a free normalising constant is involved. -/
namespace OPAC038.WindowLaw
open Singletons Reduction Character PartitionTail
abbrev P := Nat → Nat

def rank (e : List Nat) := e.length-1
def A (n : Nat) (e : List Nat) (f : P) :=
  base n (rank e) f (target e)
def B (n : Nat) (e : List Nat) (f : P) :=
  let r := rank e
  power r (-1) (power r 1 (base n r f)) (target e)

theorem identity (n : Nat) (e : List Nat) (f : P)
    (hl : e.getLast?=some 1) (h1 : 1≤f 1) :
    value n e f = (f 1 : Int)*A n e f-B n e f :=
  extract n e f hl h1

def good (n : Nat) (e : List Nat) (l u : Nat) (f : P) : Prop :=
  1≤f 1 ∧ 0<A n e f ∧ (l:Int)*A n e f < B n e f ∧ B n e f ≤ (u:Int)*A n e f

def nonpos (n : Nat) (e : List Nat) (f : P) : Bool := decide (value n e f ≤ 0)
def vanishes (n : Nat) (e : List Nat) (f : P) : Bool := decide (value n e f = 0)
def zeros (n : Nat) (e : List Nat) := ((columns n).filter (vanishes n e)).length

theorem signs (n : Nat) (e : List Nat) (l u : Nat) (f : P)
    (hl : e.getLast?=some 1) (h : good n e l u f) :
    (window l f=true → negative n e f=true) ∧ (nonpos n e f=true → window u f=true) := by
  obtain ⟨h1,ha,x,y⟩ := h
  simp only [window,negative,nonpos,Bool.and_eq_true,decide_eq_true_eq,identity n e f hl h1]
  constructor
  · rintro ⟨_,v⟩
    have := Int.mul_le_mul_of_nonneg_right (show (f 1:Int)≤l by omega) (Int.le_of_lt ha)
    omega
  · intro v
    by_cases z : f 1 ≤ u
    · exact ⟨h1,z⟩
    have := Int.mul_lt_mul_of_pos_right (show (u:Int)<f 1 by omega) ha
    omega

theorem split (n : Nat) (e : List Nat) (xs : List P) :
    (xs.filter (nonpos n e)).length =
      (xs.filter (negative n e)).length+(xs.filter (vanishes n e)).length := by
  induction xs with
  | nil => simp
  | cons f xs ih =>
    simp only [List.filter_cons,ih]
    by_cases z : value n e f=0
    · simp only [nonpos,negative,vanishes,decide_eq_true_eq,z] at *
      simp <;> omega
    by_cases w : value n e f<0
    · simp only [nonpos,negative,vanishes,decide_eq_true_eq,w,z,Int.le_of_lt w] at *
      simp <;> omega
    · have t : ¬value n e f≤0 := by omega
      simp only [nonpos,negative,vanishes,decide_eq_true_eq,t,w,z] at *
      simp <;> omega

theorem bounds (n : Nat) (e : List Nat) (l u : Nat) (bad : P → Bool)
    (hl : e.getLast?=some 1) (hlo : l<n) (hhi : u<n)
    (h : ∀ f, Profile n f → bad f=false → good n e l u f) :
    let loss := ((columns n).filter bad).length
    p (n-1) - p (n-(l+1)) ≤ loss+negCount n e ∧
    negCount n e + zeros n e ≤ loss+(p (n-1) - p (n-(u+1))) := by
  have a := Typical.union (columns n) (window l) bad (negative n e) (by
    intro f hf w z
    exact (signs n e l u f hl (h f ((mem_columns n f).mp hf) z)).1 w)
  have b := Typical.union (columns n) (nonpos n e) bad (window u) (by
    intro f hf w z
    exact (signs n e l u f hl (h f ((mem_columns n f).mp hf) z)).2 w)
  rw [window_count n l hlo] at a
  rw [window_count n u hhi,split] at b
  exact ⟨a,b⟩

/-- Exceptions are evaluated on the two actual coefficients. -/
def exception (M n : Nat) (e : List Nat) (f : P) : Bool :=
  let r := rank e
  let d := B n e f - ((r*r:Int))*A n e f
  decide (f 1=0 ∨ A n e f ≤ 0 ∨ 50*d > (M:Int)*A n e f ∨
    50*d < -((M:Int)*A n e f))

def loss (M n : Nat) (e : List Nat) :=
  ((columns n).filter (exception M n e)).length

theorem below (M n : Nat) (e : List Nat) (f : P)
    (hl : e.getLast?=some 1) (hm : 0<M)
    (ranked : 16*M ≤ 25*(rank e*rank e))
    (he : exception M n e f=false) (w : window (cut M) f=true) :
    negative n e f=true := by
  unfold exception at he
  simp only [decide_eq_false_iff_not] at he
  simp only [window,cut,Bool.and_eq_true,decide_eq_true_eq] at w
  have ha : 0 < A n e f := by omega
  have q := (Blocks.sign_margin hm ranked (show 5*f 1≤3*M by omega)).1
  have t : (M:Int) + 25*(f 1:Int) ≤ 25*((rank e:Int)*rank e) := by
    rw [← Int.ofNat_mul]; omega
  have z := Int.mul_le_mul_of_nonneg_right t (Int.le_of_lt ha)
  rw [Int.add_mul,Int.mul_assoc 25,Int.mul_assoc 25] at z
  have hn := Int.mul_pos (show (0:Int)<M by omega) ha
  unfold negative
  apply decide_eq_true
  rw [identity n e f hl w.1]
  omega

theorem beats (M n : Nat) (e : List Nat) (hl : e.getLast?=some 1)
    (hm : threshold ≤ M) (sq : M*M ≤ n+M) (sq' : n ≤ M*M+M)
    (ranked : 16*M ≤ 25*(rank e*rank e))
    (small : 1000*loss M n e ≤ 35*p n) :
    signCount n < negCount n e := by
  have h := singleton_mass M n hm sq sq'
  have a : 10≤M := by unfold threshold slack at hm; omega
  have b := Nat.mul_le_mul_right M a
  have ct := Typical.union (columns n) (window (cut M)) (exception M n e)
    (negative n e) (fun f _ u v => below M n e f hl (by omega) ranked v u)
  have ss : 2*signCount n < p n := SignRow.sign_lt_half n (by omega)
  unfold loss at small
  unfold negCount
  omega

/-- External analytic obligation. -/
def RatioEstimate : Prop :=
  ∃ b : Nat, ∀ n, b≤n → ∃ (M : Nat) (e : List Nat),
    threshold ≤ M ∧ M*M≤n+M ∧ n≤M*M+M ∧ Valid n e ∧ e.getLast?=some 1 ∧
    16*M≤25*(rank e*rank e) ∧ 1000*loss M n e ≤ 35*p n

theorem every_degree (cert : RatioEstimate) :
    ∃ b : Nat, ∀ n, b≤n → ∃ e, Valid n e ∧ signCount n < negCount n e := by
  obtain ⟨b,h⟩ := cert
  refine ⟨b,?_⟩
  intro n hn
  obtain ⟨M,e,hm,sq,sq',v,hl,r,u⟩ := h n hn
  exact ⟨e,v,beats M n e hl hm sq sq' r u⟩

theorem consequence (cert : RatioEstimate) : ¬EventualMaximum := by
  obtain ⟨b,h⟩ := every_degree cert
  rintro ⟨a,g⟩
  obtain ⟨e,v,z⟩ := h (a+b) (by omega)
  exact Nat.not_lt_of_le (g _ (by omega) _ v) z

end OPAC038.WindowLaw
