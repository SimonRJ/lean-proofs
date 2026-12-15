import Profiles

/-!
# A coefficient model for the character row
We define the integer in Frobenius' coefficient formula, with one variable per
row. This file uses coefficient shifts, independently of the scalar-series
proof in FinalCell.lean. The character interpretation is a mathematical input
to the paper. No representation-theoretic equivalence is claimed here.

The last indeterminate is t. All its exponents are nonnegative. The earlier
coordinates are indexed from 0 through r-1. We keep negative exponents there.
-/
namespace OPAC038.Character

abbrev Exp := Nat → Int
abbrev Coeff := Exp → Int
abbrev Series := Nat → Coeff

def shift (e : Exp) (i : Nat) (k : Int) : Exp :=
  fun j => if i = j then e j + k else e j

def delta (r : Nat) (e : Exp) : Int :=
  if (List.range r).all (fun i => e i == 0) then 1 else 0

/-- Multiplication by 1 - z_j/z_i, at the level of coefficients. -/
def weylPair (i j : Nat) (a : Coeff) : Coeff :=
  fun e => a e - a (shift (shift e i 1) j (-1))

def inside (r : Nat) : Coeff :=
  (List.range r).foldl (fun a j =>
    (List.range j).foldl (fun b i => weylPair i j b) a) (delta r)

/-- Multiplication by a power sum over the earlier variables. -/
def power (r : Nat) (k : Int) (a : Coeff) (e : Exp) : Int :=
  ((List.range r).map (fun i => a (shift e i (-k)))).sum

/-- Multiplication by the full power sum S_k + t^k. -/
def fullPower (r k : Nat) (a : Series) : Series :=
  fun d e => power r (Int.ofNat k) (a d) e +
    if k ≤ d then a (d-k) e else 0

def start (r : Nat) : Series := fun d => if d = 0 then inside r else fun _ => 0

def iterate {α : Type} (op : α → α) (a : α) : Nat → α
  | 0 => a
  | m+1 => op (iterate op a m)

/-- All cycle lengths 2 through k+1. -/
def higher (r : Nat) (f : Nat → Nat) : Nat → Series
  | 0 => start r
  | k+1 => iterate (fullPower r (k+2)) (higher r f k) (f (k+2))

def higherBase (r : Nat) (f : Nat → Nat) : Nat → Coeff
  | 0 => inside r
  | k+1 => iterate (power r (Int.ofNat (k+2))) (higherBase r f k) (f (k+2))

/-- Multiply by the first i factors 1 - t/z_j. -/
def outer (a : Series) : Nat → Series
  | 0 => a
  | i+1 => fun d e => outer a i d e -
      if d = 0 then 0 else outer a i (d-1) (shift e i 1)

def target (row : List Nat) : Exp := fun i => Int.ofNat (row[i]?.getD 0)

/-- Integer Frobenius coefficient for a nonempty partition row. -/
def value (n : Nat) (row : List Nat) (f : Nat → Nat) : Int :=
  let r := row.length - 1
  let raw := iterate (fullPower r 1) (higher r f (n-1)) (f 1)
  outer raw r (row.getLast?.getD 0) (target row)

def negative (n : Nat) (row : List Nat) (f : Nat → Nat) : Bool :=
  decide (value n row f < 0)

private theorem power_zero (r : Nat) (k : Int) :
    power r k (fun _ => 0) = (fun _ => 0) := by
  funext e
  unfold power
  generalize List.range r = l
  induction l <;> simp_all

private theorem power_multiple (r : Nat) (k c : Int) (a : Coeff) :
    power r k (fun e => c * a e) = (fun e => c * power r k a e) := by
  funext e
  unfold power
  generalize List.range r = l
  induction l <;> simp_all [Int.mul_add]

private theorem high_iterate (r k m : Nat) (a : Series) (ha : a 1 = fun _ => 0) :
    (iterate (fullPower r (k+2)) a m) 0 =
        iterate (power r (Int.ofNat (k+2))) (a 0) m ∧
    (iterate (fullPower r (k+2)) a m) 1 = fun _ => 0 := by
  induction m with
  | zero => exact ⟨rfl, ha⟩
  | succ m ih =>
    constructor
    · funext e
      simp [iterate, fullPower, ih.1]
    · funext e
      simp [iterate, fullPower, ih.2, power_zero, show ¬ k+2 ≤ 1 by omega]

theorem higher_terms (r : Nat) (f : Nat → Nat) (k : Nat) :
    higher r f k 0 = higherBase r f k ∧ higher r f k 1 = fun _ => 0 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [higher, higherBase]
    have b := high_iterate r k (f (k+2)) (higher r f k) ih.2
    rw [ih.1] at b
    exact b

private theorem singleton_const (r m : Nat) (a : Series) :
    iterate (fullPower r 1) a m 0 = iterate (power r 1) (a 0) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext e
    simp [iterate, fullPower, ih]

private theorem singleton_linear (r m : Nat) (a : Series) (ha : a 1 = fun _ => 0) :
    iterate (fullPower r 1) a (m+1) 1 =
      fun e => Int.ofNat (m+1) * iterate (power r 1) (a 0) m e := by
  induction m with
  | zero =>
    funext e
    simp [iterate, fullPower, ha, power_zero]
  | succ m ih =>
    funext e
    rw [iterate]
    simp only [fullPower, ih, power_multiple, singleton_const, if_pos (Nat.le_refl 1), show 1-1=0 by rfl]
    change Int.ofNat (m+1) * iterate (power r 1) (a 0) (m+1) e +
      iterate (power r 1) (a 0) (m+1) e = _
    rw [show Int.ofNat (m+1+1) = Int.ofNat (m+1) + 1 by rfl, Int.add_mul, Int.one_mul]

private theorem singleton_linear_fixed (r m : Nat) (a : Series)
    (ha : a 1 = fun _ => 0) (hm : 1 ≤ m) :
    iterate (fullPower r 1) a m 1 =
      fun e => Int.ofNat m * iterate (power r 1) (a 0) (m-1) e := by
  cases m with
  | zero => omega
  | succ m => exact singleton_linear r m a ha

private theorem outer_const (a : Series) (r : Nat) : outer a r 0 = a 0 := by
  induction r with
  | zero => rfl
  | succ r ih => funext e; simp [outer, ih]

theorem outer_linear (a : Series) (r : Nat) (e : Exp) :
    outer a r 1 e = a 1 e - power r (-1) (a 0) e := by
  induction r with
  | zero => simp [outer,power]
  | succ r ih =>
    rw [outer]
    simp [ih, outer_const, power, List.range_succ]
    have snoc (l : List Int) (x : Int) : (l ++ [x]).sum = l.sum + x := by
      induction l with
      | nil => simp
      | cons y l ih => simp [ih, Int.add_assoc]
    rw [snoc]
    omega

/-- The remaining coefficient function after removing one singleton
and all factors involving the final variable. -/
def base (n r : Nat) (f : Nat → Nat) : Coeff :=
  iterate (power r 1) (higherBase r f (n-1)) (f 1 - 1)

/-- Exact extraction at a final cell. The term subtracted on the right
is multiplication by S_{-1} S_1, applied before taking the target coefficient. -/
theorem extract (n : Nat) (row : List Nat) (f : Nat → Nat)
    (last : row.getLast? = some 1) (hm : 1 ≤ f 1) :
    let r := row.length - 1
    value n row f = Int.ofNat (f 1) * base n r f (target row) -
      power r (-1) (power r 1 (base n r f)) (target row) := by
  dsimp only [value, base]
  rw [last]
  let r := row.length - 1
  let a := higher r f (n-1)
  change outer (iterate (fullPower r 1) a (f 1)) r 1 (target row) = _
  have h := higher_terms r f (n-1)
  rw [outer_linear, singleton_const, singleton_linear_fixed r (f 1) a h.2 hm]
  dsimp only [a]
  rw [h.1]
  have he : iterate (power r 1) (higherBase r f (n-1)) (f 1) =
      power r 1 (iterate (power r 1) (higherBase r f (n-1)) (f 1-1)) := by
    conv => lhs; arg 3; rw [show f 1 = (f 1 - 1) + 1 by omega]
    rfl
  rw [he]

end OPAC038.Character
