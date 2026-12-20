import AllScaleBase

/-! A row is specified by the real scale and exact rounding rules.
The odd increment is rounded down at ties. The first height is fixed by
the size equality and the next is corrected by less than the first size. -/
noncomputable section
open Topology Filter Real Finset
namespace OPAC038.AllScale
open Tilt.Layout Tilt.Saddle Tilt.Growth WindowLaw Reduction
variable {n R b l L : ℕ} {γ : ℝ} {t : List ℕ}

inductive Chain (γ : ℝ) (n : ℕ) : ℕ → List ℕ → Prop
  | stop (p : ℕ) (h : goal γ n ≤ (p:ℝ)) : Chain γ n p []
  | more (p : ℕ) (t : List ℕ) (h : (p:ℝ) < goal γ n)
    (g : Chain γ n (p+⌈v n*p⌉₊) t) : Chain γ n p (⌈v n*p⌉₊ :: t)

def depth (n L l : ℕ) : ℝ :=
  if l = 0 then 0 else (M n)^(-(2:ℝ)/3 + (l:ℝ)/(3*(L+1)))

def ideal (n L l R b : ℕ) : ℝ :=
  (M n/alpha * log (1+(b:ℝ)/R)/b - R) / depth n L l

def H (n L l R b : ℕ) := ⌊ideal n L l R b + 1/2⌋₊

def blocks (n L : ℕ) : ℕ → ℕ → List ℕ → List (ℕ × ℕ)
  | _, _, [] => []
  | l, R, b::xs => (b, H n L l R b) :: blocks n L (l+1) (R+b) xs

def Hfirst (n : ℕ) (t : List ℕ) := H n (t.length+1) 1 (N n) (B n)

def rest (n : ℕ) (t : List ℕ) := blocks n (t.length+1) 2 (N n+B n) t

def Constructed (γ : ℝ) (n : ℕ) (row : List ℕ) : Prop :=
  (N n:ℝ) < goal γ n ∧ ∃ t : List ℕ, Chain γ n (N n+B n) t ∧
    ∃ x y : ℕ, Hfirst n t ≤ y ∧ y < Hfirst n t + N n ∧
      row = Fit.shape (N n) (B n) x y (expand (rest n t)) ∧ row.sum = n

@[simp] theorem counts_blocks (n L : ℕ) (t : List ℕ) (l R : ℕ) :
    counts (blocks n L l R t) = t := by
  induction t generalizing l R with
  | nil => rfl
  | cons b xs ih =>
    simp only [blocks,counts,List.map_cons,Prod.fst]
    exact congrArg (List.cons b) (ih (l+1) (R+b))

theorem rest_length (n : ℕ) (t : List ℕ) : (expand (rest n t)).length = t.sum := by
  rw [lengths,rest,counts_blocks]
end OPAC038.AllScale
