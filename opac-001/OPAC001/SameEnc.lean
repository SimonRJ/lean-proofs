/-
Same-size cycles for the `m = 5` starPerm residual: region codes
(draft, local only, not part of upstream).

A residual region is given by its Durfee size `d` and, for each `j < d`, the block remainder
`r_j < 4` and the arm offset `c_j ≤ r_j`. It is encoded as the number
`d + 10 * Σ_j 10^j * idx (r_j, c_j)` with `idx r c = r (r + 1) / 2 + c ≤ 9`.
-/
import OPAC001.InertFiveSD

namespace OPAC001
namespace InertFive

instance instDecRes5 (d : ℕ) (a b : ℕ → ℕ) : Decidable (Res5 d a b) :=
  decidable_of_iff
    ((∀ i < d, ¬ InBlock 5 (a i + b i) (a i)) ∧
      (∀ q < d, cand2 d q → ¬ sTable52.CM (gMs 5 2 (sz a b) q) (gE0 5 2 a b q)) ∧
      (∀ q < d, cand3 d q → ¬ sTable53.CM (gMs 5 3 (sz a b) q) (gE0 5 3 a b q)) ∧
      ¬ CrystalAtO starOrder 5 d a b)
    (by
      unfold Res5
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1, fun q hq => h2 q ?_ hq, fun q hq => h3 q ?_ hq, h4⟩
        · unfold cand2 at hq; omega
        · unfold cand3 at hq; omega
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, fun q _ hq => h2 q hq, fun q _ hq => h3 q hq, h4⟩)

/-! ### Encoding regions -/

def idx (r c : ℕ) : ℕ := r * (r + 1) / 2 + c
def rOf (i : ℕ) : ℕ := [0, 1, 1, 2, 2, 2, 3, 3, 3, 3].getD i 0
def cOf (i : ℕ) : ℕ := [0, 0, 1, 0, 1, 2, 0, 1, 2, 3].getD i 0
/-- Decimal digit `j` of `x`. -/
def dig (x j : ℕ) : ℕ := x / 10 ^ j % 10

/-- Little-endian decimal value of a digit list. -/
def keyL : List ℕ → ℕ
  | [] => 0
  | i :: l => i + 10 * keyL l

/-- The code of the region containing the Durfee data `(d, a, b)`. -/
def codeOf (d : ℕ) (a b : ℕ → ℕ) : ℕ :=
  keyL (d :: (List.range d).map fun j => idx ((a j + b j) % 5) (a j - 5 * ((a j + b j) / 5)))

/-- Corner arm data of a region code. -/
def decA (x j : ℕ) : ℕ := if j < dig x 0 then cOf (dig x (j + 1)) else 0
/-- Corner leg data of a region code. -/
def decB (x j : ℕ) : ℕ := if j < dig x 0 then rOf (dig x (j + 1)) - cOf (dig x (j + 1)) else 0

/-- `Σ_j (j + 1) r_j`: the size contributed by the remainders. -/
def CS (x : ℕ) : ℕ := ((List.range (dig x 0)).map fun j => (j + 1) * rOf (dig x (j + 1))).sum
/-- `Σ_j (2 c_j - r_j)`: the rank of the corner. -/
def RK (x : ℕ) : ℤ :=
  ((List.range (dig x 0)).map fun j => 2 * (cOf (dig x (j + 1)) : ℤ) - rOf (dig x (j + 1))).sum


def look : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (k, v) :: es, x => if x = k then some v else look es x

/-- A table entry is a residual corner whose code reads back correctly. -/
def GoodKey (x : ℕ) : Prop :=
  dig x 0 ≤ 6 ∧ Res5 (dig x 0) (decA x) (decB x) ∧ codeOf (dig x 0) (decA x) (decB x) = x

/-- Consecutive entries have the same Durfee size and remainder size, and rank one higher. -/
def GoodPair (x y : ℕ) : Prop := dig y 0 = dig x 0 ∧ CS y = CS x ∧ (RK y - RK x) % 5 = 1

instance (x : ℕ) : Decidable (GoodKey x) := by unfold GoodKey; infer_instance
instance (x y : ℕ) : Decidable (GoodPair x y) := by unfold GoodPair; infer_instance

end InertFive
end OPAC001
