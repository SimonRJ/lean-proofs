/-
Copyright (c) 2026 Simon Watts. Released under the MIT licence.

# Same-size cycles for the `m = 7` starPerm residual: region codes

The `m = 7` version of `SameEnc.lean`. A residual region is given by its Durfee size `d` and,
for each `j < d`, the block remainder `r_j < 6` and the arm offset `c_j ≤ r_j`. It is encoded
as `d + 100 * Σ_j 100^j * idx (r_j, c_j)` with `idx r c = r (r + 1) / 2 + c ≤ 20`.
-/
import OPAC001.InertSeven

namespace OPAC001
namespace InertSeven

instance instDecRes7 (d : ℕ) (a b : ℕ → ℕ) : Decidable (Res7 d a b) :=
  decidable_of_iff
    ((∀ i < d, ¬ InBlock 7 (a i + b i) (a i)) ∧
      (∀ q < d, cand2 d q → ¬ sTable72.CM (gMs 7 2 (sz a b) q) (gE0 7 2 a b q)) ∧
      (∀ q < d, cand3 d q → ¬ sTable73.CM (gMs 7 3 (sz a b) q) (gE0 7 3 a b q)) ∧
      ¬ CrystalAtO starOrder 7 d a b)
    (by
      unfold Res7
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨h1, fun q hq => h2 q ?_ hq, fun q hq => h3 q ?_ hq, h4⟩
        · unfold cand2 at hq; omega
        · unfold cand3 at hq; omega
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨h1, fun q _ hq => h2 q hq, fun q _ hq => h3 q hq, h4⟩)

/-! ### Encoding regions -/

def idx (r c : ℕ) : ℕ := r * (r + 1) / 2 + c
def rOf (i : ℕ) : ℕ := [0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5].getD i 0
def cOf (i : ℕ) : ℕ := [0, 0, 1, 0, 1, 2, 0, 1, 2, 3, 0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 5].getD i 0
/-- Base-100 digit `j` of `x`. -/
def dig (x j : ℕ) : ℕ := x / 100 ^ j % 100

/-- Little-endian base-100 value of a digit list. -/
def keyL : List ℕ → ℕ
  | [] => 0
  | i :: l => i + 100 * keyL l

/-- The code of the region containing the Durfee data `(d, a, b)`. -/
def codeOf (d : ℕ) (a b : ℕ → ℕ) : ℕ :=
  keyL (d :: (List.range d).map fun j => idx ((a j + b j) % 7) (a j - 7 * ((a j + b j) / 7)))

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
  dig x 0 ≤ 9 ∧ Res7 (dig x 0) (decA x) (decB x) ∧ codeOf (dig x 0) (decA x) (decB x) = x

/-- Consecutive entries have the same Durfee size and remainder size, and rank one higher. -/
def GoodPair (x y : ℕ) : Prop := dig y 0 = dig x 0 ∧ CS y = CS x ∧ (RK y - RK x) % 7 = 1

instance (x : ℕ) : Decidable (GoodKey x) := by unfold GoodKey; infer_instance
instance (x y : ℕ) : Decidable (GoodPair x y) := by unfold GoodPair; infer_instance

/-- Two Durfee data with the same remainders and arm offsets have the same code. -/
theorem codeOf_congr {d : ℕ} {a b a' b' : ℕ → ℕ}
    (h : ∀ j < d, (a j + b j) % 7 = (a' j + b' j) % 7 ∧
      a j - 7 * ((a j + b j) / 7) = a' j - 7 * ((a' j + b' j) / 7)) :
    codeOf d a b = codeOf d a' b' := by
  unfold codeOf
  congr 2
  refine List.map_congr_left fun j hj => ?_
  have := h j (List.mem_range.1 hj)
  rw [this.1, this.2]

end InertSeven
end OPAC001
