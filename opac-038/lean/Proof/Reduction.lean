import Character
import SignRow
import Blocks

/-!
# Exact reduction of the proposed disproof

This module deliberately states the required estimates as hypotheses.
In particular, 'coefficientLoss' is NOT proved to have density zero here.
'EventualMaximum' is the OPAC question expressed using the Frobenius
coefficient definition of a row, and the parity definition of sign.
-/

namespace OPAC038.Reduction
open Singletons SignRow Character

def Valid (n : Nat) (row : List Nat) : Prop :=
  row.sum = n ∧ row.Pairwise (· ≥ ·) ∧ ∀ t ∈ row, 0 < t

def negCount (n : Nat) (row : List Nat) : Nat :=
  ((columns n).filter (negative n row)).length

def signCount (n : Nat) : Nat := ((columns n).filter (signNeg n)).length

def EventualMaximum : Prop :=
  ∃ n₀, ∀ n, n₀ ≤ n → ∀ row, Valid n row → negCount n row ≤ signCount n

/-- The coefficient of (S_{-1} S_1 - m_1) times the reduced product. -/
def gap (n : Nat) (row : List Nat) (f : Nat → Nat) : Int :=
  let r := row.length-1
  let a := base n r f
  power r (-1) (power r 1 a) (target row) - Int.ofNat (f 1) * a (target row)

/-- Explicit set on which the coefficient comparison is unsuccessful. -/
def miss (n d : Nat) (row : List Nat) (f : Nat → Nat) : Bool :=
  decide (1 ≤ f 1 ∧ f 1 ≤ d ∧ gap n row f ≤ 0)

def coefficientLoss (n d : Nat) (row : List Nat) : Nat :=
  ((columns n).filter (miss n d row)).length

theorem value_add_gap (n : Nat) (row : List Nat) (f : Nat → Nat)
    (last : row.getLast? = some 1) (hm : 1 ≤ f 1) :
    value n row f + gap n row f = 0 := by
  rw [extract n row f last hm]
  unfold gap
  dsimp only
  omega

/-- Count all columns with 1 ≤ m₁ ≤ d, subtracting only failed comparisons.
No analytic assumption and no independence assumption occur here. -/
theorem transfer_exact (n d : Nat) (row : List Nat) (hd : d < n)
    (last : row.getLast? = some 1) :
    p (n-1) ≤ p (n-(d+1)) + coefficientLoss n d row + negCount n row := by
  apply transfer n d hd (miss n d row) (negative n row)
  intro f _ hm hmd hg
  have hc := value_add_gap n row f last hm
  simp only [miss, decide_eq_false_iff_not] at hg
  have hu : ¬gap n row f ≤ 0 := fun h => hg ⟨hm,hmd,h⟩
  apply decide_eq_true
  omega

theorem beats_sign (n d : Nat) (row : List Nat) (hn : 3 ≤ n) (hd : d < n)
    (last : row.getLast? = some 1)
    (budget : p n + 2 * (p (n-(d+1)) + coefficientLoss n d row) ≤ 2 * p (n-1)) :
    signCount n < negCount n row := by
  have h := transfer_exact n d row hd last
  have hs : 2 * signCount n < p n := sign_lt_half n hn
  omega

/-- Rational arithmetic, so that vanishing-error claims can be read directly
as natural-number inequalities. -/
theorem ratio_bound {P U V E C a b k : Nat}
    (count : U ≤ V + E + C)
    (one : k * P ≤ k * U + P)
    (upper : k * (b * V) ≤ k * (a * P) + b * P)
    (exceptional : k * E ≤ P) :
    k * (b * P) ≤ k * (b * C) + k * (a * P) + 3 * (b * P) := by
  have v := Nat.mul_le_mul_left b one
  rw [Nat.mul_add, Nat.mul_left_comm b k, Nat.mul_left_comm b k U] at v
  have w := Nat.mul_le_mul_left b exceptional
  rw [Nat.mul_left_comm b k] at w
  have z := Nat.mul_le_mul_left k (Nat.mul_le_mul_left b count)
  simp only [Nat.mul_add] at z
  omega

/-- A candidate has size at least its index, and ends in the added cell. -/
structure Candidate (M : Nat) where
  row : List Nat
  valid : Valid row.sum row
  last : row.getLast? = some 1
  large : M ≤ row.sum

def cut (M : Nat) := 3 * M / 5

def size {M : Nat} (c : Candidate M) := c.row.sum

def loss {M : Nat} (c : Candidate M) := coefficientLoss (size c) (cut M) c.row

def count {M : Nat} (c : Candidate M) := negCount (size c) c.row

/-- Construct a candidate using the checked block and rounding lemmas.
Later heights h and the first block size N are parameters. -/
def fromBlocks {M u v N L : Nat} (h : Nat → Nat) (hM : 2 ≤ M) (hv : 0 < v)
    (hu : 1000 * u ≤ v) (hN : v ≤ u*N) (hs : 25*(N*N) < 16*M)
    (hc : Blocks.FirstCrossing M u v N L)
    (hb : 1 < h L) (hd : ∀ i, 1 ≤ i → i < L → h (i+1) < h i)
    (hw : 1 + Blocks.laterWeight u v N h L + N*h 1 + N ≤ M*M) : Candidate M := by
  have a := Blocks.construction h hM hv hu hN hs hc hb hd hw
  refine ⟨Blocks.shape M u v N h L, ⟨rfl,a.1,a.2.1⟩, ?_, a.2.2.2.2.1⟩
  obtain ⟨xs,eq,_⟩ := a.2.2.1
  rw [eq]
  simp

/-- Only a cofinal subsequence is needed. Even equality with one half of
the columns suffices, allowing a loss of 34 per 1000 with these ratios. -/
theorem cofinal_disproof
    (witness : ∀ B : Nat, ∃ M : Nat, B ≤ M ∧ ∃ c : Candidate M,
      999 * p (size c) ≤ 1000 * p (size c - 1) ∧
      1000 * p (size c - (cut M + 1)) ≤ 465 * p (size c) ∧
      1000 * loss c ≤ 34 * p (size c)) :
    ¬ EventualMaximum := by
  rintro ⟨n₀, maximal⟩
  obtain ⟨M, hB, c, h1, h2, h3⟩ := witness (n₀+3)
  have big : M ≤ size c := c.large
  have hd : cut M < size c := by unfold cut; omega
  have hv := maximal (size c) (by omega) c.row c.valid
  have hw : signCount (size c) < negCount (size c) c.row := by
    apply beats_sign (size c) (cut M) c.row (by omega) hd c.last
    unfold loss at h3
    omega
  exact Nat.not_lt_of_le hv hw

/-- The three asymptotic inputs, expressed with tolerance 1/k.
The first two concern the partition function. The third is the central
unresolved coefficient estimate. -/
def Inputs (c : ∀ M, Candidate M) (a b : Nat) : Prop :=
  ∀ k : Nat, 0 < k → ∃ B, ∀ M, B ≤ M →
    let n := size (c M)
    k * p n ≤ k * p (n-1) + p n ∧
    k * (b * p (n - (cut M+1))) ≤ k * (a * p n) + b * p n ∧
    k * loss (c M) ≤ p n

/-- For b positive, if the partition tail has upper limit at most a/b, the lower limit
for the row proportion is at least 1-a/b. No limits are evaluated here.
For each k the finite error is at most 3/k. -/
theorem lower_bound (c : ∀ M, Candidate M) (a b : Nat) (h : Inputs c a b)
    (k : Nat) (hk : 0 < k) :
    ∃ B, ∀ M, B ≤ M →
      let P := p (size (c M))
      k * (b * P) ≤ k * (b * count (c M)) + k * (a * P) + 3 * (b * P) := by
  obtain ⟨B,H⟩ := h k hk
  refine ⟨B+1, ?_⟩
  intro M hm
  obtain ⟨h1,h2,h3⟩ := H M (by omega)
  have hn : M ≤ size (c M) := (c M).large
  have he : cut M < size (c M) := by unfold cut; omega
  exact ratio_bound (transfer_exact (size (c M)) (cut M) (c M).row he (c M).last)
    h1 h2 h3

/-- A concrete consequence from the upper bound .464 on the tail.
This final theorem retains its hypothesis 'h'. It is not an unconditional
proof of the negation of the OPAC statement. -/
theorem conditional_disproof (c : ∀ M, Candidate M) (h : Inputs c 464 1000) :
    ¬ EventualMaximum := by
  obtain ⟨B,H⟩ := h 1000 (by decide)
  apply cofinal_disproof
  intro n
  let M := B+n
  obtain ⟨h1,h2,h3⟩ := H M (by unfold M; omega)
  exact ⟨M, by unfold M; omega, c M, by omega, by omega, by omega⟩

end OPAC038.Reduction
