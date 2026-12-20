/-
OPAC-005: BG-rank-refined five-core crank positivity.
Definitions faithful to Stanton OPAC-005 / Xiong arXiv:2610.28186 §1.
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Tactic

@[expose] public section

namespace Opac005

open scoped LaurentPolynomial

/-- BG-rank: checkerboard sum, +1 at corner cell (0-indexed cells). -/
def bgRank (μ : YoungDiagram) : ℤ :=
  ∑ c ∈ μ.cells, (-1 : ℤ) ^ (c.1 + c.2)

/-- Number of cells with content `col - row ≡ r (mod 5)`. -/
def contentCount (r : ℕ) (μ : YoungDiagram) : ℕ :=
  (μ.cells.filter fun c ↦ ((c.2 : ℤ) - (c.1 : ℤ)) % 5 = (r : ℤ)).card

/-- Prescribed integer five-core crank lift `1 + 2(R₀-R₄) + R₁ - R₃`. -/
def fiveCoreCrank (μ : YoungDiagram) : ℤ :=
  1 + 2 * ((contentCount 0 μ : ℤ) - (contentCount 4 μ : ℤ))
    + (contentCount 1 μ : ℤ) - (contentCount 3 μ : ℤ)

def partBgRank {n : ℕ} (p : Nat.Partition n) : ℤ :=
  bgRank (YoungDiagram.ofPartition p)

def partCrank {n : ℕ} (p : Nat.Partition n) : ℤ :=
  fiveCoreCrank (YoungDiagram.ofPartition p)

/-- `K_{n,j}(z) = Σ_{λ ⊢ 5n+4, BG(λ)=j} z^{cc(λ)}`. -/
noncomputable def crankPoly (n : ℕ) (j : ℤ) : LaurentPolynomial ℤ :=
  ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition (5 * n + 4) ↦ partBgRank p = j),
    LaurentPolynomial.T (partCrank p)

/-- `[5]_z = 1 + z + z² + z³ + z⁴`. -/
noncomputable def fiveCyclotomic : LaurentPolynomial ℤ :=
  1 + LaurentPolynomial.T 1 + LaurentPolynomial.T 2
    + LaurentPolynomial.T 3 + LaurentPolynomial.T 4

def IsNonnegLaurent (H : LaurentPolynomial ℤ) : Prop :=
  ∀ k : ℤ, 0 ≤ H.coeff k

end Opac005
