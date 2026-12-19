# Stanley Problem 24: the monotone column permanent

A complete Lean 4 / Mathlib formalisation of Stanley's Problem 24 and of the
stronger multivariate real-stability theorem of
Brändén–Haglund–Visontai–Wagner.

## Statements proved

**Stanley Problem 24** (R. P. Stanley, *Positivity Problems and Conjectures in
Algebraic Combinatorics*, Problem 24; attributed there to
Haglund–Ono–Wagner). Let `A` be a real `n × n` matrix whose columns are
weakly increasing. Then `per(xJ + A)`, where `J` is the all-ones matrix, has
only real zeros.

In Lean (`Stanley24/Main.lean`):

```lean
theorem stanley24 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ j i k, i ≤ k → A i j ≤ A k j) :
    diagonalPermanent A ≠ 0 ∧ (diagonalPermanent A).Splits ∧
      (diagonalPermanent A).coeff n = n.factorial
```

where `diagonalPermanent A = Matrix.permanent (fun i j ↦ X + C (A i j))`.
`Polynomial.Splits` over `ℝ` says the polynomial splits into linear factors
over `ℝ`, i.e. every complex zero is real, counting multiplicity. The
conclusion also records that the polynomial is nonzero and that the
coefficient of `xⁿ` is `n!`, so it has degree exactly `n` (for `n = 0` it is
the constant `1`). The entries of `A` are arbitrary real numbers: no
nonnegativity, no `{0,1}` restriction, no row monotonicity.

**Multivariate strengthening** (P. Brändén, J. Haglund, M. Visontai,
D. G. Wagner, *Proof of the monotone column permanent conjecture*,
[arXiv:1010.2565](https://arxiv.org/abs/1010.2565)). If every column of `A`
is weakly monotone, then the multivariate column permanent
`per(zⱼ + aᵢⱼ)` is real stable: it has no zero with all coordinates in the
open upper half-plane. Both conventions are proved:

```lean
theorem stableOn_columnPoly_of_decreasing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdec : ∀ j i k, i ≤ k → A k j ≤ A i j) :
    StableOn Set.univ (columnPoly A)

theorem stableOn_columnPoly_of_increasing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hinc : ∀ j i k, i ≤ k → A i j ≤ A k j) :
    StableOn Set.univ (columnPoly A)
```

where `columnPoly A = Matrix.permanent (fun i j ↦ X j + C (A i j))` in
`MvPolynomial (Fin n) ℝ`, and `StableOn S f` means `f` has no zero at any
point whose `S`-coordinates lie in the open upper half-plane. The decreasing
form is the Brändén–Haglund–Visontai–Wagner convention; the increasing form
follows by reversing the row order, which does not change the permanent.
Stanley's univariate statement is the diagonalisation `zⱼ = x`, together
with conjugation to exclude zeros in the lower half-plane.

## Proof outline

The argument follows Brändén–Haglund–Visontai–Wagner, with the
Borcea–Brändén / proper-position machinery replaced by elementary pointwise
arguments, so no general theory of stability preservers is needed.

- `Stanley24/Permanent.lean` — permanent API missing from Mathlib: cofactor
  expansion along a row or column, behaviour under ring homomorphisms,
  column scaling, the permanent of the all-ones matrix, equality of
  submatrix permanents under row reindexing with the same range, and
  partial derivatives of a permanent.
- `Stanley24/Stability.lean` — real stability on a set of active variables
  for polynomials affine in each active variable (affineness is taken at the
  level of evaluations). Key lemmas:
  - the *derivative-ratio lemma*: if `f` is stable and affine in an active
    variable `i`, then `Im (∂ᵢf(z) / f(z)) ≤ 0` at upper-half-plane points
    `z` (the root in the `i`-th coordinate must lie in the closed lower
    half-plane);
  - the *operator step*: `C k * f + X ν * ∑ w ∈ T, pderiv w f` is stable
    for `k > 0` and `ν` a new variable, proved directly from the
    derivative-ratio lemma in place of the Borcea–Brändén symbol criterion;
  - *real specialisation*: specialising an active variable at a real number
    preserves stability (for a nonzero specialisation), proved by a
    maximum-modulus argument applied to the root branch
    `s(t) = -g(z + tu) / ∂ᵢf(z + tu)`.
- `Stanley24/Ferrers.lean` — for a Ferrers `{0,1}`-matrix `A` (weakly
  decreasing down columns, weakly increasing across rows), the bivariate
  permanent `per B(A)` with entries `yⱼ` where `aᵢⱼ = 1` and `xᵢ` where
  `aᵢⱼ = 0` is real stable. This is by induction on `n`, using the
  Brändén–Haglund–Visontai–Wagner recurrence (their Lemma 3.3)
  `per B(A) = xₙ (k · per B(A°) + yₙ ∑_{w ∈ T} ∂_w per B(A°))` when
  `aₙₙ = 0`, where `A°` deletes the last row and column and `k` counts the
  zeros in the last column; the case `aₙₙ = 1` is reduced to the first by
  the duality `A ↦ 1 - Aᵀ`, which swaps the two sets of variables. The
  recurrence is exactly of the shape handled by the operator step.
- `Stanley24/Main.lean` — specialising the row variables of `per B(A)` at
  `1` and substituting `yⱼ = 1 + zⱼ⁻¹` (which maps the upper half-plane to
  the lower, then conjugating) gives stability of `per(zⱼ + aᵢⱼ)` for
  Ferrers `A`; sorting columns by their number of ones extends this to all
  monotone `{0,1}`-columns. Columns are then replaced one at a time by the
  columns of a general weakly decreasing `A`: pointwise, the admissible
  columns form a convex cone, and a decreasing column is a nonnegative
  combination of threshold `{0,1}`-columns up to a multiple of the all-ones
  column (Abel summation), with `-1` also admissible by translation. Row
  reversal gives the increasing convention, and diagonalising gives
  Stanley's statement.

## Verification

- Lean / Mathlib `v4.37.1` (see `lean-toolchain` and `lakefile.toml`).
- `lake build` builds the library `Stanley24` (about 2,100 lines).
- `AxiomCheck.lean` prints the axioms used by
  `stableOn_columnPoly_of_decreasing`, `stableOn_columnPoly_of_increasing`
  and `stanley24`; each depends only on the standard axioms `propext`,
  `Classical.choice` and `Quot.sound`. There is no `sorry`, `admit`,
  `native_decide`, or custom axiom anywhere in the development.

## Attribution and independence

The mathematics is due to Haglund–Ono–Wagner (conjecture), Stanley
(Problem 24), and Brändén–Haglund–Visontai–Wagner
([arXiv:1010.2565](https://arxiv.org/abs/1010.2565), proof), whose argument
this formalisation follows in the elementary form described above.

An independent Lean formalisation of the same results already exists in Per
Alexandersson's [RealRooted](https://github.com/PerAlexandersson/RealRooted)
repository (Apache-2.0). This development does not reuse or copy that code;
it was written independently, on Lean/Mathlib `v4.37.1`, for this project.

## Licence

MIT; see `LICENSE`. Copyright (c) 2026 Simon Watts.
