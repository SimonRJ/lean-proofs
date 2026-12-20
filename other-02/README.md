# Other-02 in Lean 4: the degree-eight case of Gupta's degree bound

This repository is a Lean 4 check of the logical argument of

> Simon Watts, *The degree-eight case of the Miura-ori flip-graph degree bound*, Zenodo preprint (2026), [doi:10.5281/zenodo.22073084](https://doi.org/10.5281/zenodo.22073084).

The problem was posed by Gupta ([arXiv 2607.05567](https://arxiv.org/abs/2607.05567)). It is Other-02 on [simonrj.github.io](https://simonrj.github.io/#other-02).

The proof uses Lean 4.19.0 and Mathlib v4.19.0. It contains no `sorry`, no `admit` and no new axioms. Every main theorem depends only on Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound`.

## In short

This is a **conditional** verification. The paper's main theorem is proved in Lean from two clearly named premises, `GuptaInputs` and `TransferTables`. Those premises are results quoted from Gupta, the paper's own Theorem 3.1, and two tables of computer counts. They are stated in Lean but **not proved** here. Every step of the paper's own argument that turns those inputs into the theorem is proved.

## The definitions

All counts are defined directly in Lean (`Other02/Defs.lean`, `Other02/Main.lean`), so the premises talk about real objects, not placeholders.

* A height function on the m × n grid changes by exactly 1 along every grid edge and is 0 at the corner (0, 0).
* N_{(a,b)}(m, n) (`Nsplit`) is the number of height functions with exactly a strict local minima and b strict local maxima.
* E_d(m, n) (`Ecount`) is the number of height functions with exactly d strict local extrema. In Gupta's model each strict local extremum gives one flip, so this is the number of flip-graph vertices of degree d. E₈ is `E8`.
* R_{(a,b)} (`R`) is the remainder N_{(a,b)} − 2f_{(a,b)}(n) − 2f_{(a,b)}(m) of the paper's equation (5), and A₈ (`A8`) is E₈ − 4·C(m−2, 6) − 4·C(n−2, 6), its equation (10).
* The polynomial p̂₈ (`p8hat`), Table 1 (`table1`), Table 2 (`table2`) and the Appendix A coefficients (`a8c`) are typed in from the paper.

## What is proved with no premises

| Paper | Lean name | What it says |
| --- | --- | --- |
| Equation (1) at d = 8 | `Miura8.Ecount_eight` | E₈ = 2N_{(1,7)} + 2N_{(2,6)} + 2N_{(3,5)} + N_{(4,4)}, using the symmetry h ↦ −h. |
| Transposition symmetry | `Miura8.Ecount_comm` | E_d(m, n) = E_d(n, m). |
| Lemma 5.1 | `Miura8.six_row_unique` | A symmetric polynomial of degree ≤ 6 in each variable, with no m⁶n⁶ term, that vanishes on the 6 × 7 block 7 ≤ m ≤ 12, 7 ≤ n ≤ 13 is zero. |
| Lemma 7.2 | `Miura8.bivariate_low_degree`, `Miura8.univariate_low_degree` | A polynomial of degree ≤ 6 in each variable that grows no faster than (m + n)⁵ has no terms of total degree above 5; the one-variable version too. |

## What is proved from the premises

Each of these takes `GuptaInputs` and `TransferTables` as explicit arguments.

| Paper | Lean name | What it says |
| --- | --- | --- |
| Theorem 1.1 | `Miura8.degree_eight_remainder_bound` | For each split a + b = 8 with 1 ≤ a ≤ b: on m, n ≥ 7 the remainder R_{(a,b)} is a Mathlib `MvPolynomial` of total degree ≤ 5; and for each fixed m (or n) from 2 to 6 it is a `Polynomial` of degree ≤ 5 in the other variable on that variable ≥ 7. |
| Theorem 1.1, coefficient form | `Miura8.remainder_bound` | The same, with explicit coefficient arrays. |
| Proposition 6.1 | `Miura8.E8_eq_p8hat` | E₈(m, n) = p̂₈(m, n) for all m, n ≥ 7. |
| Proposition 7.1 | `Miura8.aggregate_degree_five` | A₈ equals the Appendix A polynomial on m, n ≥ 7; it has total degree exactly 5, with leading coefficient 2/15 on m⁵. |

## The premises, stated in Lean but not proved

`GuptaInputs` (in `Other02/Main.lean`) has six fields:

| Field | Source | Statement |
| --- | --- | --- |
| `P8_exists` | Gupta, Theorem 8.9 | On m, n ≥ 7, E₈ agrees with a symmetric polynomial of degree ≤ 6 in each variable. |
| `E8_growth` | Paper's Lemma 4.1, from Gupta's Corollary 3.7 | E₈(m, n) ≤ C(m + n)¹¹ on m, n ≥ 7. |
| `R_nonneg` | Gupta, Lemmas 6.2–6.3 | Every remainder R_{(a,b)} is ≥ 0 for m, n ≥ 2. |
| `N_high` | Paper's Theorem 3.1 | On m, n ≥ 7, each N_{(a,b)} is a polynomial of degree ≤ 6 in each variable. |
| `N_row` | Paper's Theorem 3.1 | For each fixed m ≥ 2, each N_{(a,b)} is a polynomial of degree ≤ 6 in n on n ≥ 7. |
| `N_col` | Paper's Theorem 3.1 | The same with m and n swapped. |

The paper proves Theorem 3.1 by refining Gupta's Lemmas 8.1–8.8. That proof is not formalised here.

`TransferTables` has two fields: `table1_eq` says E₈ equals Table 1 for 7 ≤ m ≤ 12, 7 ≤ n ≤ 13, and `table2_eq` says A₈ equals Table 2 for 2 ≤ m ≤ 6, 7 ≤ n ≤ 13. These are computer counts by the paper's transfer-matrix verifier. They are not recomputed in Lean.

Running `lake env lean CheckAll.lean` prints both structures in full, so you can read exactly what is assumed.

## Files

| File | Contents |
| --- | --- |
| `lean/Other02/PolyLemmas.lean` | Coefficient polynomials, Vandermonde-type uniqueness and growth lemmas (Lemma 7.2) |
| `lean/Other02/Defs.lean` | Height functions, strict extrema, N_{(a,b)}, E_d, equation (1) and transposition |
| `lean/Other02/Main.lean` | The data from the paper, the two premise structures, Lemma 5.1, Propositions 6.1 and 7.1 and Theorem 1.1 |
| `lean/CheckAll.lean` | Prints the premises, each main statement and its axioms |
| `lean/axioms.txt` | Output of `CheckAll.lean` from a clean build |
| `SHA256SUMS` | Checksums of the Lean sources and `axioms.txt` |

## How to check it

You need [elan](https://github.com/leanprover/elan). From a fresh clone:

```
cd lean
lake exe cache get
lake build
lake env lean CheckAll.lean
```

`lake build` should end with `Build completed successfully.` The last command prints `GuptaInputs`, `TransferTables`, every main theorem and the line `depends on axioms: [propext, Classical.choice, Quot.sound]` for each, matching `lean/axioms.txt`. To check that no proof is skipped, run `grep -rnE "sorry|admit|^axiom" lean/Other02` and expect no output.

## Provenance

The Lean code was written with AI assistance for Simon Watts in December 2026 and checked by the Lean kernel. The kernel check is the guarantee, not the author.

## Licence

The code is under the MIT licence (see `LICENSE`). The paper is on Zenodo under its own licence.
