# OPAC-021/022: generalized Greene–Kleitman duality in Lean 4

Formalisation of Frank Y. Lu, *A Generalization of the
Greene–Kleitman Duality Theorem*, [arXiv:2101.11078](https://arxiv.org/abs/2101.11078):
Theorem 2.1 (the generalized Greene–Kleitman theorem, OPAC-022)
and Corollary 7.1 (the localized Greene theorem for permutations,
OPAC-021; originally Lewis–Lyu–Pylyavskyy–Sen).


> **Repository structure.** This repository (`SimonRJ/opac-022`) holds the
> canonical shared development proving both OPAC-022 and OPAC-021.
> The companion repository
> [SimonRJ/opac-021](https://github.com/SimonRJ/opac-021) is a thin
> re-export of `GreeneKleitman.opac021` depending on this repository,
> so the proof code lives in exactly one place.

**Status: fully Lean-verified (2026-12-19).** About 8,000 lines on
Lean/Mathlib v4.37.1 (latest stable, checked 2026-12-19). Clean
build from a deleted `.lake/build`, no `sorry`/`admit`/
`native_decide` or custom axioms, and the headline theorems depend
only on the standard axioms `propext`, `Classical.choice`,
`Quot.sound` (see `AxiomCheck.lean`):

- `GreeneKleitman.opac022` — Lu Theorem 2.1 for reindexed data
  (`GreeneData n`): the gains `lam`, `mu` are antitone, sum to
  `n`, vanish from `n` on, and are conjugate
  (`mu q = #{i < n | q < lam i}`).
- `GreeneKleitman.lu_theorem_2_1_general` — the same theorem in
  Lu's original generality: poset on a finite type `α`, bijection
  `h : α ≃ Fin (card α)`, relation `C` satisfying Lu's (1)–(3),
  with `A'`/`D'` defined directly on `α`.
- `GreeneKleitman.opac021` — Lu Corollary 7.1: for a permutation
  `σ`, the gains of `A*` (ascent scores of disjoint subsequences)
  and `D*` (longest descending subsequences in consecutive blocks)
  are conjugate partitions of `n`.

OPAC-021 originally asked for a *direct* proof avoiding the
box–ball system. That is a proof-route property, not part of the
proposition: the formalised proof follows Lu's combinatorial
min-cost-flow argument (generalising Frank's proof of
Greene–Kleitman) and uses no box–ball dynamics, which is the sense
in which Lu resolves OPAC-021. OPAC-022 asked for localized
Greene–Kleitman invariants specialising to `A*`, `D*`; Lu's answer
uses extra data `(P, h, C_P)`, not `P` alone, and the
specialisation identification is Corollary 7.1 above.

## The statements (Lu §2 and §7)

Lu's data: a poset `P` on elements `e₁, …, eₙ`, a bijection
`h : P → {1, …, n}`, and a set `C_P` of pairs of distinct elements
with

1. `x < y` in `P` and `h x < h y` imply `(x, y) ∈ C_P`;
2. `(x, y) ∈ C_P` implies `h x < h y`;
3. `C_P` is transitive.

A sequence of distinct elements is *adjacentable* if consecutive
terms are related by `C_P`, and *`h`-ordered* if their `h`-values
increase.  For an adjacentable sequence `S`, `asc(S)` is `0` if `S`
is empty, else one plus the number of indices `j` with
`sⱼ < sⱼ₊₁` in `P`.  For an `h`-ordered sequence `S`, `desc(S)` is
the length of the longest subsequence in which no earlier term is
`<` a later term in `P`.  Two disjoint `h`-ordered sequences are
*semi-overlapping* if some term of each is `C_P`-related to a term
of the other (in the two directions).  Then

- `A'_k` is the maximum of `asc(S₁) + ⋯ + asc(Sₖ)` over `k`
  pairwise disjoint adjacentable sequences;
- `D'_k` is the maximum of `desc(S₁) + ⋯ + desc(Sₖ)` over `k`
  pairwise disjoint `h`-ordered sequences, no two semi-overlapping.

**Theorem 2.1 (Lu).** With `λ₁ = A'_1`, `λₖ = A'_k - A'_{k-1}`
(`k ≥ 2`) and `μ₁ = D'_1`, `μₖ = D'_k - D'_{k-1}`, the sums
`n = λ₁ + λ₂ + ⋯` and `n = μ₁ + μ₂ + ⋯` are partitions, and they
are conjugate partitions.

**Corollary 7.1 (Lu; localized Greene).** For a permutation `σ` of
`{1, …, n}`, let `A*_k` be the maximal sum of the ascents of `k`
disjoint subsequences of `σ(1), …, σ(n)` (ascent of a subsequence:
one plus the number of indices where it increases, `0` if empty)
and `D*_k` the maximal sum, over `k` consecutive blocks of the
sequence, of the lengths of their longest descending subsequences.
Then `λₖ = A*_k - A*_{k-1}` and `μₖ = D*_k - D*_{k-1}` give
conjugate partitions of `n`.  Lu obtains this from Theorem 2.1 with
`P` the natural order, `h = σ⁻¹`, and `C_P` the full `h`-order;
the classical Greene–Kleitman theorem is Corollary 7.2 (`h` a
linear extension, `C_P = {(x, y) : x < y}`).

## Statement fidelity / design choices

- **Reindexing by `h`.** Elements are reindexed by `h` once and for
  all: the element in position `i` (0-based) is `h⁻¹(i+1)`, so
  elements are `Fin n`, `h` is the identity, and Lu's condition (2)
  becomes `C i j → i < j` in the natural order on `Fin n`.  The
  structure `GreeneData n` in `GreeneKleitman/Basic.lean` stores
  the transported poset order and relation `C`, with fields for
  Lu's conditions (1)–(3).  Nothing is lost: Lu's formulation for a
  general `h` is recovered by transport along the reindexing, and
  the two corollaries are the constructors `localizedData`
  (`lt i j ↔ σ i < σ j`, `C i j ↔ i < j`) and `classicalData`
  (`C = lt`, with the linear-extension hypothesis `lt i j → i < j`)
  in the same file.
- **Strict order as explicit relation.** The poset order is a field
  `lt : Fin n → Fin n → Prop` with irreflexivity and transitivity
  axioms, not a `PartialOrder (Fin n)` instance: `Fin n` already
  carries the natural order (which is `h`), and a second competing
  `<` on the same type would make statements ambiguous.  Lu only
  uses the strict order, so no reflexive closure is stored.
- **Sequences** are `List (Fin n)`; adjacentable/`h`-ordered are
  `List.IsChain` conditions on consecutive terms, distinctness is
  `List.Nodup`, and disjointness of a family `S : Fin k → List
  (Fin n)` is pairwise disjointness of membership.  `asc` is
  defined by recursion on the list; `desc` is a `Finset.sup` over
  the sublists of `S` satisfying Lu's pairwise condition, so it is
  a genuine maximum by construction.
- **`A'` and `D'`** are defined as `sSup` of the set of achievable
  sums over indexed families `Fin k → List (Fin n)` (empty
  sequences allowed, so `A' k = D' k = n` for `k ≥ n` and the
  `k = 0` values are `0`).  Attainment and bound lemmas in
  `Prelim.lean` show these are genuine maxima.
- **Parts and conjugacy.** `lam D k = A' (k+1) - A' k` and
  `mu D k = D' (k+1) - D' k` (0-based gains).  The conclusion is
  stated as: `lam` and `mu` antitone, each summing to `n` over
  `range n`, vanishing for indices `≥ n`, and
  `mu q = #{i < n | q < lam i}` for all `q` — i.e. conjugate
  partitions of `n` in sequence form.
- **`D*` blocks.** `Dstar σ k` maximises over monotone cut points
  `Fin (k+1) → ℕ` (empty blocks allowed); `Dstar σ 0 = 0` by the
  empty-supremum convention, matching the `D*_0 := 0` convention.
  `Dstar_eq_D'` identifies it with `D'` of `localizedData σ`
  (non-semi-overlapping families for the full `h`-order have
  separated position intervals, so they sort into blocks; gap
  elements only increase `desc`).  No bijectivity of `σ` is needed
  for the identification; the permutation hypothesis enters the
  OPAC-021 statement as in Lu.
- **General form.** `General.lean` defines `A'`/`D'` directly on a
  finite type `α` with Lu's data `(lt, h, C)` and proves they equal
  the reindexed quantities, so Theorem 2.1 is available without
  reindexing by hand.  The classical Greene–Kleitman theorem
  (Lu Corollary 7.2, `classicalData`) is not formalised; it is not
  required by OPAC-021/022.

## Proof outline and deviations from Lu

The proof formalises Lu §§3–6 as an abstract state machine:
Boolean flow on the graph with vertices `src`, `top i`, `bot i`,
`snk`, integer potentials, unit potential-raising steps and
augmentation along tight residual paths (`Flow`, `Residual`,
`Step`).  Invariants: flow conservation, complementary slackness,
linked-edge tightness (Lu Lemma 4.1), the diagonal bound
`β i - α i ∈ {0,1}` (strengthened Lemma 4.2), and the counting
inequality `P_q - cost ≥ n + v·q` (Prop 5.2).  Optimality is a
direct complementary-slackness comparison of two flows, replacing
Lu's cited circulation theorem (whose printed definition is
inconsistent).  The §6 inequality `A' v + D' p ≤ n + v·p` is an
explicit injection argument (`Inequality`); equality along the
trajectory (at most `2n+1` steps) plus an abstract grid/move-list
lemma (`Grid`, `Trajectory`) gives conjugacy.  Bridges between
sequences, flows/matchings and labellings are in `Bridges`.

Repairs to gaps in Lu's printed proof, each documented in the
relevant module: Lemma 4.2's incomplete casework (replaced by a
four-case "NoBadReach" argument), Prop 5.2's undefined counting
(replaced by a global indicator-change sum), termination and the
sign of the sink potential (`q = -σ ≥ 0` proved, not `|σ|`),
augmentation by toggling along a simple residual path (reverse
edges decrease flow), and Corollary 7.1's gap-filling
identification (expanded in `Cor71`).  No gap threatens the truth
of the statements; the formalised proof is Lu's argument with
these steps made rigorous.

## Building

```
lake exe cache get   # download prebuilt Mathlib
lake build
lake env lean AxiomCheck.lean
```

Formalisation written by Muse (Meta) for Simon Watts's problem
programme, December 2026, following Lu (arXiv:2101.11078).
Independent review is welcome.

Licence: MIT (see `LICENSE`).
