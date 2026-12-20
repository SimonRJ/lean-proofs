# OPAC-006: three-chip firing in Lean 4

Formalisation of Klivans–Liscio, *Confluence in labeled chip-firing*,
Journal of Combinatorial Theory, Series A (2021),
[arXiv:2006.12324](https://arxiv.org/abs/2006.12324),
[doi:10.1016/j.jcta.2021.105542](https://doi.org/10.1016/j.jcta.2021.105542),
§3.5, Theorem 3.13 (labelled chip-firing with a self-loop at every site),
answering OPAC-006
([OPAC blog post](https://realopacblog.wordpress.com/2019/09/08/sorting-via-chip-firing/)).

**Status: fully Lean-verified (2026-12-19).** `lake build` succeeds from a
clean project build directory; there is no `sorry`/`admit`/`native_decide`
or custom axiom anywhere in the development; and `#print axioms` (see
`AxiomCheck.lean`) shows the main theorem depends only on the standard
axioms `propext`, `Classical.choice`, `Quot.sound`:

```
'ChipFiring.opac006' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChipFiring.MoveSeq.length_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Toolchain: Lean 4.37.0, Mathlib v4.37.0 (latest stable, checked
2026-12-18). Total development: ~7,100 lines across
`ChipFiring/{Basic,Odometer,Grid,Threshold,BaseLemma,GInvariant,Main,Inclusion,FinalAssembly,Opac006}.lean`.
This is a standalone project: it adapts the infrastructure of the
OPAC-007 formalisation rather than depending on it, since the move,
odometer, groups and bounds all differ, and a dependency would couple
the two repositories.

## Statement

With `4k + 3` labelled chips at the origin of the integer line, a move
chooses three chips `a < b < c` at a common site, moves the smallest one
step left, leaves the middle chip where it is, and moves the largest one
step right. Every legal sequence of moves terminates, and the terminal
arrangement is unique and weakly sorted: one chip at each of
`-(k+1), 0, k+1`, two chips at each other site in `[-(k+1), k+1]`, none
elsewhere, with smaller labels never to the right of larger labels. In
Lean: `ChipFiring.opac006` (exact terminal arrangement, weak sortedness,
and the termination bound that every legal sequence has length at most
the total odometer sum).

## Statement fidelity

- Chips are labelled by `Fin (4 * k + 3)`; chip `x` is the paper's chip
  `x.val + 1`. The paper parameterises `4m - 1` chips; Simon's register
  and problem card parameterise `4k + 3`, i.e. `m = k + 1`. The case
  `k = 0` is the genuine three-chip case.
- A legal move sequence is recorded as data (`ChipFiring.MoveSeq`): the
  configurations `pos t`, and at each step `t < T` the firing site and
  the ordered triple `a t < b t < c t` fired, all at that site, with
  `a t` moving one step left, `c t` one step right, and every other chip
  — in particular the middle chip `b t` — staying. The staying chip is
  the middle label by construction; an arbitrary third chip staying
  would be a different process.
- Terminality is stated as "every site contains at most two chips"
  (`∀ i, count (pos T) i ≤ 2`). A move requires three chips at a common
  site, and conversely three chips at a site give a move
  (`ChipFiring.exists_move_of_count_ge_three`), so this is exactly "no
  move is possible".
- Chips are grouped by final site: groups `p = 0, …, 2k + 2` of sizes
  `1, 2, …, 2, 1, 2, …, 2, 1` (singletons at `p = 0, k + 1, 2k + 2`),
  group `p` ending at `finalSite k p = p - (k + 1)`. The conclusion is
  the exact terminal position of every chip together with weak
  sortedness. Theorem 3.13 as stated gives weak sortedness; exactness
  (hence independence of the final configuration from the sequence of
  moves, as claimed in Simon's register) follows from the terminal
  occupancy and is what is proved here.

## Proof outline

The proof does not follow Klivans–Liscio §3.5 closely: Lemma 3.10 there
is false as printed (the group-1 bound fails already for the first move),
and Lemmas 3.11–3.12 have gaps at exactly the hard transition (the
staying middle chip can a priori remain at a forcing site). The argument
formalised here was developed for this formalisation:

1. **Odometer / least action** (`Odometer.lean`). Site `i` fires at most
   `(k + 1 - |i|)^2` times; terminal firings equal the odometer and
   terminal occupancy is one chip at `-(k+1), 0, k+1`, two at other
   sites in `[-(k+1), k+1]`. This gives termination.
2. **Diamond grid** (`Grid.lean`). The diamond moves `τ(x, y)`,
   `x, y < k + 1`, are the `(min x y + 1)`-th-from-last firing at site
   `x - y`; exactly three chips are present, and `τ` is strictly
   antitone in each coordinate.
3. **Rank bound** (`Threshold.lean`). The chip of rank `r` is always at
   a site `≤ ⌊(r + 1) / 4⌋`, and dually. Proof by dominance coupling:
   right tails of the smallest `K` chips are dominated by an auxiliary
   unlabelled `K`-chip firing process (mixed moves only move small
   chips left), whose odometer is bounded by the integral barrier
   `(h - |i|)(h - |i| - 1)`. This repairs Lemma 3.10.
4. **Base Lemma** (`BaseLemma.lean`). Just before the first diamond
   move at `σ ≤ 0`, at least `P - 1` of the smallest `2P - 1` chips are
   already left of `σ`. Proof by an averaging certificate: slack cuts
   of the mirrored complement coupling, one absolute barrier, exact
   flux, and one west stage bound.
5. **The `G` invariant** (`GInvariant.lean`). After the `j`-th diamond
   move at `σ ≤ 0`, at least `min(j + P - 1, 2P - 1)` of the smallest
   `2P - 1` chips are left of `σ`, by descending induction on the
   diamond grid, using the Base Lemma, the step cases, and the east
   predecessor — conditional on the single case `σ = 0` with no small
   chip at the origin.
6. **Inclusion + tail** (`Inclusion.lean`). That remaining case: entry
   sites of chips (first diamond move), boundary entry occupancy, the
   tail bound from the rank bound, and corrected inclusion (right-side
   small chips entered through the east boundary, by token row-crossing
   and westward propagation of `a`-outputs).
7. **Assembly** (`Main.lean`, `FinalAssembly.lean`, `Opac006.lean`).
   `G` and its mirror give one-sided final bounds per group; terminal
   occupancy counting forces the exact final site of every chip and
   weak sortedness.

## Attribution

Formalisation written by Muse (Meta) for Simon Watts's problem
programme, December 2026, following Klivans–Liscio's theorem but with a
substantially new proof (see outline above). Independent review is
welcome. MIT licence; see `LICENSE`.

A CI workflow is prepared at `.github/workflows/lean.yml`. Note: the
Muse GitHub App has no workflows permission, so Muse cannot push
workflow files; Simon adds that file manually if uploading.
