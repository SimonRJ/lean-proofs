# OPAC-007: four-chip firing in Lean 4

Formalisation of Klivans–Liscio, *Confluence in labeled chip-firing*,
Journal of Combinatorial Theory, Series A (2021),
[arXiv:2006.12324](https://arxiv.org/abs/2006.12324),
[doi:10.1016/j.jcta.2021.105542](https://doi.org/10.1016/j.jcta.2021.105542),
Theorem 3.2 with `r = 2`, answering OPAC-007
([OPAC blog post](https://realopacblog.wordpress.com/2019/09/08/sorting-via-chip-firing/)).

**Status: fully Lean-verified (2026-12-18).** `lake build` succeeds from a
clean project build directory; there is no `sorry`/`admit`/`native_decide`
or custom axiom anywhere in the development; and `#print axioms` (see
`AxiomCheck.lean`) shows the main theorem depends only on the standard
axioms `propext`, `Classical.choice`, `Quot.sound`:

```
'ChipFiring.opac007' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChipFiring.MoveSeq.length_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Toolchain: Lean 4.37.0, Mathlib v4.37.0 (latest stable, 2026-12-15).
Total development: ~2,100 lines across
`ChipFiring/{Basic,Odometer,Grid,Bounds,Main}.lean`.

## Statement

With `4m` labelled chips at the origin of the integer line, a move chooses
four chips at a common site and sends the two smaller labels one step left
and the two larger labels one step right.  Every legal sequence of moves
terminates, and the terminal arrangement is unique and weakly sorted: two
chips at each site `±1, …, ±m`, with smaller labels never to the right of
larger labels.  In Lean: `ChipFiring.opac007` (terminal arrangement) and
`ChipFiring.MoveSeq.length_le` (termination: every legal sequence has
length at most the total odometer sum).

## Statement fidelity

- Chips are labelled by `Fin (4 * m)`; chip `x` is the paper's chip
  `x.val + 1` among `1, …, 4m`.  The hypothesis "number of chips divisible
  by four" is the parametrisation `4 * m` itself (`m = 0` is the vacuous
  empty case).
- A legal move sequence is recorded as data (`ChipFiring.MoveSeq`): the
  configurations `pos t`, and at each step `t < T` the firing site and the
  ordered quadruple `a t < b t < c t < d t` of chips fired, all at that
  site, with `a t, b t` moving one step left, `c t, d t` one step right,
  and every other chip staying.  Every legal sequence of moves can be
  recorded this way, and every such record is a legal sequence.
- Terminality is stated as "every site contains at most three chips"
  (`∀ i, count (pos T) i ≤ 3`).  A move requires four chips at a common
  site, and conversely four chips at a site give a move
  (`ChipFiring.exists_move_of_count_ge_four`), so this is exactly "no move
  is possible".
- The conclusion is the exact terminal position of every chip: chips
  `2p, 2p + 1` (pair `p`) end at `finalSite m p`, i.e. pairs
  `0, …, m - 1` at `-m, …, -1` and pairs `m, …, 2m - 1` at `1, …, m`,
  together with weak sortedness (`x ≤ y → pos T x ≤ pos T y`).  This is
  Klivans–Liscio Theorem 3.2's conclusion for `r = 2` ("for all chips
  `a < b`, the final position of `a` is at or to the left of the final
  position of `b`", with two chips at each nonempty final site), made
  exact using the terminal occupancy.

## Proof outline

Following Klivans–Liscio §2 (the diamond argument), specialised to
`r = 2` throughout rather than reducing to the `r = 1` case:

1. **Odometer / least action** (`ChipFiring/Odometer.lean`).  Site `i`
   fires at most `C(m + 1 - |i|, 2)` times in any legal sequence (if it
   had already fired that often, the count equation would leave at most
   two chips there, so it could not fire again).  Hence termination.  In
   a terminal sequence every site fires exactly the odometer number of
   times (a maximal-deficit site would contain at least four chips), so
   the terminal counts are two chips at each of `±1, …, ±m` and none
   elsewhere.
2. **Grid lemma** (`ChipFiring/Grid.lean`).  The diamond moves
   `τ(x, y)` (`x, y < m`: the `(min x y + 1)`-th-from-last firing at site
   `x - y`) each occur with exactly four chips present at the firing
   site, and `τ(x, y)` occurs after `τ(x + 1, y)` and `τ(x, y + 1)`
   (Klivans–Liscio Lemma 2.6).
3. **Pair position bounds** (`ChipFiring/Bounds.lean`).  After `c` of the
   diamond moves `τ(x, m - p - 1)` have occurred, both chips of pair
   `p < m` are at sites `≤ p - c`; dually pair `p ≥ m` is forced right
   (Lemmas 2.8–2.9 organised as one invariant).  A chip moving right has
   two smaller chips at its site, one in a strictly smaller pair, whose
   bound is already stricter; at a forcing move exactly four chips are
   present, so the pair's chips are fired and must move left.
4. **Counting** (`ChipFiring/Main.lean`).  At termination the bounds give
   pair `p < m` at sites `≤ p - m` and pair `p ≥ m` at sites
   `≥ p - m + 1`; the terminal occupancy then forces equality for every
   pair, giving the unique weakly sorted arrangement.

## Attribution

Formalisation written by Muse (Meta) for Simon Watts's problem programme,
December 2026, following Klivans–Liscio's proof.  Independent review is
welcome.  The Lean code is MIT-licensed (see `LICENSE`); the mathematics
is due to Klivans and Liscio (and, for the `r = 1` sorting phenomenon,
Hopkins–McConville–Propp).
