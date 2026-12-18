# OPAC-001 research log

18 December 2026. **Result: no natural bijection found. OPAC-001 remains open.**

Everything in this file is computer evidence, not proof. The one result here that is proved in Lean is marked as such. Scripts are in this folder. The C program and the Python scripts need only a C compiler, NumPy, SciPy, NetworkX and OR-Tools.

## 1. No natural statistic can be preserved

A rank cycle can preserve a statistic s only if the rank is equidistributed on every fibre of s, that is, on every set of partitions sharing the same value of s. `refine.py` tests 16 statistics on 9 ≤ 5k + 4 ≤ 29 and 12 ≤ 7k + 5 ≤ 26.

All 16 fail, every one by n = 14 (mod 5) and n = 12 (mod 7):

> Durfee square size and its parity, number of parts, largest part, smallest part, number of 1s, number of odd parts, number of distinct parts, the Andrews–Garvan crank mod m, BG-rank, Andrews' srank mod 4, the m-core, the sizes of the m-quotient, self-conjugacy, the perimeter λ₁ + ℓ(λ), and |rank|.

So any rank cycle must mix Durfee square sizes, m-cores and the other quantities above. This is one reason the Garvan–Kim–Stanton core method, which works for the 5-core crank, does not transfer to the rank. Output: `refine.out`, `refine_large.out`.

## 2. The hook decomposition handles most partitions

Remove the first row (length a) and first column (length b) of λ to leave a partition μ. Then rank(λ) = a − b. For fixed μ, the possible ranks form a progression with step 2 and length L(μ) = n − |μ| − μ₁ − ℓ(μ). Their centre is rank(μ).

Since 2 is invertible mod 5, every block of 5 consecutive terms hits each residue once. It can be cycled by the natural rule a ↦ a + 3 within the block (wrapping round). That moves 3 cells from the first column to the first row, or 2 cells back. Only the L(μ) mod 5 leftover terms for each μ need matching across different μ. `hook.py` counts the leftovers:

| n (mod 5) | 4 | 9 | 14 | 19 | 24 | 29 | 34 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| p(n) | 5 | 30 | 135 | 490 | 1575 | 4565 | 12310 |
| leftovers | 5 | 20 | 65 | 215 | 615 | 1690 | 4240 |

| n (mod 7) | 5 | 12 | 19 | 26 | 33 |
| --- | --- | --- | --- | --- | --- |
| p(n) | 7 | 77 | 490 | 2436 | 10143 |
| leftovers | 7 | 49 | 294 | 1281 | 4970 |

The leftovers are automatically equidistributed, because the whole set and every block are. But I found no natural matching on them. Simple pairings (for example, fibres with 1 leftover against fibres with 4) do not balance. The leftovers carry the full difficulty of the problem in a smaller set.

## 3. Locality: how far must partitions move?

Measure a move λ → σ(λ) by the number of cells moved, half of Σ|λᵢ − σ(λ)ᵢ|.

**Lower bound, proved in Lean for every n** (`OPAC001.lower_bound_ones`): any map that raises the rank of 1ⁿ by 1 mod m moves at least ⌈(m + 1)/2⌉ cells, which is **3 for mod 5 and 4 for mod 7**. By conjugation the partition (n) faces the same obstruction, but that symmetric version is not formalised.

**Upper bound, computed.** `locality.c` finds the least D for which each class can be mapped onto the next with every move at most D cells. It uses Hopcroft–Karp matching on the graph of moves of at most D cells. The five (or seven) entries are the transitions r → r + 1:

| mod 5, n | 4 | 9 | 14 | 19 | 24 | 29 | 34 | 39 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| least D per transition | 1 2 3 2 1 | 2 2 3 2 2 | 2 2 3 2 2 | 2 2 3 2 2 | 2 2 3 2 2 | 2 2 3 2 2 | 2 2 3 2 2 | 2 2 3 2 2 |

| mod 7, n | 5 | 12 | 19 | 26 | 33 | 40 |
| --- | --- | --- | --- | --- | --- | --- |
| least D per transition | 1 1 3 4 3 1 1 | 3 3 3 4 3 3 3 | 3 3 3 4 3 3 3 | 3 3 3 4 3 3 3 | 3 3 3 4 3 3 3 | 3 3 3 4 3 3 3 |

The pattern is stable up to p(39) = 31,185 and p(40) = 37,338 partitions. `hall.py` locates the obstruction at D = 2 for the mod 5 transition 2 → 3. It is a single partition, 1ⁿ, with matching deficiency exactly 1. Everything else can be matched with moves of at most 2 cells.

**Genuine cycles, not just shifts.** `cycle_cpsat.py` asks a constraint solver for a rank cycle with σ^m = 1 and every move at most D cells. Orbit labels force every orbit to have length exactly m. Each solution found is re-verified independently in Python.

| m | n | D | result |
| --- | --- | --- | --- |
| 5 | 9 | 2 | impossible, because 1ⁿ has no allowed image (as the lower bound predicts) |
| 5 | 9, 14, 19 | 3 | **rank 5-cycle found** and verified |
| 5 | 24 | 3 | undecided: the solver ran out of its 15-minute limit |
| 7 | 12, 19 | 4 | **rank 7-cycle found** and verified |

**Reading.** In every case decided, the Lean lower bound is attained. Rank shifts exist up to n = 39 and 40, and genuine rank cycles up to n = 19, in which no partition moves more than 3 cells (mod 5) or 4 cells (mod 7). This suggests a natural rule could be local, built from moves of at most 3 cells. The hook-block rule in section 2 already has this property on most partitions. I did not find a rule for the leftovers.

## Suggested next steps

1. Ask the solver for local cycles that also commute with conjugation in the dihedral sense (c σ c = σ⁻¹), and that agree with the hook-block rule wherever it applies. Then look for a pattern that is stable across n.
2. Study the leftover set from section 2 recursively. Check whether it is in bijection with a known family, such as one defined by a smaller instance.
3. If a candidate rule appears, test it far beyond n = 40 before attempting any Lean proof. A Lean proof for all n would then need its own combinatorial argument, since nothing in this project proves Dyson's theorem.
