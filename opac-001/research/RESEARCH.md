# OPAC-001 research log

18 December 2026 (seven rounds). **Result: no natural bijection found. OPAC-001 remains open.** Section 4 records a computer-verified conjecture. Section 5 gives an explicit natural rule that covers most partitions.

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

## 4. Single-cell Stanton strings (round 2)

Stanton changed the rank of (n) to n − 2 and of (1ⁿ) to 2 − n, and conjectured that the
modified-rank polynomial of 5k + 4 is 1 + z + z² + z³ + z⁴ times a polynomial with
non-negative coefficients. That was OPAC-002, proved analytically by Bringmann, Man and Rolen
in 2022, who noted that the combinatorial structure behind it was still to be found. In
partition terms, the positive coefficients count *strings*: groups of five partitions with
modified ranks r, r + 1, …, r + 4. `strings.py` recomputes the cofactor and finds no
negative coefficient for 5k + 4 ≤ 59.

**String conjecture (computational; not found in the literature).** For n = 5k + 4, the partitions of n can be
split into such strings so that **each step moves exactly one cell** of the Young diagram.
The strings can also be chosen **closed under conjugation**. The analogue holds with
strings of seven for n = 7k + 5.

| test | mod 5 | mod 7 |
| --- | --- | --- |
| single-cell strings exist (`local_strings.py`) | n = 4, 9, 14, 19, 24, 29 | n = 5, 12, 19, 26 |
| … and closed under conjugation (`dihedral_strings.py`) | n = 4, 9, 14, 19, 24, 29, 34 | n = 5, 12, 19, 26 |
| certificate checked by the Lean kernel (`OPAC001/Certificates.lean`) | n = 4, 9, 14 | n = 5, 12 |
| certificate checked by Python (`verify_cycle.py`) | all of the above | all of the above |

The run for n = 33 (mod 7) had not finished when this log was written. The n = 34 certificate (12,310 partitions in 2,462 strings) took 4 minutes to find.

`verify_cycle.py` turns each certificate into an actual OPAC-001 rank cycle. It cycles each
string, then swaps (n) with (1ⁿ). The swap is needed because rank and modified rank differ
only there, and 2n ≡ 3 makes the swap exact. It then checks:

- rank goes up by 1 mod m;
- σ^m = id;
- c σ c = σ⁻¹ for conjugation c.

So these are explicit **dihedral** rank cycles, like the Garvan–Kim–Stanton D₅ action for
the 5-core crank, and all but two steps per cycle move a single cell.

Each single-cell step that raises the rank by one is one of two kinds:
- **A**: lengthen the first row, taking a cell from a lower row;
- **B**: delete a one-cell last row, putting the cell into a higher row.

**Looking for the rule.** The decompositions above were found by a solver, so they are not
yet "natural". Attempts to pin down a canonical rule:

- **Restrictions that stay feasible up to n = 19** (`restricted_strings.py`): A-moves only
  from the highest removable row.
- **Restrictions that fail by n = 9:**
  - always prefer A, or always prefer B;
  - A-moves from the lowest removable row;
  - B-moves into the highest or into the lowest acceptable row;
  - all B-moves before all A-moves, or the reverse (`pattern_strings.py`).
- **Nearly canonical:** "A from the highest row, B into the highest row" needs just 1
  exception at n = 9 and 14, and 3 at n = 19 (`canon_strings.py`).
- **Solution space:** at n = 9, 16 of 48 possible edges are forced. At n = 14 almost all
  edges are free (`forced.py`). The space is large, so a rule has to be imposed, not read off.
- **Greedy:** level-by-level greedy constructions with canonical tie-breaks succeed up to
  n = 14 and fail at n = 19 (`greedy_strings.py`).

Why this matters: a natural rule for single-cell strings would answer OPAC-001 with a local
dihedral 5-cycle and give a combinatorial proof of OPAC-002. Proving any such rule for all n
would also be a combinatorial proof of the Atkin–Swinnerton-Dyer theorem, so it will need a
genuinely new idea.

## 5. A natural rule on most partitions: Durfee blocks (round 3)

Write λ by its Durfee square of side d. A is the conjugate of the part to the right of the
square, and B is the part below it. Both have parts at most d, and rank(λ) = ℓ(A) − ℓ(B).
For each i ≤ d, let aᵢ and bᵢ be the number of parts equal to i in A and in B. In terms of λ:

- aᵢ = λᵢ − λᵢ₊₁ for i < d, and a_d = λ_d − d;
- bᵢ = #{j > d : λⱼ = i};
- sᵢ = aᵢ + bᵢ.

Fix d and every sᵢ. Each aᵢ then ranges freely over [0, sᵢ], and rank = Σᵢ (2aᵢ − sᵢ).
So rank is a sum of independent step-2 chains.

**Rule (`durfee_blocks.py`).** Split each chain [0, sᵢ] into blocks of 5 consecutive values,
plus a remainder. Take the smallest i whose aᵢ lies in a complete block, and move aᵢ by +3
inside its block, wrapping round, so the change is +3 or −2. In the diagram, this moves 3
parts of size i from below the Durfee square into the arm as columns of height i (or 2
back). Rank changes by +6 or −4, so it goes up by 1 mod 5. Applying the rule 5 times gives
the identity, and d and every sᵢ are unchanged. For mod 7 the step is +4. This is explicit
and uses no search. It is checked by computer up to n = 39 (mod 5) and n = 33 (mod 7). An
elementary proof that it works for every n is short, because the rule keeps each family and
only rotates one coordinate. It is now **formalised in Lean** for every n and every odd modulus m
(`OPAC001/DurfeeBlocks.lean`):

- `blockPerm_pow`: the permutation's m-th power is the identity;
- `rank_blockPerm`: on the domain it raises rank by 1 mod m;
- `blockPerm_of_not`: it fixes everything else;
- `blockDomain_equidistributed`: its domain is rank-equidistributed for every n.

The Lean definition was cross-checked against `durfee_blocks.py` on 9,810 partitions
(mod 5 for n ≤ 29, mod 7 for n ≤ 26) with no differences.

| n (mod 5) | 9 | 14 | 19 | 24 | 29 | 34 | 39 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| partitions covered by the rule | 33% | 67% | 70% | 78% | 82% | 85% | 88% |

| n (mod 7) | 12 | 19 | 26 | 33 |
| --- | --- | --- | --- | --- |
| partitions covered | 36% | 49% | 58% | 65% |

**Symmetric version (`durfee_sym_test.py`).** Placing the blocks symmetrically in each
chain (pairs of blocks from both ends, plus a central block when it fits) makes the rule
commute with conjugation: c φ c = φ⁻¹, a dihedral action. Checked up to n = 44 and 40.
The cost is lower coverage: 79% at n = 44 (mod 5) and 56% at n = 40 (mod 7).

**The leftovers carry the whole difficulty.** A leftover has every aᵢ in the remainder of
its chain. Its family contributes ∏ rᵢ elements with each rᵢ in {1, 2, 3, 4}. Because 5 is
prime, that product is never divisible by 5, so no leftover family can be cycled on its own.
Any complete answer must match leftovers across different (d, s) families. Equivalently,
each leftover is a *reduced* partition (every sᵢ ≤ 3) together with an inert partition τ
(groups of five equal parts) that does not affect rank mod 5.

Reduced partitions of a fixed Durfee size d and size N ≡ 4 are only *almost*
equidistributed (`reduced.py`, `reduced_gf.py`). For small d only residue class 0 deviates,
by a small amount, but that pattern breaks from d = 5, n = 49 on. Leftover
equidistribution is therefore a global identity over d and |τ|. That identity is the
combinatorial content of the Atkin–Swinnerton-Dyer theorem that still needs a bijective
proof.

**Golden-ratio structure of the leftovers (`golden.py`, `leftover_families.py`).** At
ζ = e^{2πi/5}, a leftover chain of length r = 1, 2, 3, 4 has weight 1, α, −α, −1, where
α = ζ + ζ⁻¹ satisfies α² = 1 − α. So each leftover family has a weight in ℤ[α]. At n = 14
the families fall into groups that cancel: X+O, Y+W and Y+Z+O, with

- X = −1 (one 4-chain),
- O = 1 (all chains of length 1),
- Y = α − 1,
- Z = −α,
- W = 1 − α.

Writing each leftover as a reduced partition plus an inert τ, the cancellation runs across
different Durfee sizes *and* different sizes of τ. For example, at n = 14 the reduced
partitions of 14 have total weight −1. This is balanced by the size-4 level, where (2,2)
has two τ-lifts but the hook family has only one. This is the golden-ratio arithmetic of
Ramanujan's lost-notebook rank identities. A bijective proof of this part would need
machinery like the Garsia–Milne or Bressoud–Zeilberger constructions.

**The rule works on asymptotically all partitions (round 4).** `leftover_density.py`
counts the partitions left unmoved exactly, with a generating function. A family (d, s)
leaves ∏ rᵢ partitions unmoved, where rᵢ = (sᵢ + 1) mod 5. The count agrees with direct
enumeration for n ≤ 39.

| n (mod 5) | 54 | 104 | 154 | 204 | 254 | 304 | 404 | 504 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| share left unmoved | 7.3% | 1.8% | 0.60% | 0.23% | 0.10% | 0.05% | 0.01% | < 0.005% |

For mod 7: 0.71% at n = 306 and 0.29% at n = 404.

*Theorem (density one; formalised in `OPAC001/Density.lean` as `card_fixed_le` and `fixed_density_zero`; the Hardy–Ramanujan limit enters as the explicit hypothesis `PartitionRatioLimit`).* The share of partitions of n
left unmoved by the rule tends to 0.

*Proof.* Use the chain for part size 1. Here s₁ = a₁ + b₁, and b₁ ≥ m₁(λ) − 1, where m₁ is
the number of parts equal to 1. Fix K ≥ 1. Suppose λ is unmoved and ⌊(s₁+1)/5⌋ ≥ K. Then
lowering a₁ by 5j, for j = 1, …, K, moves 5j parts of size 1 from the arm to the leg. That
gives K further partitions of n, and all of them are moved by the rule. λ can be recovered
from each of them, so these groups of K + 1 are disjoint. Hence such λ number at most
p(n)/(K + 1). Every other unmoved λ has fewer than 5K parts equal to 1, and there are
p(n) − p(n − 5K) partitions like that. So

  unmoved(n) ≤ p(n)/(K + 1) + p(n) − p(n − 5K).

By Hardy–Ramanujan, p(n − 5K)/p(n) → 1, so the limsup of the share is at most 1/(K + 1)
for every K. ∎

So the Durfee block rule is a natural, explicit rank 5-cycle (and 7-cycle) on a set of
partitions of density 1. Its cycle properties are proved in Lean for every n. The
exceptional set has density 0, and for n = 5k + 4 it is still rank-equidistributed (by
Atkin–Swinnerton-Dyer and `blockDomain_equidistributed`). That set is exactly where a
bijective proof is missing.

**Two further attempts on the leftovers (round 4), both negative.**

- *Telescoping (`telescope.py`, `telescope2.py`).* The leftover identity becomes:
  Σ_d W_d⁽⁴⁾(q) ∏_{j>d}(1 − q^{5j}) has no terms. Here W_d⁽⁴⁾ is the exponent-≡4 part
  of the reduced weight polynomial, and the identity follows if the lowest exponent of
  the partial sums T_d tends to infinity. For d ≤ 4 the partial sums are clean products:
  − T₁ = −q⁴;
  − T₂ = −q⁹(1 − q⁵);
  − T₃ = q²⁴(1 − q⁵);
  − T₄ = q³⁴(1 − q⁵)(1 − q¹⁰).
  From d = 5 on they carry golden-ratio coefficients with no product form, so there is no
  uniform step-by-step cancellation of this kind.
- *Transport from Garvan–Kim–Stanton (`corecrank.py`).* There are 20 linear 5-core cranks
  that are equidistributed on 5k + 4. None is jointly uniform with Dyson's rank, so their
  explicit cycle cannot simply be carried over to the rank.

**Chains instead of strings (`chains.py`).** Also tried: an injective single-cell raising
operator whose maximal chains all have length divisible by 5. This works with A-moves from
the highest row (up to n = 19). Adding conjugation symmetry makes it infeasible at n = 14.

## 6. The exact remaining gap (round 5)

Everything outside the Durfee block rule's domain comes down to one identity, computed in
`core_identity.py`. For d ≥ 1, let w_d(x) be defined by

  q⁴ · w_d(q⁵) = (exponent ≡ 4 mod 5 part of) q^{d²} ∏_{i ≤ d} (1 + α qⁱ − α q²ⁱ − q³ⁱ),

where α = ζ + ζ⁻¹ and α² = 1 − α. Then:

**Core identity.** Σ_{d ≥ 1} w_d(x) / (x; x)_d = 0. Checked coefficient by coefficient
through x⁶⁰, which covers every 5k + 4 ≤ 304.

The first few polynomials:

- w₁ = −1;
- w₂ = 1 − x;
- w₃ = x − x²;
- w₄ = −x⁴ + x⁵ + x⁶ − x⁷;
- from w₅ on, coefficients involve α.

Combinatorially, the coefficient of x^k in w_d is the sum of ζ^rank over *reduced*
partitions (every part multiplicity sᵢ ≤ 3 in the Durfee pieces) with Durfee size d and size
5k + 4. The factor 1/(x; x)_d counts the inert part τ, a partition with parts ≤ d. So the
identity is precisely the statement that the leftovers are rank-equidistributed.

What a full answer to OPAC-001 now needs is a **sign-reversing involution, or a bijection,
proving the core identity**. Combined with the Lean-proven block rule, that gives an
explicit rank 5-cycle on all partitions of 5k + 4. Even with the involution principle, which
gives explicit but not especially natural bijections, this would be the first combinatorial
proof of Dyson's rank conjecture. A 2022 *Electronic Journal of Combinatorics* paper still
describes such a proof as elusive.

The most promising known tools are:

- the bijective proofs of the Rogers–Ramanujan identities, especially Boulet–Pak's proof
  via symmetries of a generalised Dyson rank on iterated Durfee squares;
- Ramanujan's lost-notebook form of R(ζ₅, q), whose φ and ψ terms are Rogers–Ramanujan-type
  sums. The golden ratio that appears in w_d is the same golden ratio that appears there.

## 7. Handover round: checks, the cross-Durfee residual and where the bulk lies

This round continues from Simon's consolidated handover. That document records further
constructions from a separate conversation, labelled A–G.

**Handover results checked.**

| item | status after this round |
| --- | --- |
| A (cyclotomic factorisation P_m) | consistent with `golden.py` (m = 5) |
| B (complementary chains s ↔ m−2−s cover every residue once) | **proved in Lean** (`OPAC001/Complement.lean`) |
| D (single-chain rule, i = m, compensated by t₁) | correct on actual partitions (`handover_rules.py`) |
| E (three-chain rule, 1 + 2 = 3) | correct on actual partitions |
| F, G (additive chains, arbitrary complements) | balance only; no global rule built |

For D and E, the script checks that the combined map (block rule, then D, then E) is a
bijection of order m, raises rank by 1 mod m, and preserves size and Durfee size.

Exact extra coverage of D and E on top of the block rule:

| n (mod 5) | 29 | 34 | 39 | 44 |
| --- | --- | --- | --- | --- |
| fixed by block rule | 810 | 1,860 | 3,815 | 7,520 |
| moved by D | 0 | 0 | 75 | 770 |
| moved by E | 40 | 60 | 140 | 160 |
| still fixed | 770 (16.9%) | 1,800 (14.6%) | 3,600 (11.5%) | 6,590 (8.8%) |

For mod 7, D and E move nothing up to n = 33.

**The irreducible cross-Durfee residual is tiny (`durfee_residual.py`).** Let N_d(r) be the
number of partitions of n with Durfee size d and rank ≡ r. A cycle that keeps d fixed can use
at most m·min_r N_d(r) of them. The rest, Σ_d Σ_r (N_d(r) − min_r N_d(r)), *must* change Durfee
size. Exactly:

| n (mod 5) | 4 | 9 | 24 | 49 | 104 | 124 |
| --- | --- | --- | --- | --- | --- | --- |
| must change Durfee size | 5 | 5 | 10 | 15 | 60 | 90 |

For mod 7: 7, 14, 21, 21, 42, … and 511 at n = 124, out of 2.8 × 10⁹. So inside each Durfee
size the rank is equidistributed apart from a handful of partitions. **The bulk of the
remaining work is therefore within a Durfee size, not in Durfee transitions.** At n = 44, for
example, 6,590 partitions remain fixed after D and E, but only 15 must change Durfee size.

**Per-Durfee defects have closed forms for d ≤ 4 (`durfee_defects.py`, `carry.py`).** Let
Ê_d(x) = Σ_k E_d(5k+4) x^k, where E_d(n) = Σ_{Durfee d} ζ^rank. Then Ê_d = w_d(x)/(x;x)_d,
and:

- Ê₁ = −1/(1−x), the hooks: one missing rank-0 partner for every n;
- Ê₂ = 1/(1−x²), a single surplus rank-0 partition when n ≡ 4 mod 10, namely (n/2, n/2);
- Ê₃ = x/((1−x²)(1−x³));
- Ê₄ = −x⁴/((1−x³)(1−x⁴)).

The partial sums are single "carries":

- S₂ = −x/(1−x²);
- S₃ = x⁴/((1−x²)(1−x³));
- S₄ = x⁶/((1−x³)(1−x⁴)).

So the unbalanced material passed from Durfee size d to d + 1 is counted by partitions into
parts {d−1, d}. This suggests explicit Durfee transitions for small d: for example, the four
top hooks with (n/2, n/2) when n ≡ 4 mod 10, or with (3,3,3) at n = 9. From d = 5 on, the
carry acquires α-terms with period-3 structure, for example
(1−x⁴)(1−x⁵)S₅ = x⁸ + αx⁹(1−x)/(1−x³). So the clean carry pattern stops at the modulus.

**Consequence for the plan.** Natural within-Durfee rules must reduce each Durfee size to its
tiny residual. That is the main missing piece. Only then do the Durfee transitions matter,
and for d ≤ 4 their structure is already explicit.

## 8. Crystal strings are optimal inside each family (round 7)

Inside a family (Durfee size d and all multiplicities sᵢ fixed), the rank contribution of
the coordinates (a₁, …, a_d) is exactly the weight of the sl₂ tensor product
V_{s₁} ⊗ ⋯ ⊗ V_{s_d}, where V_s is the string of weights −s, −s+2, …, s. A family-preserving
rule can cycle at most m·min_r N_r of a family whose residue counts are N_r
(`family_residual.py`).

**Fact.** Take any string of length L and cut it into blocks of m consecutive elements. The
r = L mod m leftover elements always have residues {−(r−1), …, r−1}, wherever the blocks are
placed. Leftovers of lengths r and m − r therefore combine into a complete residue system.

**Rule (crystal strings).** Decompose each family into irreducible sl₂ strings (the
Clebsch–Gordan decomposition, realised canonically by crystal operators that move one part
between leg and arm). Rotate along each string within blocks of m. Then pair leftovers of
complementary lengths.

**Result (`crystal_strings.py`, exact).** This rule leaves exactly the family optimum in every
case tested, for both moduli: mod 5 for n ≤ 49 and mod 7 for n ≤ 40. The same holds when the
crystal step is applied only to the block rule's leftover boxes. That keeps the Lean-proven
block rule as stage 1.

| n (mod 5) | 24 | 34 | 44 | 49 |
| --- | --- | --- | --- | --- |
| block rule fixes | 355 | 1,860 | 7,520 | 14,805 |
| block rule + crystal strings + pairing | 160 | 605 | 1,950 | 3,365 |
| family optimum | 160 | 605 | 1,950 | 3,365 |

| n (mod 7) | 26 | 33 | 40 |
| --- | --- | --- | --- |
| block rule fixes | 1,036 | 3,584 | 10,822 |
| crystal strings + pairing | 518 | 1,449 | 3,787 |
| family optimum | 518 | 1,449 | 3,787 |

After this stage, what remains are leftover "atoms" of residue type {0}, {±1}, {0, ±2} and
the complement types. They have to be matched across families of the same Durfee size, and
finally the handful of partitions counted in section 7 must change Durfee size. Neither the
optimality of the crystal stage for all n nor its Lean formalisation is done yet.

## 9. The explicit four-stage picture (round 7, continued)

**Stage 2 as an explicit rule (`crystal_rule.py`).** The crystal stage is implemented as an
actual map on partitions:

- Kashiwara signature rule on the block rule's leftover boxes, with factors ordered by part
  size;
- moves along each string within complete blocks of m;
- leftovers of complementary lengths paired, with strings ordered by their highest-weight
  element.

Combined with the block rule, the script checks on every partition that the map is a
bijection of order m and that it raises rank by 1 mod m. It also checks that the map keeps
size and Durfee size, and leaves exactly the family optimum.

| n (mod 5) | 24 | 29 | 34 | 39 | 44 |
| --- | --- | --- | --- | --- | --- |
| block rule moves | 1,220 | 3,755 | 10,450 | 27,370 | 67,655 |
| crystal stage moves | 195 | 485 | 1,255 | 2,720 | 5,570 |
| still fixed | 160 | 325 | 605 | 1,095 | 1,950 (2.6%) |

For mod 7: 518 still fixed at n = 26 and 1,449 at n = 33.

**Stage 3: atoms across families (`atoms.py`).** The fixed partitions are unpaired string
leftovers ("atoms") of length ρ, with residues {−(ρ−1), …, ρ−1}. For mod 5, pairing ρ with
5 − ρ across families of the same Durfee size leaves exactly the cross-Durfee residual for
every n ≤ 44. At n = 49 one extra merge is needed: a length-4 atom with a length-3 atom
gives a full cycle plus {±2}. Mod 7 needs further combination types: simple pairing leaves
21 instead of 14 at n = 19, and 56 instead of 42 at n = 40.

**What stage 3 needs.** A family's leftover atoms are the minimal positive form of its
weight Π cᵢ ∈ ℤ[α]. A family and its *negation* have complementary atoms, so a
**sign-reversing involution on families** pairs atoms naturally. The handover's rules D, E
and G are exactly such involutions, but they cover few families:

- complementing one index i ≡ 0 (mod 5), compensated by t₁;
- complementing three indices with total size change divisible by m.

A systematic sign-reversing involution on families within each Durfee size, together with
the golden-ratio merges forced by α² = 1 − α, is the precise remaining task for stage 3.

**Stage 4** is the cross-Durfee residual of section 7: 15 partitions at n = 49 (mod 5), with
explicit carries for d ≤ 4.

**Honest caveat.** Stage 3 and stage 4 must balance *for a combinatorial reason*. Matching
atoms greedily would only be correct because of the Atkin–Swinnerton-Dyer theorem, which
the handover rightly rules out as a solution.

## 10. Crystal stage proved in Lean; family-level structure of stage 3 (round 8)

**Lean.** `OPAC001/Crystal.lean` formalises the "along strings" part of the crystal stage for
every n and every odd m. The signature rule is written factor by factor:

- `scan` gives the uncancelled counts (E, F);
- `cmove` refills the uncancelled letters with `-^(E+F-k) +^k`.

Four lemmas carry everything: `scan_cmove`, `cmove_cmove`, `cmove_self` and `sum_cmove`. The
rule `crystalPerm` combines with `blockPerm` into `stage2Perm`. Lean proves that it has order
m, that it raises rank by 1 mod m on its domain, and that the rank classes are equidistributed
there (`stage2Domain_equidistributed`).

`crystal_crosscheck.py` runs Lean's `crystalMove` (by `#eval`) against the Python rule on every
partition of 14, 19 and 24 (mod 5) and of 12 and 19 (mod 7). There are 0 mismatches.

Coverage of the Lean-verified map (`stage2_coverage.py`):

| n (mod 5) | 29 | 34 | 39 | 44 |
| --- | --- | --- | --- | --- |
| still fixed | 10.5% | 8.4% | 6.6% | 5.3% |

For mod 7 it leaves 28.7% fixed at n = 26 and 22.3% at n = 33. The complementary-pairing part
of stage 2 is not yet in Lean. With it, 2.6% would remain fixed at n = 44 (mod 5).

**Stage 3 as a signed problem (`family_signs.py`).** A Durfee family is a partition μ of
n − d² into parts ≤ d. Its value at ζ is Π [m_i(μ) + 1]. Since [m − j] = −[j], every family
value is a signed monomial in [2], …, [(m−1)/2]:

- mod 5, the values are ±αᵏ;
- the only further relation is α² = 1 − α ("golden triples").

Pairing equal monomials of opposite sign leaves, mod 5:

| n | 24 | 34 | 44 | 54 |
| --- | --- | --- | --- | --- |
| families left | 23 of 39 | 50 of 128 | 87 of 365 | 169 of 949 |

Two patterns hold for every n tested from 14 to 54 (mod 5):

- d = 1 always nets −1;
- d = 2 always nets (k+1) − k(α + α²) = +1.

So d = 1 and d = 2 cancel each other exactly.

**Complement moves are not enough (`family_moves.py`).** Flipping rᵢ → m−2−rᵢ on an odd set of
indices, compensated through t₁ (generalising rules D and E), reaches only part of the optimal
negation matching:

| n (mod 5) | 34 | 44 | 54 |
| --- | --- | --- | --- |
| matched by complement moves | 12 of 39 | 58 of 139 | 209 of 390 |

They match nothing for d = 3, and nothing mod 7 below n = 40. The missing pairs are
*transfer* moves: replace a part of μ by smaller parts, e.g. 3 → 1 + 2, as in the n = 14,
d = 3 pair (0,1,1) ↔ (1,2,0).

**w_d splits (`wsplit.py`).** Write w_d(x) = A_d(x) + α B_d(x) in the core identity
Σ_d w_d/(x;x)_d = 0. Then B_d = 0 for d ≤ 4, and both parts have large cyclotomic factors,
e.g. A₅ = −x⁶(1−x)(1−x²)² and B₅ = x⁹(1−x)²(1−x²). They are not products for d ≥ 6.

**Literature.** Garvan, "A new approach to the Dyson rank conjectures" (arXiv:2012.06676),
proves mod 5 from Hecke–Rogers double sums. One of them is
(zq)∞(z⁻¹q)∞(q)∞ R(z;q²) = Σ_{n≥0} Σ_{|j|≤n} (−1)ʲ zʲ q^{n(3n+1)/2 − j²} (1 − q^{2n+1}).
Garvan reports that the same method falls one equation short for mod 7.

## 11. The Durfee-size carries, and where stage 3 really happens (round 9)

These are exact generating-function computations (sympy, integer arithmetic). They are
evidence, not proofs.

**Carries (`carries*.py`).** Let S_d = Σ_{j≤d} w_j(x)/(x;x)_j be the partial sums of the core
identity. S_d is the value at ζ of all partitions of 5k+4 with Durfee size ≤ d.

- *Denominator:* S_d · (x^{⌊d/2⌋+1}; x)_{⌈d/2⌉} is a polynomial for every d ≤ 14 (mod 5),
  e.g. S_3 = x⁴/((1−x²)(1−x³)), S_4 = x⁶/((1−x³)(1−x⁴)), S_5 = x⁸/((1−x⁴)(1−x⁵)) +
  α x⁹(1−x)/((1−x³)(1−x⁴)(1−x⁵)).
- *Mod 7:* the same holds for d ≤ 10.
- *All residue classes:* it also holds for every residue class of n mod 5, not just n ≡ 4. So
  it is a structural property of the rank generating function, not a consequence of
  equidistribution.
- *Source:* the pattern comes from **w_d being divisible by (x;x)_{⌊d/2⌋}** (checked for
  d ≤ 11). A pole count makes this plausible: a pole of 1/((ζq)_d(ζ⁻¹q)_d) at a k-th root of
  unity occurs for about 2/5 of the multiples of k up to d, which is fewer than d/(2k).
- *Size:* the carries vanish to order about d²/4 in x, more than the trivial d²/5.

**Stage 3 splits in two (`stage3a.py`, `stage3b.py`).** In Durfee size d a partition is
(t, ν, c):

- t: complete blocks, a partition into parts ≤ d;
- ν: the leftover r-vector;
- c: the position in the leftover box.

Two kinds of cross-family move follow:

- *3a, t-independent:* match leftovers of different ν with the same |ν|. What remains per t is
  the minimal form of a coefficient of w_d. This leaves **8,655** partitions at n = 124.
- *3b, t-shifts by parts ≤ d/2:* since w_d = (x;x)_{⌊d/2⌋} u_d, the t-parts ≤ d/2 cancel by
  inclusion–exclusion. What remains lives on t with parts in (d/2, d] and is carried by the
  small polynomials u_d. This leaves only **155** at n = 124. The best possible within each
  Durfee size is 90.

Leftover after 3b, mod 5:

| n | 24 | 44 | 64 | 84 | 104 | 124 |
| --- | --- | --- | --- | --- | --- | --- |
| after stage 3b | 10 | 15 | 30 | 55 | 95 | 155 |

u_1 = −1, u_2 = 1, u_3 = x and u_4 = −x⁴, so Ê_d = u_d/(x^{⌊d/2⌋+1};x)_{⌈d/2⌉}. For d ≤ 4,
stage 3b is an explicit natural move. For example, at d = 3 the {0}-atom of family r = 0 at t
pairs with the {±1,±2}-atom of the |ν| = 5 group at t − e₁, which changes two parts 1 into one
part 2. Together they form a full 5-cycle, and what is left is counted by partitions into 2s
and 3s. For d ≥ 5 the coefficients of u_d involve α and stay small: |coefficient| ≤ 4 up to
d = 11.

**The reduced core identity:** Σ_d u_d(x)/(x^{⌊d/2⌋+1}; x)_{⌈d/2⌉} = 0. A combinatorial proof
of this identity, with natural matchings realising w_d = (x;x)_{⌊d/2⌋} u_d, would complete
stages 3 and 4.

**Stage 2b is not canonical (`pairing_ambiguity.py`).** The complementary pairing inside a
leftover box is forced only when each of the two classes has exactly one string. Forced pairs
cover:

| | mod 5, n = 54 | mod 7, n = 40 |
| --- | --- | --- |
| forced | 410 | 245 |
| ambiguous | 7,880 | 2,499 |

So a natural rule for stage 2b still needs a principled choice. For that reason it is not yet
formalised in Lean.

## 12. Glaisher groups: the natural cross-family move (round 10)

**Where the divisibility comes from.** Write F(y) = Σ_s [s+1] y^s, the value of one full
chain, and P(y) = Σ_{r≤m−2} [r+1] y^r, the value of one leftover piece. Then
1 − ζ^{±1} y divides 1 − ζ^{±2} y² (and 1 − ζ^{∓2} y³), so

F(y) · P(y²) = 1 + α y − α y³ − y⁴   (mod 5)

is a polynomial. In words, take a chain of parts of size i (any multiplicity s_i) together with
the leftover piece r_{2i} of parts of size 2i, and fix M = s_i + 2 r_{2i}. For M ≥ 5, and also
for M = 2, the families (s_i, r_{2i}) = (M − 2r, r) have total value 0. The move between them
is **Glaisher's: two parts i ↔ one part 2i.** This is what the "golden triples" are: at
M = 5 they are 1 − α − α² = 0. The same holds with three parts i ↔ one part 3i (degree 7,
so N ≥ 8). For mod 7, c = 2, 3, 4, 5 all work, because ζᶜ must avoid ζ^{±1}.

**The explicit rule (`glaisher_rule.py`).** The stages, in order:

1. The block rule.
2. Stage G, if the family lies in a Glaisher group:
   - *Layer 1:* the least i ∈ (j/2, j] with 2i ≤ d whose M is in the zero set; j = ⌊d/2⌋.
   - *Layer 2:* tripling pairs (i, 3i) with i ∈ (j/3, j/2], avoiding layer-1 coordinates.
   - Further layers for mod 7.
   - The pairs of one layer use disjoint coordinates, so the choice is the same for every
     member of a group.
   - A group's block-fixed partitions form S′ × U. Here S′ is the leftover box of the other
     coordinates, and U = ⊔_r B((M − c r) mod m) × B(r) is a finite set that depends only on
     M mod m. U is equidistributed, so the rule rotates the U-coordinate by a fixed
     rank-raising m-cycle structure and keeps S′.
3. The crystal stage on everything else.

On every partition of each n tested, the script checks that the map is a bijection of order m
that raises the rank by 1 mod m wherever it moves something. Share left fixed:

| n (mod 5) | 24 | 34 | 44 | 54 | 64 |
| --- | --- | --- | --- | --- | --- |
| block + crystal | 10.2% | 4.9% | 2.6% | – | – |
| block + **Glaisher** + crystal | 2.5% | 0.73% | 0.41% | 0.18% | 0.11% |

At n = 64 the rule leaves 1,850 of 1,741,630 fixed.

| n (mod 7) | 26 | 33 | 40 | 47 |
| --- | --- | --- | --- | --- |
| block + crystal | 21.3% | 14.3% | – | – |
| block + **Glaisher** + crystal | 12.6% | 8.0% | 4.8% | 2.7% |

At n = 9 and n = 14 (mod 5) exactly 5 partitions remain, which is the cross-Durfee minimum.

**Matching quality.** Single Glaisher moves on whole families give only part of the optimal
negation matching (`glaisher_moves.py`, e.g. 216 of 390 pairs at n = 54). The gain comes from
acting at the block-fixed level, where the chain of i absorbs all t_i.

**Still to do in this stage.**

- *Partial merges.* For mod 5, the doubling groups with M = 3 and M = 4 still contain one full
  cycle each. Pairing the CG strings of the members' pair-boxes by complementary length gives
  it, e.g. B(3) with the singlet of B(1)⊗B(1).
- *Naturalness inside U.* The cycles on U could be made natural in the same way, by strings of
  each member's two-factor box paired by complementary length across members. In a
  two-factor box each string length occurs once, so this pairing is essentially forced.
- *Lean.* Formalise stage G. The U-tables are finite.

## 13. Glaisher doubling layer proved in Lean (round 10, continued)

**Lean (`OPAC001/Glaisher.lean`).**

- *Generic part, every m:* `GTable m` is a rank-raising m-cycle table on the finite sets U(M).
  For any such table, `gPerm` is a permutation of order m, raises Dyson's rank by 1 mod m on
  its domain, and gives equidistribution there.
- *Tables:* for m = 5 (M = 2 or M ≥ 5) and m = 7 (M = 4 or M ≥ 9), the tables are checked by
  `decide +kernel` on canonical keys. U(M) depends only on M mod m once M ≥ 2(m−2).
- *Combined:* `stage3Perm` is block, then Glaisher, then crystal, with the crystal rule
  restricted to non-Glaisher families. It has order m and raises the rank by 1 on its domain
  (`stage3_five_equidistributed`, `stage3_seven_equidistributed`).
- *Checks:* standard axioms only. The m = 7 tables take about 100 s and 4.8 GB.
- *Cross-check:* `glaisher_crosscheck.py` runs Lean's composite by `#eval` against the Python
  rule (doubling layer, crystal along strings) on all partitions of 14, 19 and 24 (mod 5) and
  12 and 19 (mod 7). There are 0 mismatches.

Share left fixed by the Lean-verified `stage3Perm`:

| n (mod 5) | 24 | 34 | 44 | 54 | 64 |
| --- | --- | --- | --- | --- | --- |
| fixed | 3.81% | 2.68% | 1.60% | 0.93% | 0.49% |

| n (mod 7) | 26 | 33 | 40 | 47 |
| --- | --- | --- | --- | --- |
| fixed | 16.1% | 12.0% | 10.8% | 8.0% |

The Python pipeline, which adds the tripling layer and complementary pairing, leaves 0.41%
at n = 44 and 0.11% at n = 64 (mod 5).

**What is left (`remain_analysis.py`, `excess_pattern.py`).** After the Python pipeline, the
fixed partitions within each Durfee size are almost equidistributed. At n = 44 there are 305
fixed, and the excess over full cycles summed over d is only 15, which is the cross-Durfee
minimum.

The excess comes in atoms, {0} (10000) or {±1,±2} (01111) for small d, and pairs across
Durfee sizes:

- n = 44: (d1, d2), (d3, d4), (d5, d6);
- n = 59: d1 with d3 and d3 with d4.

The d = 1 atom is always the four "top" hooks (n), (n−1,1), (n−2,1²), (n−3,1³). These are
exactly the partitions that Stanton's modified rank treats specially. Their partner is
(n/2, n/2) when n is even (d = 2) and (n/3)³ when 3 ∣ n (d = 3, e.g. [3,3,3] at n = 9).
This is the start of an explicit, natural cross-Durfee stage.

## 14. Tripling layer in Lean; generic layers (round 11)

**The Lean development is now generic in the multiplier c.**

- *`GLayer m`:* bundles c ≥ 2, the admissible pairs, a table `GTable m c`, and a guard. The
  layer axioms are bounds, disjointness of coordinates, and invariance of the guard under the
  move. Every result is proved for any layer.
- *Layers:* `layer2` (doubling, d/4 < i ≤ d/2) and `layer3` (tripling, d/6 < i ≤ d/4,
  3i ≤ d, 3i not a doubling partner). `layer3` is guarded by "no doubling pair qualifies",
  so the two domains are disjoint.
- *`glaisherPerm`:* block rule, then doubling, then tripling, then the crystal rule (outside
  both layers). It has order m, raises rank by 1 mod m on its domain, and gives
  equidistribution there.
- *Tables:* m = 5 uses doubling with M = 2 or M ≥ 5 (7 keys) and tripling with N ≥ 8 (6 keys).
  m = 7 uses doubling with M = 4 or M ≥ 9 (9 keys) and tripling with N ≥ 14 (8 keys).
- *Cost:* the m = 7 keys are in two files that are checked one after the other, each about
  85 s and 4.5 GB.
- *Cross-check:* `glaisher_crosscheck.py` compares by `#eval` with the Python rule on every
  partition of 14, 19, 24 and 29 (mod 5) and 12, 19 and 26 (mod 7). There are 0 mismatches.

Share left fixed by the Lean-verified `glaisherPerm`:

| n (mod 5) | 24 | 34 | 44 | 54 | 64 |
| --- | --- | --- | --- | --- | --- |
| fixed | 3.17% | 0.85% | 0.65% | 0.32% | 0.24% |

| n (mod 7) | 26 | 33 | 40 | 47 |
| --- | --- | --- | --- | --- |
| fixed | 16.1% | 10.9% | 7.4% | 4.1% |

For comparison (`config_cov.py`), at n = 44 (mod 5):

| configuration | fixed |
| --- | --- |
| doubling only | 1,205 |
| + tripling | 490 |
| + complementary pairing (Python only) | 305 |

## 15. String pairing across Glaisher groups; the first carries between Durfee sizes (round 12)

**Stage G* (`glaisher_star.py`).** Zero-sum groups are not needed. Every admissible pair
(i, c·i) defines a group of families for *any* M. Each member's two-factor pair box
B(r_i) ⊗ B(r) splits into sl2 strings. The rule then cycles:

- strings of length ≡ 0 mod m;
- pairs of strings with complementary lengths mod m, matched in canonical order across the
  members.

These are cycled on the U-coordinate, with S′ fixed. In a two-factor box each string length
occurs once, so the pairing is nearly forced.

Pairs are taken in order: doubling, then tripling. They use disjoint coordinates, so the
selection is the same for every member. Elements left unpaired at every level go to the
crystal stage on S′ ⊗ W₁ ⊗ W₂ ⊗ …, with factor order "other coordinates, then the pairs".
This is a subcrystal because every Wₗ is a union of pair-box strings.

**Stage P*.** The leftover pieces of these global strings are paired by complementary length
across the whole super-group (all member tuples with the same S′ and the same M values). On
every partition, the script checks that the map is a bijection of order m that raises the rank
by 1.

| n (mod 5) | 24 | 34 | 44 | 54 | 64 |
| --- | --- | --- | --- | --- | --- |
| Lean `glaisherPerm` | 3.17% | 0.85% | 0.65% | 0.32% | 0.24% |
| block + G* + crystal | 1.27% | 0.49% | 0.23% | 0.12% | 0.08% |
| + P* | 1.27% | 0.41% | **0.15%** | **0.07%** | **0.04%** |

| n (mod 7) | 26 | 33 | 40 | 47 |
| --- | --- | --- | --- | --- |
| Lean `glaisherPerm` | 16.1% | 10.9% | 7.4% | 4.1% |
| block + G* + crystal | 6.0% | 2.6% | 1.5% | 1.0% |
| + P* | 3.2% | **1.3%** | **0.77%** | **0.44%** |

Partitions left, against the cross-Durfee floor:

| | mod 5, n = 44 | mod 5, n = 54 | mod 7, n = 33 | mod 7, n = 40 |
| --- | --- | --- | --- | --- |
| left | 115 | 285 | 133 | 287 |
| floor | 15 | 20 | 21 | 42 |

What is left in each Durfee size needs moves that change S′ or the complete blocks t
(stage 3b).

**The first carries between Durfee sizes are natural.** For mod 5 and n = 5k + 4:

- Ê₃ = x/((1−x²)(1−x³)), and its atoms are partitions of k − 1 into 2s and 3s (complete
  blocks of parts 2 and 3).
- S₂ = −x/(1−x²) is one negative atom (the four top hooks) for odd k. It cancels the Ê₃ atom
  with t₃ = 0. That atom is the partition ((n−3)/2, (n−3)/2, 3), which is exactly the
  observed partner: [3,3,3] at 9, [8,8,3] at 19, [13,13,3] at 29.
- For even k the partner is (n/2, n/2), the Ê₂ atom.
- S₃ = x⁴/((1−x²)(1−x³)) → S₄ = x⁶/((1−x³)(1−x⁴)) is the identity
  p_{2,3}(N) = p_{3,4}(N) + p_{3,4}(N−2). A bijection for it is Glaisher doubling on the
  complete blocks: pair up the blocks of part 2 into blocks of part 4.
- S₄ → S₅ adds one more block insertion. From d = 5 on, an α-carry
  α x⁹(1−x)/((1−x³)(1−x⁴)(1−x⁵)) appears. So between Durfee sizes, too, the moves for
  d ≤ 4 are Glaisher moves, now on the complete blocks.

For mod 7 the first carries are S₁ = −β/(1−x), S₂ = −x(1+β)/(1−x²) and
S₃ = −x²(1+β)/(1−x³) (`carries7b.py`).

**A negative test (`bailey_finite.py`).** The finite Bailey-type sums
Σ_{d≤N} q^{d²}/((zq)_d (q/z)_d (q)_{N−d}) are not equidistributed (N = 2 already fails at
n = 4). So they give no refinement.

## 16. String pairing proved in Lean (round 12, continued)

`starPerm` is the composite block rule → G* (doubling, then tripling) → reordered crystal rule.
It is proved in Lean for every n, for m = 5 and m = 7.

**`CrystalBlock.lean`: adjacent factors keep their local cancellation.** For adjacent factors
P, P+1, every move `cmove` keeps min(c_P, r_{P+1} − c_{P+1}). The proof has three parts:

- *Prefix lemma:* below level i, a move at a higher level is a move at level i.
- *Two-level computation:* closed by `omega`. It was first checked in Python: 2.7 million
  cases with 0 violations, and also for arbitrary prefix data.
- *Consequence:* the crystal rule never moves a pair (c_q, c_{q'}) out of its own two-factor
  string.

**`CrystalOrd.lean`: the crystal rule for any factor order.** The order is a bijection σ_d of
{0, …, d−1}. All results of `Crystal.lean` carry over, with sums reindexed through σ.

**`GlaisherStar.lean`.**

- *Generic layers:* `STable` cycles a union C(M) of whole pair-box strings; membership depends
  only on `strOf e = (r, μ)`. `SLayer` selects the first pair whose U-coordinate lies in C,
  so the selection depends on positions as well as on the family. The layer theory is proved
  for every layer, and the tripling layer is guarded by "no doubling pair selects".
- *Reordered crystal:* `gsAny_crystalPermO_iff` shows the reordered crystal never moves a
  partition into or out of the string layers, because every pair is adjacent in the order.
- *Order:* `starOrder` lists the other coordinates first, then the doubling pairs, then the
  tripling pairs. It is built from a duplicate-free list, with adjacency proofs.
- *Tables:* `strGroup` pairs a string with the string of complementary length that has the same
  index in its class. Strings are ordered by (r, μ). `STable.ofKeys` reduces all M to finitely
  many keys.

**Table cost.** For m = 5 the 25 keys take 23 s and 3.1 GB. For m = 7 the 39 keys are split
three per file across 13 chained files, about 5 minutes in total.

**Cross-check.** `star_crosscheck.py` runs Lean's composite by `#eval` against
`glaisher_star.py` without P* on every partition of 14, 19, 24 and 29 (mod 5) and 12, 19 and
26 (mod 7). There are 0 mismatches.

Share left fixed by the Lean-verified `starPerm` (equal to G* + crystal in section 15):

| | n = 44 | n = 54 | n = 64 |
| --- | --- | --- | --- |
| mod 5 | 0.23% | 0.12% | 0.08% |

| | n = 33 | n = 40 | n = 47 | n = 54 |
| --- | --- | --- | --- | --- |
| mod 7 | 2.55% | 1.48% | 1.03% | 0.73% |

The P* stage (Python only) lowers these further: to 0.15% at n = 44 (mod 5) and to 1.3% at
n = 33 (mod 7).

## 17. Matching inside buckets, and the first cycles between Durfee sizes (round 13)

**Buckets (Python, `stage3c.py`, `bucket_pair.py`).** The partitions left by `starPerm` are
grouped into buckets (d, complete blocks T, weight w). Inside a bucket the leftover pieces of the
global string decomposition are paired by complementary length (P\*\*). This is checked to be a
bijection of order m that raises the rank by 1. Fixed partitions after P\*\*:

| | n = 24 | n = 34 | n = 44 | n = 54 |
| --- | --- | --- | --- | --- |
| mod 5 | 10 | 10 | 15 | 30 |

| | n = 33 | n = 40 | n = 47 |
| --- | --- | --- | --- |
| mod 7 | 49 | 70 | 84 |

`pp_floor.py` computes, for each Durfee size, the smallest number of partitions that *any*
rank-raising matching inside that Durfee size must leave (the imbalance of the rank classes
inside the Durfee size). For mod 5 the P\*\* leftovers equal this floor for every n = 4, …, 44.
From n = 49 on they are larger (20 against 15 at n = 49, 30 against 20 at n = 54). Pairing whole
pieces two at a time is not enough there; `pp_dclass.py` shows that pairing across a whole
Durfee class does not reach the floor either. Reaching it needs pieces to be cut and recombined.

**What is left at the floor is a carry between Durfee sizes.** For mod 5 the floor at Durfee
size 1 is always four partitions: the top hooks (n), (n − 1, 1), (n − 2, 1, 1), (n − 3, 1, 1, 1),
with ranks 3, 1, 4, 2 modulo 5. This is the carry S₂ = −x/(1 − x²) of section 15. The missing
residue 0 is supplied by one partner, found by searching the fixed partitions of Durfee size 2
and 3 (`final_residue.py`, `top7_odd.py`, `top7_check.py`):

* mod 5, n = 5k + 4: (n/2, n/2) for n even, ((n − 3)/2, (n − 3)/2, 3) for n odd (rank ≡ 0);
* mod 7, n = 7k + 5, k = 2q + e: the five hooks (n − j, 1ʲ), j ≤ 4, have ranks 4, 2, 0, 5, 3,
  and the residues 1 and 6 come from
  * e = 0: (7q + 3, 7q + 2) and (7q + 2, 7q + 2, 1),
  * e = 1: (7q + 5, 7q + 5, 1, 1) and (7q + 4, 7q + 4, 2, 1, 1).

All are fixed by `starPerm`; Python checks this for n < 260.

**Lean (`TopCycleFive.lean`, `TopCycleSeven.lean`), for every k.** The partners are given by
Durfee data, their ranks are computed, and fixedness by `starPerm` is proved symbolically:
no chain lies in a complete block, the one doubling candidate (Durfee size 2) has a U-coordinate
that the kernel-checked table does not cycle (two values of M for each modulus, by parity of k),
and the leftover strings are too short for the crystal rule (`not_crystalAtO_of_small`,
`not_sd7_of`). The five (seven) partitions are distinct (number of parts and largest part), and
`List.formPerm` gives the cycle. `fullPerm5 k = starPerm.trans topPerm` is a permutation of the
partitions of 5k + 4 of order 5 that raises the rank by 1 modulo 5 on everything it moves
(`full_five_equidistributed`); `fullPerm7` does the same for 7k + 5. These are the first cycles in
the project that cross Durfee sizes, and they hold for every n in the two residue classes.

**Size of the step.** Five (seven) partitions per n. The aim is the general cross-Durfee rule:
the carries S_d of section 15 for larger d (which for d ≥ 5 involve the extra term α), together
with a within-Durfee matching that reaches the floor.

## 18. The leftover pieces are centred strings (round 13, continued; Python only)

After `starPerm` and the bucket pairing P\*\*, the remaining partitions fall into a few
*pieces* (the leftover segments of the global strings). `centered_check.py` and
`leftover_pieces.py` show:

* **Every leftover piece is a centred step-2 string.** A piece of length L has ranks
  −(L − 1), −(L − 3), …, L − 1 modulo m, the weights of an sl₂ string of length L. This holds
  for *every* n tested, not only n ≡ 4 (mod 5) or n ≡ 5 (mod 7): mod 5 at n = 4, …, 44 and
  20, 21, 22, 23, 30, 31; mod 7 at n = 5, …, 40 and 20, 21, 22, 23.
* **Lengths L and m − L occur equally often exactly in the Dyson classes.** For n = 5k + 4
  and 7k + 5 the counts balance in every case tested (also n = 49, 54, 59 for mod 5). For the
  other n they do not.

Because a centred piece's residues depend only on its length, the leftover set is
equidistributed if and only if the counts of lengths L and m − L agree. So for this pipeline,
Dyson's theorem on the leftovers is *equivalent* to this balance of string lengths, and any
pairing of a length-L piece with a length-(m − L) piece (their union is one full step-2 cycle
of residues) gives a rank cycle there.

The numbers are small. Mod 5: 2, 4, 2, 4, 4, 6 pieces at n = 19, …, 44, then 8, 12, 14 at
n = 49, 54, 59. Mod 7: 4, 6, 6, 14, 20 pieces at n = 12, …, 40. In every case up to n = 44
(mod 5), pairing the length-1 pieces with the length-4 pieces in order of Durfee size reproduces
the top cycle and gives one further 5-cycle per carry (for example (8, 8, 8) with a length-4
piece of Durfee size 4 at n = 24).

**What this does and does not give.** It is not a solution. The balance of lengths is proved
here only through Dyson's theorem, and a pairing "in order of Durfee size" is a global choice,
not a natural local rule. What it does give is a sharp target: a natural, provable rule that
pairs centred leftover strings of complementary lengths, presumably by carrying pieces between
Durfee sizes as the series S_d of section 15 suggest. The top cycles of section 17 are the
first case (length-4 pieces at Durfee size 1 with length-1 pieces at Durfee size 2 or 3), and
they are proved in Lean.

## 19. A family of carry cycles, proved in Lean (round 14)

An outside write-up (pasted into the session by Simon) proposed a two-parameter family of cycles
between Durfee sizes for m = 5. Some symbols were lost in the paste; the construction was
reconstructed from it and from the leftover data of sections 17 and 18:

* **Source:** Durfee size 3, arm data (0, 5A, 5B), no legs, with B ≥ 1 and 2A + 3B = k − 1
  (so the size is 9 + 10A + 15B = 5k + 4). Rank 5A + 5B ≡ 0.
* **Destination for A = 2h:** Durfee size 4, arm data (0, a₁, 5(B − 1), a₃), leg data
  (0, b₁, 0, b₃), with (a₁, b₁, a₃, b₃) = (1, 1, 1 + 5h, 0), (0, 2, 5h, 1), (2, 0, 1 + 5h, 0),
  (0, 2, 1 + 5h, 0): ranks 1, 2, 3, 4 modulo 5.
* **Destination for A = 2h + 1:** Durfee size 5, arm data (a₀, a₁, 5(B − 1), 1 + 5h, 0), leg data
  (b₀, b₁, 0, 0, 0), with (a₀, b₀, a₁, b₁) = (2, 1, 0, 1), (0, 3, 0, 1), (2, 1, 1, 0), (1, 2, 0, 1).

Examples: (8, 8, 8) at n = 24, (13, 13, 8) at n = 34, (18, 18, 8) at n = 44, each with the
length-4 piece listed in section 17. The number of cycles for n = 5k + 4 is the number of B ≥ 1
with 3B ≤ k − 1 and k − 1 − 3B even, about k/6.

**Exact check (`carry_check.py`).** 1180 cycles, every n = 9, …, 604 with n ≡ 4 (mod 5): sizes,
ranks 0, 1, 2, 3, 4 in cycle order, every member fixed by `starPerm`, disjoint from the top cycle
and from each other. 0 failures.

**Lean (`CarryFive.lean`), for every k and every admissible B.** Fixedness by `starPerm` is proved
symbolically from the Durfee data, with one criterion (`not_sd5_of`) for Durfee sizes up to 5:

* no chain lies in a complete block (the parameters enter only through multiples of 5 at the
  upper indices 2 and 3, the "inert multiplicities" of the write-up);
* the doubling pair (2, 4) and the tripling pair (1, 3) have U-coordinates that the
  kernel-checked tables do not cycle: M = 4, e = (1, a₁, a₃ − 5h) and M = 0, e = (0, 0, 0) at
  Durfee size 4; M = 3, e = (1, a₁, 1) and M = 3, e = (0, a₀, 0) at Durfee size 5;
* the crystal rule does not fire: at Durfee size 4 the leftover strings are short; at Durfee
  size 5 the reordered scan (factor order 4, 1, 3, 0, 2) is computed exactly and gives
  E + F = 3 < 4.

The members of a cycle are distinct (different numbers of parts), `B` is recovered from any member
(`ckey`), so different cycles are disjoint, and no member has the top-cycle shape. `carryPerm k`
is the product of the cycles, and `fullPermC k = starPerm, then the top cycle, then carryPerm` is a
permutation of order 5 that raises the rank by 1 modulo 5 on everything it moves
(`fullC_five_equidistributed`).

**What the write-up claimed that is not used here.** Its eligibility argument went through the
bucket-pairing stage P\*\* (Python only). The Lean theorem does not need P\*\*: it only needs the
members to be fixed by `starPerm`, which is proved directly. Its claim that these are exactly the
P\*\* survivors was not checked beyond the cases in section 17.

**Size of the step.** About k/6 cycles (5k/6 partitions) per n, against the much larger set that
`starPerm` leaves. At n = 44, `starPerm` leaves 175 partitions; the top cycle and the one carry
cycle take 10 of them. The analogous families for mod 7, and for the other leftover pieces of
section 18 (lengths 2 and 3), are the next targets.

## 20. Family (b): Durfee size 5 to 6, proved in Lean (round 14, continued)

Proposed by ChatGPT (via Simon) from the n = 44 leftovers of section 17, and labelled there as
conjectured: for t ≥ 0 and n = 44 + 30t,

* P0: d = 5, a = (2, 1, 10t, 1, 2), b = (1, 0, 0, 0, 0), rank 5 + 10t ≡ 0;
* R(a0, b0): d = 6, a = (a0, 1, 0, 0, 0, 5t), b = (b0, 0, 1, 0, 0, 0), a0 + b0 = 3, rank
  a0 − b0 + 5t; residues 1, 2, 3, 4 for (a0, b0) = (2, 1), (0, 3), (3, 0), (1, 2).

**Exact check (`familyb_check.py`):** t = 0, …, 39 (n = 44, …, 1214). All members are fixed by
`starPerm`, the ranks are right, and the cycle is disjoint from the top cycle and every carry
cycle of section 19. 0 failures.

**Lean (`CarryFiveB.lean`), for every t.** Fixedness by `starPerm`:

* P0: doubling pair (2, 4) with M = 3, e = (1, 1, 1); tripling pair (1, 3) with M = 3,
  e = (0, 2, 0); neither is cycled. The reordered scan gives (E, F) = (0, 5), and F = 5 is not
  in a complete block of E + F = 5.
* R: doubling pairs (2, 4) and (3, 6) with M = 1, e = (0, 1, 0) and M = 1, e = (0, 0, 0); no
  tripling pair at Durfee size 6; the reordered scan (factor order 0, 4, 1, 3, 2, 5) gives
  E + F = 3.

Disjointness from the carry cycles uses their shape (Durfee size ≤ 4, or Durfee size 5 with no
column of height 5); P0 has two columns of height 5.

`Combine.lean` adds a general tool: `RankPerm5` packages a rank-raising permutation of order 5
with its domain, and `addCycle` adds any disjoint explicit 5-cycle with ranks 0, …, 4.
`fullB5 k` is the whole rule so far.

**Why these families work: inert multiplicities.** In both families the parameters enter only as
multiples of 5 added to arm counts at indices that the rule reads only modulo 5: upper indices of
Glaisher pairs (where only s mod 5 enters M) and unpaired indices (where only r = s − base(s) and
c = a − base(s) enter the crystal). Adding 5 to such an arm count changes neither the block test,
nor M and e, nor the crystal data. A general Lean lemma of this form would turn every leftover
cycle found at small n into an infinite family, provided the sizes of the five members grow
together. This is the next structural target.

## 21. Pull request #1 (boundary splitting) and carry cycles for mod 7 (round 15)

**Review of pull request #1.** A separate session added the boundary-splitting work (notes in
`BOUNDARY_SPLITTING.md`). Checked here: every new file in `OPAC001/` builds with Lean 4.19.0 and
Mathlib v4.19.0 when the large tables are built one at a time (each table file takes about 2–4
minutes); there is no `sorry`, `native_decide` or new axiom; the axiom audit of `not_sd5_iff`,
`res5_region`, `casAll`, `cascade_equidistributed` and `cascade_pow` shows only `propext`,
`Classical.choice` and `Quot.sound`. Its rule `casAll` contains the top cycle and the carry cycles
of sections 17 and 19 as special cases. As its notes say, the claim that `casAll` moves every
partition with Durfee size at most 6 is checked by computer only, and the Durfee-8 step is a
draft. The modules are now imported by the root file, so `lake build` checks them.

**Carry cycles for mod 7 (Python `fam7_check.py`, Lean `FamSeven.lean`).** After `starPerm` and the
top cycle, the mod 7 leftovers at n = 12, 26 (k odd) and n = 33 (k even) contain complete 7-cycles
that extend by adding 7 arm columns at the inert index 1 (part size 2):

* **M1, k = 2u + 1, n = 12 + 14u**, ranks 0, …, 6: d = 3, a = (1, 7u, 0), b = (0, 1, 0);
  d = 3, a = (0, 7u, 1), b = 0; d = 2, a = (0, 7u), b = (2, 3); d = 2, a = (1, 3 + 7u), b = (1, 0);
  d = 2, a = (0, 1 + 7u), b = (2, 2); d = 2, a = (2, 3 + 7u), b = 0; d = 3, a = (0, 7u, 0),
  b = (0, 0, 1). Together with the two top partners, the four Durfee-2 members are the whole
  length-6 leftover piece at Durfee size 2.
* **M2a, M2b, k = 2u + 4, n = 33 + 14u**, all at Durfee size 3: a length-1 piece with a length-6
  piece, and a length-2 piece with a length-5 piece (data in `FamSeven.lean`).

Exact check: M1 for u = 0, …, 59 (n = 12, …, 838) and M2 for u = 0, …, 59 (n = 33, …, 859), all
members fixed by `starPerm`, ranks in order, disjoint from the top cycle and from each other;
0 failures. Lean, for every k: fixedness through `not_sd7_of3` (no complete block, the doubling
pair (1, 2) has U-coordinates that the kernel-checked table does not cycle, leftover strings
short), distinctness and disjointness through (number of parts, largest part), combined by the
general combinator `RankPermM.addCycle` into `full7M k`.

**Size of the step for mod 7.** One or two cycles per n. The mod 7 leftovers are much larger than
mod 5 ones (2.6% of the partitions of 33 after `starPerm`), and the same-size cycling and region
decomposition of pull request #1 have not been done for mod 7. That is the natural next step:
the region decomposition is already checked in Python for mod 7 (n ≤ 36, `BOUNDARY_SPLITTING.md`).

## 22. Same-size cycles for mod 7 (round 15, continued)

The region method of pull request #1, ported from m = 5 to m = 7.

* `InertSeven.lean`: the bump lemmas of `InertFive.lean` hold for every m and are reused. New for
  m = 7: the canonical-key thresholds 10 (doubling) and 15 (tripling); kernel checks that every
  local state of a lower Glaisher index with block quotient 1 or 2 (3 for tripling) is cycled,
  so by induction every lower index of a residual partition has s_p < 7 (`frozen72`,
  `frozen73`); the residual predicate `Res7`; `res7_region`; and the exact criterion
  `not_sd7_iff` (both directions).
* `SevenEnc.lean`, `SevenTable*.lean`, `SevenCycles.lean`: regions are coded in base 100
  (a local state (r, c) with r ≤ 5 has 21 values). The residual regions with Durfee size ≤ 4
  (21 + 35 + 469 + 2233 of them) are grouped by (d, Σ(j+1)r_j); inside each group the regions
  with ranks 0, …, 6 are matched in canonical (sorted) order, giving 355 cycles (5,761 with
  Durfee size 5, see below). The kernel checks each cycle; `sameRP` is the resulting permutation, and
  `not_sd7_of_sameDom` shows it moves nothing `starPerm7` moves.
* `FullSeven.lean`: `RankPermM.union` joins rank-raising permutations with disjoint domains. The
  top cycle and family M1 lie outside the table regions (their region codes are not keys, checked
  by the kernel), so `full7S k = starPerm7 + top cycle + M1 + same-size cycles`. Families M2a and
  M2b use 9 table regions (for example the length-6 piece of M2a lies in the group
  (d, Σ(j+1)r_j) = (3, 10)), so they are not part of `full7S`.

**Extended to Durfee size 5.** The 38,360 residual regions with Durfee size 5 (from about 4 million
local boxes, 38 s in Python) add 5,406 cycles: 5,761 in all, kernel-checked in 24 files (about an
hour). The literal lists are split into one definition per hash bucket, since a single
40,000-entry literal exceeds the elaboration limit.

What `full7S` leaves (`cover7.py`, `CYC7=cycles7_d5.json`): n = 12: nothing; n = 19: 7; n = 26: 7;
n = 33: 21; n = 40: 49 (20 of them Durfee 6); n = 47: 301 (270 of them Durfee 6). A Durfee-6 table
would be about 16 times larger again, beyond what the kernel can check here in reasonable time.

**The remainder is a boundary-splitting cascade, as for m = 5** (`left7.py`). Write G for the
four Durfee-3 regions with remainders r = (1, 0, 3) and ranks 2, 3, 4, 5 (free part sizes 2 and 3,
quotients t₁, t₂), T₃ for the three Durfee-3 regions r = (1, 1, 0), (0, 0, 1), (0, 0, 1) with
ranks 0, 1, 6, and T₄ for the analogous Durfee-4 trio r = (1, 1, 0, 0), (0, 0, 1, 0), (0, 0, 1, 0).
Then G(t₁, t₂) with t₁ ≥ 1 joins T₃(t₁ − 1, t₂ + 1) (one block of 2s traded for one block of 3s:
n = 33 is G(1, 0) with T₃(0, 1)); G(0, t₂) joins T₄ (n = 19 is G(0, 0) with T₄(0)); and the T₃
points with t₂ = 0 are exactly the trio of family M1, which joins the Durfee-2 piece. Porting the
cross-size family framework of pull request #1 (`CrossFam.lean`) to m = 7 is the next step.

## 23. The first cross-size families for mod 7 (round 15, continued)

**Defects.** After the same-size cycles (Durfee size ≤ 5), each group (d, corner size C) leaves a
small defect (`defects7.py`), always a union of centred residue sets ({0}, {1, 6}, {2, 5},
{3, 4}, …), for example (3, 19): ranks 2, 3, 4, 5; (3, 12): ranks 0, 1, 6; (4, 26): ranks
0, 2, 3, 4, 5; (5, 26): ranks 1, 6.

**Families** (`casc7.py`, `casc7b.py`; Lean `CrossFamSeven.lean`, `CascSeven.lean`). With G, T₃, T₄
as in section 22:

* `famM1`: T₃(u, 0) with the Durfee-2 piece (family M1, rewritten as a `Fam`, so `casc7` no longer
  uses the list version);
* `famF1`: G(t₁ + 1, t₂) with T₃(t₁, t₂ + 1);
* `famF2`: G(0, t₂) with T₄(t₂);
* `famF3`: corner size 26, the Durfee-4 defect at t = (0, 0, p₀, p₁) with the Durfee-5 defect at
  t = (0, 0, p₀, p₁, 0);
* `famF4a`, `famF4b`: the same at corner size 33, where the two defects make exactly two cycles.

`casc7 k` = `starPerm7` + top cycle + same-size cycles + these six families. Lean proves, for every
k, that it is a permutation of order 7 raising the rank by 1 on its domain; each family is checked
to be well formed, to lie in the `starPerm7` residual, outside the table and the top cycle, and to be
disjoint from the others (shared keys differ in a quotient coordinate).

**Coverage (computer check).** `casc7` matches every partition of n = 5, 12, 19, 26 and 33: for
these sizes it is a complete explicit rank bijection for Dyson's mod 7 rank. At n = 40 it leaves 42
(6 at Durfee size 4, 16 at Durfee size 5, 20 at Durfee size 6); at n = 47, 287 (270 at Durfee
size 6); at n = 54, 1,190 (1,147 at Durfee size 6). The next obstruction is Durfee size 6, where
the free part sizes change from {3, 4, 5} to {1, 4, 5, 6} (the odd-to-even step of the cascade) and
a same-size table would be about 16 times larger.

## 24. Literature check (19 December 2026)

Searched for explicit, bijective or crystal proofs of Dyson's rank conjectures (mod 5 and mod 7).

* **No explicit rank bijection was found.** The known proofs are analytic: Atkin and
  Swinnerton-Dyer (1954, Lambert series and elliptic functions), Garvan (2016, harmonic Maass
  forms), Garvan, "A new approach to the Dyson rank conjectures" (arXiv:2012.06676, Ramanujan J.
  61 (2023)), using Hecke–Rogers series, and Q. Sun (arXiv:2406.06294, 2406.07469; 2024–25),
  using exact formulae and vanishing of Kloosterman sums.
* **Garvan's Hecke–Rogers route is the most elementary.** It proves the mod 5 conjecture from
  two z-analogues of Hecke–Rogers identities by 5-dissection; the mod 7 case by this route is
  left open. Garvan asks for simple and combinatorial proofs of these identities, which would give
  a truly elementary proof.
* **Cranks, not ranks, have explicit bijections.** Garvan, Kim and Stanton (Invent. Math. 1990)
  give cranks for mod 5, 7, 11, 25 through t-cores and explicit bijections (the Littlewood
  decomposition into a t-core and a t-quotient); Garvan extended this to 49n + 47. These are
  statistics other than Dyson's rank.
* **Bijective work on rank symmetries.** Boulet and Pak (JCTA, 2006) and Boulet (2006) prove
  symmetries of generalised ranks with successive Durfee squares by direct bijections, as part
  of combinatorial proofs of Rogers–Ramanujan-type identities.

**What this means for this project.** The rank generating function used throughout is the
Durfee-square series R(z; q) = Σ_d q^{d²} / ((zq; q)_d (z⁻¹q; q)_d), and our Durfee data (d, a, b)
are exactly its terms (arms carry z, legs z⁻¹). Garvan's identities multiply R(z; q) by
(zq)_∞ (z⁻¹q)_∞ (q)_∞, which turns each Durfee term into
q^{d²} (zq^{d+1})_∞ (z⁻¹q^{d+1})_∞ (q)_∞, a product whose tail factors begin at q^{d+1}, just as
our carries S_d have denominators (x^{⌊d/2⌋+1}; x)_{⌈d/2⌉}. A combinatorial proof of Garvan's
identities at z = ζ₅ (a sign-reversing involution, Durfee size by Durfee size) is therefore the
most promising source of a uniform cross-size rule. No such proof exists in the literature.

## 25. Conjugation: two bijections suffice mod 5, three mod 7 (proved in Lean)

`OPAC001/Conjugate.lean` defines conjugation `conjP` on partitions by swapping the arm and leg
data of the Durfee decomposition, and proves `conjP_conjP` (an involution) and `rank_conjP`
(rank λ′ = −rank λ). So conjugation swaps rank classes 1 ↔ 4 and 2 ↔ 3 mod 5
(1 ↔ 6, 2 ↔ 5, 3 ↔ 4 mod 7) and fixes class 0.

**The reduction.** From any rank-cycling rule σ (`RankPerm5` or `RankPermM 7`) the file builds a
new rule `viaConj` that uses σ only on the first half of the classes:

* mod 5: 0 →σ 1 →σ 2 →conj 3 →(conj σ⁻¹ conj) 4 →(σ⁻¹ conj) 0;
* mod 7: 0 →σ 1 →σ 2 →σ 3 →conj 4 →(conj σ⁻¹ conj) 5 →(conj σ⁻¹ conj) 6 →(σ⁻¹ conj) 0.

Lean proves that `viaConj` is again a permutation of order m raising the rank by 1, and
`viaConj_total`: if σ moves every partition of n, so does `viaConj`. So the open problem is
equivalent to finding **two** natural bijections mod 5 (class 0 → 1 and class 1 → 2) and
**three** mod 7 (0 → 1, 1 → 2, 2 → 3); conjugation supplies the rest. All six new results use only
the standard axioms (audit.txt, 159 results).

**Caution.** The new rule is not "dihedral": conj ∘ viaConj ∘ conj is not viaConj⁻¹ in general,
because the conjugate of a class-0 point lies in a different orbit unless it is self-conjugate.

**Experiment.** The set of partitions fixed by starPerm is *not* closed under conjugation
(`research/conjugation/conjres.py`):

| m | n | fixed by starPerm | fixed, with conjugate not fixed |
|---|---|---|---|
| 5 | 24 | 20 | 12 |
| 5 | 29 | 35 | 25 |
| 5 | 34 | 60 | 44 |
| 5 | 39 | 115 | 87 |
| 7 | 19 | 35 | 13 |
| 7 | 26 | 147 | 62 |
| 7 | 33 | 259 | 155 |

So `viaConj` applied to starPerm is a genuinely different rule, but its fixed set has the same
size (both are equidistributed). The useful point is structural: a future natural rule needs to
be found only on classes 0–2 (mod 5) or 0–3 (mod 7).

## 26. The leftovers are whole crystal-string tails (computer experiment)

Scripts: `research/crystal_tails/` (`tails2.py`, `surplus.py`, `samers.py`). Only the regions
that matter are counted: corner size C ≡ 4 (mod 5), C ≡ 5 (mod 7).

For a fixed pattern of remainders r = (r_0, …, r_{d−1}), the corner states c (0 ≤ c_j ≤ r_j) form
the sl₂ crystal B(r_0) ⊗ … ⊗ B(r_{d−1}) in the reordered tensor order `starOrd`, and the rank
class of a state is Σ(2c_j − r_j), its weight. The crystal step of starPerm cycles each string of
length L in blocks of m and leaves its top L mod m states (the "tail"). The Glaisher step then
removes further states. Findings:

1. **Glaisher never cuts a tail.** Every tail is either kept whole or removed whole. Checked for
   every tail: mod 5 for d ≤ 8 (29,668 kept, 2,571,286 removed at d = 8), mod 7 for d ≤ 6
   (9,862 kept, 1,309,702 removed at d = 6). So the regions left by starPerm are exactly a
   disjoint union of whole string tails.
2. **Each tail is a symmetric arc of rank classes.** A tail of a string of length L ≡ ℓ (mod m)
   has ℓ states, with classes {ℓ−1, ℓ−3, …, 1−ℓ} mod m. Mod 5 these are {0}, {±1}, {0, ±2},
   {±1, ±2}; mod 7 {0}, {±1}, {0, ±2}, {±1, ±3}, {0, ±2, ±3}, {±1, ±2, ±3}. So a tail of type ℓ
   and a tail of type m − ℓ together contain each rank class exactly once.
3. **Same-size cycles = pairs of complementary tails (mod 5).** Pairing tails of types 1↔4 and
   2↔3 inside each same-size group gives the maximum number of same-size cycles in every group
   with d ≤ 6, and in all but one group at d = 7 (C = 84) and at d = 8 (C = 104), where it is one
   short (two leftover tails of types 3 and 4 still make one more cycle if one tail is split):

   | Durfee size d (mod 5) | 3 | 4 | 5 | 6 | 7 | 8 |
   |---|---|---|---|---|---|---|
   | most same-size cycles | 2 | 6 | 56 | 195 | 1,599 | 14,824 |
   | by complementary tail pairs | 2 | 6 | 56 | 195 | 1,598 | 14,823 |
   | pairs possible inside one remainder pattern r | – | – | 31 | 146 | 1,323 | 13,342 |

   The first row is exactly the number of same-size cycles in the Lean tables. Mod 7 the
   pairing is a little short (d = 3: 7 of 8, d = 4: 40 of 42, d = 5: 767 of 774, d = 6: 4,885
   of 4,906); there a few tails must be split.
4. **Which tails pair with which is the remaining choice.** A growing share of the pairs can be
   made inside one remainder pattern (55% at d = 5, 90% at d = 8, mod 5); the rest must join
   different patterns with the same Σ(j+1)r_j, for example r = (2,1,0) with r = (1,0,1). No
   fixed local rule was found that makes this choice uniformly; the direction of the surplus
   (more type-1 tails than type-4, or the reverse) changes from group to group.

So the same-size part of the problem is now a matching of whole crystal-string tails, of
complementary types, inside each same-size group. A natural rule would be a canonical bijection
between tails of length ≡ ℓ and tails of length ≡ m − ℓ (mod m).

**A side result for mod 7.** Only corners with C ≡ 5 (mod 7) matter for n = 7k + 5. The earlier
estimate of 34,657 same-size cycles at Durfee 6 counted all residues; only **4,906** are needed
(the Lean tables for d ≤ 5 likewise contain all residues, while only 8 + 42 + 774 cycles are
needed). Extending the mod 7 rule to Durfee 6 is therefore about seven times cheaper than
estimated.

## 27. Lean: the mod 7 rule is complete for n ≤ 33, the mod 5 rule for n ≤ 39

`OPAC001/CoverSeven.lean` proves `casc7_total`: for n = 7k + 5 with k ≤ 4 (n = 5, 12, 19, 26,
33), `casc7` moves every partition of n. Method:

* the verified enumeration `gen` lists all partitions (`sortedParts_mem_gen`);
* `CovL` is a list-level condition: not fixed by starPerm (`¬ Res7`, via `not_sd7_iff`), or a
  same-size key, or one of the seven top-cycle partitions, or in one of the six families;
* `decide +kernel` checks `CovL` for all partitions (10,143 for n = 33), split by largest parts
  into chunks of at most 350 partitions (`gen_split`), so each file needs at most 4.8 GB;
* same-size keys are checked through `codes7`, a list of 364 keys in table order, which is
  checked once to be a sublist of the 40,327 keys (`codes7_isSub`).

It uses only the standard axioms (audit.txt). It turns the earlier Python check for n ≤ 33 into
a Lean theorem. It is about finitely many n only.

**Mod 5, n ≤ 39.** `OPAC001/CoverFive.lean` proves `casAll8_total` the same way: for
n = 5k + 4 with k ≤ 7 (n = 4, 9, …, 39), `casAll8` moves every partition of n (50,295 partitions
in all; 675 chunks in 17 files, `research/coverage/gen_cover5.py`). For n ≤ 39 the Durfee size is
at most 6, so only the first same-size table and the 61 families can occur.

**Mod 5 by the same method is not feasible to n = 79.** The kernel check runs at roughly 35
partitions per second; n = 79 has 4,697,205 partitions (more than a day of kernel time). A Lean
proof up to 79 needs the structural route: reduce a fixed partition to its region corner and its
free quotients t (the lemmas `frozen72`/`frozen73`, `res7_region` and their mod 5 versions
already give this), then check the finitely many corners with C ≤ 79 instead of all partitions.

## 28. Mod 7: the Durfee-6 stage (complete for n ≤ 47)

Scripts: `research/same7/d6/` (`sim7.py` region-level simulator, `gen6.py`, `design.py`,
`check_ext.py`), `research/same7/gen_lean7_six.py`, `research/same7/gen_cascS.py`.

* **Durfee-6 same-size table.** Only corners with C ≡ 5 (mod 7) are needed: 4,906 cycles
  (`SixTable*`, namespace `InertSeven.Six`, 491 chunks checked by the kernel), with the proof of
  `SevenCycles.lean` reused in `SixCycles.lean`. `SixDig.lean` checks that the old keys have
  Durfee size ≤ 5 and the new ones Durfee size 6, so the two tables are disjoint.
* **The leftovers are rays along part size 4.** At Durfee size 4–7 the index j = 3 (part size 4)
  is never a lower Glaisher index, so every leftover region contains the direction
  "one more block of four" (t₃ + 1, size +28). Hence the leftover set is a union of rays along
  t₃ through "base points" (points whose t₃-predecessor is not left over), and since everything
  matched so far is balanced, the base points of each size are themselves balanced (equally
  many in each rank class), by induction on n.
* **Eight ray families.** After the table, 28 points are left at n = 40 and 28 at n = 47 (all
  base points). `famS0` … `famS7` are the rays along t₃ through them, the seven points of each
  family taken in table order (`fibfams_d6.json`). `casc7S` = `casc7` + `Six.sameRP` + these
  families is proved in Lean to be a permutation of order 7 with rank +1 on its domain, for every k
  (`CascSevenB.lean`).
* **Coverage (proved in Lean).** `casc7S_total`: `casc7S` matches every partition of every
  n = 7k + 5 ≤ 47 (`CoverSevenS*.lean`: kernel checks over all 37,338 partitions of 40 and
  124,754 of 47, in 58 files, `research/coverage/gen_cover7S.py`; the needed table keys are
  checked chunk by chunk of the table so the kernel never walks the whole key list). By the
  simulator, left at n = 54: 84 (Durfee 5: 7, Durfee 6: 41, Durfee 7: 36); n = 61: 525 (mostly
  Durfee 7). The next stage needs a Durfee-7 table; note that from Durfee size 8 on, part size 4
  is a lower Glaisher index, so the ray structure along t₃ stops there.

The choice of the seven points of each family is by table order, not by a natural rule; the ray
structure along t₃ is the only uniform ingredient.

## 29. An equivalent form: complementary string lengths (observation)

For Durfee data (d, s) with s = a + b, the states a (0 ≤ a_i ≤ s_i) form the sl₂ crystal
B(s₀) ⊗ … ⊗ B(s_{d−1}) and Dyson's rank is the weight Σ(a_i − b_i). A string of length L has
weights L − 1, L − 3, …, 1 − L; cycling each string in blocks of m leaves its top L mod m
states, which form the symmetric arc A_ℓ of rank classes {ℓ − 1, ℓ − 3, …, 1 − ℓ} (ℓ = L mod m).
Write n_ℓ for the number of strings of length ≡ ℓ (mod m) over all partitions of n, that is, the
number of highest-weight partitions with rank ≡ ℓ − 1. Then

  (number with rank ≡ c) − (number with rank ≡ c′) = combination of n_ℓ − n_{m−ℓ},

and since the values [ℓ]_ζ = (ζ^ℓ − ζ^{−ℓ})/(ζ − ζ^{−1}), 1 ≤ ℓ ≤ (m−1)/2, are linearly independent,
**the rank is equidistributed mod m exactly when n_ℓ = n_{m−ℓ} for every ℓ.** Equivalently, with
h(r) = N(r, n) − N(r + 2, n) (the number of highest-weight partitions of rank r ≥ 0):

  Σ_{r+1 ≡ ℓ} h(r) = Σ_{r+1 ≡ −ℓ} h(r)   (mod 5: classes 0 ↔ 3 and 1 ↔ 2; mod 7: 0 ↔ 5, 1 ↔ 4, 2 ↔ 3).

Checked for n = 4, 9, …, 34 (for example n = 34: 280, 285, 285, 280 for r ≡ 0, 1, 2, 3, and 263 for
r ≡ 4, the strings of length ≡ 0). So a natural rank bijection is the same thing as a natural
bijection between highest-weight partitions whose string lengths are complementary mod m: cycle
each string in blocks of m and glue each leftover tail A_ℓ to a tail A_{m−ℓ}. This is only a
reformulation (it is equivalent to the theorem of Atkin and Swinnerton-Dyer), but it isolates
exactly what a natural rule must do, uniformly in n and in the Durfee size. §26 shows the same
structure inside the existing rule: after starPerm the leftovers are whole tails, and same-size
matching is complementary-tail pairing.

## 30. Complementary stacks: tableau Durfee symbols and the obstruction (round 53)

Prompted by the round-53 recommendation to look for a structural map between complementary
stacks (mod 7, lengths 1 ↔ 6) rather than another Durfee table. Scripts: `research/stacks/`.

**Circularity.** Agreed: §29 is an equivalence, so it cannot be used to *prove* that
complementary stacks are equinumerous. A solution must construct the partner map directly; the
counts then follow from it. Nothing below assumes the theorem of Atkin and Swinnerton-Dyer; the
balance checks are computer checks, used only as tests.

**1. The highest-weight stacks are tableau Durfee symbols (observation, checked).** Write the
Durfee symbol of a partition as two rows, the arm column heights (top) and the leg lengths
(bottom), each increasing. With the increasing tensor order, the signature rule says a state is
highest weight iff Σ_{i≤k} b_i ≤ Σ_{i<k} a_i for every k, which is exactly the condition that the
i-th bottom entry is larger than the i-th top entry: **the two rows form a semistandard tableau**.
So the stacks of length L at size n are in bijection with

  partitions of n of rank L − 1 whose Durfee symbol is a tableau

(equivalently: two-row SSYT of shape (b + L − 1, b), entries ≤ d, entry sum n − d², summed over
d). Checked against N_d(r, n) − N_d(r + 2, n) for n ≤ 23 (`tab.py`), and the balance
n_ℓ = n_{m−ℓ} for the tableau symbols for n ≤ 44 (mod 5) and n ≤ 40 (mod 7) (`classcheck.py`;
for example n = 40, mod 7: 542/542, 567/567, 582/582). Example, n = 12, ranks 0 and 7 against 5:

| rank 0 or 7 (type 1) | rank 5 (type 6) |
|---|---|
| (4,3,3,2): d = 3, top [1], bottom [2] | (8,2,2): d = 2, top [1,1,1,1,1,1], bottom [2] |
| (9,3): d = 2, top [1,1,1,1,1,1,2] | (7,5): d = 2, top [1,1,2,2,2] |

So the stack-partner problem is a concrete question about these tableau symbols: a size-preserving
bijection between those of rank ≡ ℓ − 1 and those of rank ≡ −ℓ − 1 (mod m). A partner map must
change the rank by Δ ≡ −2ℓ (mod m): for mod 7, Δ ≡ 5 for ℓ = 1, Δ ≡ 3 for ℓ = 2, Δ ≡ 1 for ℓ = 3.

**2. The per-Durfee imbalance is intrinsic and moves both ways.** For each Durfee size d, the
imbalance D_d = n_ℓ^{(d)} − n_{m−ℓ}^{(d)} is determined by Σ ζ^rank over the partitions of Durfee
size d, so every construction must transport exactly this much between Durfee sizes. For
mod 7, ℓ = 1, by k (n = 7k + 5):

| d | D_d for k = 0, 1, 2, … |
|---|---|
| 1 | 0, 0, 0, … (the hooks are balanced) |
| 2 | 0, −1, 0, −1, 0, −1, … |
| 3 | 0, 1, −1, 1, 0, 0 (period 6) |
| 4 | 0, 0, 1, 0, −1, 2, 1, −1, 1, 2, 0, 1, 1, 1, 2, 1 |
| 5 | 0, 0, 0, 0, 1, −2, −3, 3, 2, −4, −3, 1, 2, −1, −4, −2 |
| 6 | 0, 0, 0, 0, 0, 1, 2, −3, −6, 2, 9, 2, −9, −8, 4, 10 |
| 7 | 0, 0, 0, 0, 0, 0, 0, 1, 4, −1, −10, −9, 9, 20, 5, −18 |

The partial sums S_d (the imbalance carried from Durfee sizes ≤ d to larger ones) are
−x/(1−x²) for d = 2 and −x²/(1−x³) for d = 3 (single atoms, like the mod 5 carries of §11), but
from d = 4 on their numerators over (x^{⌊d/2⌋+1}; x)_{⌈d/2⌉} have mixed signs and growing
coefficients (d = 7: 13 terms, coefficients up to 13). So a natural partner map cannot send
stacks between Durfee sizes in one direction only, and cannot preserve Durfee size.

**3. Simple candidate maps fail early (smallest counterexamples).**

* Keep the Durfee size: fails at n = 5 (mod 7) and n = 4 (mod 5).
* Fixed rank shift r ↦ r + (m − 2ℓ) or r ↦ r − 2ℓ, level by level: fails at n = 12 (mod 7):
  one tableau symbol of rank 7 but none of rank 12; none of rank −2.
* Keep the number of legs, the leg sum, the largest top entry, or d minus the largest entry:
  none of these refines the balance (`refine.py`; first failures at n = 12 or earlier for mod 7,
  n = 14 or earlier for mod 5).
* Local size-preserving moves with the right rank change (Δ = +1 for ℓ = 3): splitting an even arm
  column 2h into two columns h fails for (6,2,2,2) (no even arm); merging two leg rows h into one
  row 2h fails there too (2h exceeds the Durfee size), so the Durfee square must change.

**4. On the ray-lifting lemma.** It is correct as stated (injective lift, common size increment,
ranks preserved mod m) and is what `famS0`–`famS7` use. In the tableau picture the lift "t₃ + 1"
adds seven top entries equal to 4 (rank + 7), which keeps a tableau symbol a tableau symbol. Part
size 4 stops being a free direction at Durfee size 8 in the starPerm residual, but in the tableau
picture adding seven equal top entries h ≤ d is always possible; whether a partner map can be
chosen to commute with all such lifts is open.

**Where this leaves the target.** The problem is now: a natural, size-preserving bijection on
tableau Durfee symbols changing the rank by Δ ≡ −2ℓ (mod m), necessarily changing the Durfee
square, with no assumption of equidistribution. The data above (per-Durfee imbalances, failing
statistics) are the constraints any candidate has to meet.

## 31. The stack reduction, proved in Lean; refinement and matching experiments

**Theorem (`OPAC001/StackReduction.lean`, `stackRP_total`).** For odd m and every n: let a
*highest-weight* partition be one with no complete block whose leftover-box string position is
at the top (`IsHW`: E = 0), with *type* `ty` = string length mod m. Suppose `τ` is an involution
on the highest-weight partitions of nonzero type sending type ℓ to type m − ℓ (`Partner m n`).
Then the block rule, the crystal rule, and one m-cycle through each pair of tails h, τ h form a
rank-raising permutation of order m that moves **every** partition of n
(`equidistributed_of_partner`: so the rank classes are equal). The m-cycle through a pair is
explicit: index the m points by s = 0, …, m − 1 (the first ty(h) points down the tail of h, then
the tail of τ h), so that the rank class of point s is ty(h) − 1 − 2s; the rule sends s to
s + (m − 1)/2 mod m. Only the standard axioms are used.

So OPAC-001 for a given n is now exactly the construction of `τ`: an explicit pairing of
highest-weight partitions of complementary types. The theorem does not assume the theorem of
Atkin and Swinnerton-Dyer (τ is a hypothesis), which addresses the circularity concern of
round 53. (The box version is used here: after the block rule the strings are those of the
leftover box, with remainders r_j ≤ m − 2 and free block counts t_j; §30's tableau picture is the
same with no block rule.)

**No standard statistic refines the balance (`refine_stats*.py`).** Within the fibres of the
crank, crank mod m, the m-core, its size, the m-quotient sizes, the number of parts or the largest
part mod m, the number of distinct parts, the BG-rank, the Andrews–Stanley statistic
O(λ) − O(λ′) mod 4, 2-, 3-, 4-cores, Durfee size parity, …, the rank classes are already
unequal at n = 4 or 9 (mod 5) and n = 5 or 12 (mod 7). (Parity of the number of odd parts is
constant on each n, so it is no refinement.)

**Minimum-cost matchings are local (`mincost.py`, `movetypes.py`).** Matching complementary
tableau symbols of the same n so as to move as few cells as possible: for mod 5 types 2 ↔ 3 at
n = 29, 75 of 115 pairs differ by moving one cell and 20 by two; for types 1 ↔ 4, 98 of 112 pairs
by two cells. The commonest moves are "split an arm column of height 2 into two of height 1"
(rank + 1), "shorten a leg of length 3 by one and add an arm of height 1" (rank + 1), and "add two
arms of height 1, remove a leg of length 2" (rank + 3). This suggests that a natural τ may be
built from a few local moves, with a rule for the cases where they do not apply (some pairs must
move the rank down by m − 1 or change the Durfee square); no such rule has been found yet.

## 32. The stack reduction is exact (Lean); runs of consecutive ranks

**Lean (`StackCount.lean`).** For odd m, every n and every class x (mod m),

  N(x + 1, m, n) + h(x) = N(x − 1, m, n) + h(−x)   (`hw_balance`),

where h(c) is the number of highest-weight partitions of n whose type is ≡ c (mod m). Proof: the
block and crystal rules move what they move in rank-raising m-cycles, so they add equally to
every class (`notLeft_shift`); the leftover partitions are exactly the tails `tailP h s`,
s < ty h (`left_count`); and one tail of type ℓ adds [x ≡ −ℓ] − [x ≡ ℓ] to N(x + 1) − N(x − 1)
(`tail_shift`). Consequences:

* `equidistributed_iff_hw`: the rank classes of n are equal ⇔ h(c) = h(−c) for every c.
* `nonempty_partner_iff`: partner data for n exists ⇔ the rank classes of n are equal. (The
  backward direction chooses τ with `Fintype.equivOfCardEq`; it is an existence statement, not a
  solution.)

So the stack reduction of §31 loses nothing: an explicit τ is exactly an explicit form of the
Atkin–Swinnerton-Dyer equalities at the level of highest-weight partitions, and
h(ℓ) − h(m − ℓ) = N(ℓ − 1, m, n) − N(ℓ + 1, m, n) for every n. Generating function (from Dyson's
formula for N(r, n) and h_L = N(L − 1) − N(L + 1)): the highest-weight partitions with string
length L ≥ 1 have generating function (1/(q)∞) Σ_{k≥1} (−1)^{k−1} q^{k(3k−1)/2 + k(L−1)} (1 − q^k)(1 − q^{2k})
(no block rule).

**Runs of consecutive ranks — a rediscovery of Stanton's conjecture (`runs/psi.py`, `ext.py`,
`top.py`, `tail.py`, `mono.py`).** For n ≡ 4 (mod 5) and n ≡ 5 (mod 7) the rank character
Σ_r N(r, n) z^r is divisible by z^{−(m−1)/2}(1 + z + … + z^{m−1}); I computed the quotient for
m = 5, n ≤ 104 and m = 7, n ≤ 103 and found all coefficients ≥ 0 except −1 at the two extreme
places (rank n − 1 has a partition but rank n − 2 has none). **This is known.** It is Stanton's
Conjecture 3.2 (D. Stanton, *Some problems*, 2019, §3): with the modified rank (the partition
(n) moved to rank n − 2 and (1ⁿ) to rank 2 − n) the quotients by 1 + z + … + z^4 and
1 + z + … + z^6 are Laurent polynomials with non-negative coefficients. It was proved
analytically by K. Bringmann, S. H. Man and L. Rolen (*Unimodality of ranks and a proof of
Stanton's conjecture*, arXiv:2209.12239), via the unimodality N(m, n) ≥ N(m + 1, n) for n ≥ 39 and
0 ≤ m ≤ n − 3 (our `mono.py` sees exactly this). The project already uses Stanton's modified
rank and strings (§4). Their Question 1 — what the positive coefficients mean combinatorially,
and what they suggest about bijections — is open, and a natural model for them would solve
OPAC-001. As before, the positivity is not the hard part: the content of the equidistribution is
that the runs close up symmetrically in the middle, the same obstruction as h(c) = h(−c).

## 33. A short route to Dyson's mod 5 conjecture from two Hecke–Rogers identities

Garvan (*A new approach to the Dyson rank conjectures*, arXiv:2012.06676) proves four
two-variable Hecke–Rogers identities and derives the mod 5 conjecture from three of them by
solving three linear equations with theta-quotient identities; his method does not reach mod 7.
His Problem 2 asks for simple and combinatorial proofs of the identities. Here is a shorter
derivation that uses only two of them and no theta-quotient algebra.

Notation: j(x; q) = (x)∞(q/x)∞(q)∞, J_{b,a} = j(q^a; q^b), ζ = e^{2πi/5}, R(z; q) = Σ N(m, n) z^m q^n.

* (2.18) (zq)∞(z⁻¹q)∞(q)∞ R(z; q) = H₁₈(z; q) = ½ Σ_{n≥0} [ Σ_{j=0}^{⌊n/2⌋} (−1)^{n+j}(z^{n−3j} + z^{3j−n}) q^{E_A(n,j)}
  + Σ_{j=1}^{⌊n/2⌋} (−1)^{n+j}(z^{n−3j+1} + z^{3j−n−1}) q^{E_B(n,j)} ],
  E_A = (n² − 3j² + n − j)/2, E_B = (n² − 3j² + n + j)/2.
* (2.20) (1 + z)(z²q)∞(z⁻²q)∞(q)∞ R(z; q) = H₂₀(z; q) = Σ_{n≥0} Σ_{|j|≤⌊n/2⌋} (−1)^{n+j}(z^{n+1} + z^{−n}) q^{E_A(n,j)}.
* (Lemma 3.1, from the triple product) (ζq)∞(ζ⁻¹q)∞(q)∞ = J_{25,10} + q(ζ² + ζ³) J_{25,5}, and,
  replacing ζ by ζ², (ζ²q)∞(ζ⁻²q)∞(q)∞ = J_{25,10} + q(ζ + ζ⁴) J_{25,5}.

**Elimination.** At z = ζ, (1 + ζ)·(2.18) − (2.20) gives

  (1 + ζ) H₁₈(ζ; q) − H₂₀(ζ; q) = (1 + ζ)(ζ² + ζ³ − ζ − ζ⁴) · q J_{25,5} · R(ζ; q).

J_{25,5} is a power series in q⁵ with constant term 1, and (1 + ζ)(ζ² + ζ³ − ζ − ζ⁴) ≠ 0. Writing
R(ζ; q) = Σ_{i<5} q^i R_i(q⁵), the exponents ≡ 0 (mod 5) on the right are q⁵ J_{25,5} R₄(q⁵). So

  **R₄ = 0 (Dyson's mod 5 conjecture) ⇔ the exponent-≡ 0 (mod 5) part of (1 + ζ)H₁₈ − H₂₀ vanishes.**

**The vanishing is term by term (`runs/terms.py`, `runs/orbit.py`).** Group the terms of
(1 + ζ)H₁₈ − H₂₀ by lattice point:

* A-points (n, j), 0 ≤ j ≤ ⌊n/2⌋: the first sum of H₁₈ and the j ≥ 0 part of H₂₀, both with
  exponent E_A. The map ψ(n, j) = (2n − 3j, n − 2j) is an involution of this region that
  preserves E_A (it swaps the edges j = 0 and j = n/2; its fixed points are (3j, j)).
* B-points (n, j), 1 ≤ j ≤ ⌊n/2⌋: the second sum of H₁₈ and the terms j′ = −j of H₂₀, both with
  exponent E_B. The map φ(n, j) = (2n − 3j + 1, n − 2j + 1) is an involution of this region that
  preserves E_B (fixed points (3j − 1, j)).

If E ≡ 0 (mod 5) then (n, j) mod 5 is one of (0,0), (4,0), (0,3), (4,3), (1,4), (3,4) for A-points
and (0,0), (4,0), (0,2), (4,2), (1,1), (3,1) for B-points. In each case the orbit's contribution
— the multiset of exponents of ζ in (1 + ζ)(ζ^a + ζ^{−a}) against ζ^{n+1} + ζ^{−n} + ζ^{n′+1} + ζ^{−n′}
(a = n − 3j, resp. n − 3j + 1; n′ the first coordinate of the image) — cancels exactly, already
in ℤ[z]/(z⁵ − 1); fixed points cancel on their own. Checked by hand for the twelve cases and by
computer for all 19,200 orbits with n < 400; at exponents not divisible by 5 the orbits do not
cancel. Both identities (2.18) and (2.20) were checked numerically to q¹¹⁹ (`runs/hr.py`).

So Dyson's mod 5 conjecture follows from (2.18), (2.20), the triple product and two explicit
lattice involutions. I have not found this route in the literature (Garvan uses (2.19) and
theta-quotient identities as well). **The cancellation is proved in Lean** for every exponent
e ≡ 0 (mod 5): `OPAC001/HeckeOrbit.lean`, `hecke_orbit_cancel`, states that the coefficient of qᵉ
in (1 + z)·2H₁₈ − 2H₂₀ is zero in ℤ[z]/(z⁵ − 1), with H₁₈, H₂₀ written exactly as Garvan's double
sums; the proof is `Finset.sum_involution` for ψ and φ plus a kernel check of the residues mod 10
(standard axioms only). The identities (2.18) and (2.20) themselves are not formalised.

For OPAC-001 this isolates the combinatorial gap exactly: **bijective proofs of (2.18) and
(2.20)** (Garvan's Problem 2). The triple product has Sylvester's bijective proof and the
involutions are already explicit, so with those two identities the involution principle would
assemble an explicit (though not yet natural) rank bijection for 5k + 4. Two remarks towards that:

* From the Durfee form of R, (zq)∞(z⁻¹q)∞ R(z; q) = Σ_d q^{d²} (zq^{d+1})∞ (z⁻¹q^{d+1})∞, so (2.18)
  says Σ_d q^{d²}(zq^{d+1})∞(z⁻¹q^{d+1})∞(q)∞ = H₁₈ — an identity between signed families of
  distinct-part partitions, a natural target for a sign-reversing involution.
* (2.18) has a short elementary proof (`runs/closed.py` checks the formula). With
  A(z) = Σ_n (−1)^n q^{n(3n+1)/2}/(1 − zq^n), the Lambert form of the rank gives
  F_k := (1 + … + z^{k−1})(z^k q)∞(z^{−k}q)∞(q)∞ R(z; q) = j(z^k; q) A(z)/(q)∞. For k = 1, writing
  z^m/(1 − zq^n) = q^{−mn}(1/(1 − zq^n) − (1 + zq^n + … + (zq^n)^{m−1})), the 1/(1 − zq^n) parts die
  because j(q^{−n}; q) = 0, and summing over n with the triple product
  (Σ_n (−1)^n q^{3n(n−1)/2} x^n = j(x; q³), j(q^a; q³) = ±q^c (q)∞ or 0) gives
  [z^i] F₁ = −Σ_{m > i} (−1)^m q^{m(m−1)/2} J(2 + i − m) for i ≥ 0, where J(3l + r) =
  (−1)^l q^{−rl − 3l(l−1)/2} for r = 1, 2 and J(3l) = 0. Every step is the Lambert form of R
  (Dyson's formula for N(m, n), which has a bijective proof via Dyson's map), the triple product,
  a geometric sum or a sign-reversing involution (j(q^N; q) = 0 is m ↦ 2N + 1 − m). So (2.18) is
  within reach of the involution principle. For k ≥ 2 the same rearrangement is not valid (the
  quadratic form m²/2 − kmn + 3n²/2 is indefinite), and (2.20) needs a different argument.

## 34. Towards mod 7: a third Hecke-type identity and the elimination

**A conjectured identity for k = 3 (`runs/k3t.py`, `runs/h3.py`).** Numerically F₃ =
(1 + z + z²)(z³q)∞(z⁻³q)∞(q)∞ R(z; q) has all coefficients in {0, ±1} (F₄ does not: coefficients up
to 5). Its closed form, checked for every coefficient up to q⁷⁵, is symmetric about z¹: the
coefficient of z^{1+t} and of z^{1−t} (t ≥ 0; for t = 0 only z¹) is (−1)^{⌊t/3⌋} q^{(t²−1)/12} times

* t = 3s: Σ_{v ∈ ℤ + 1/6 + s/2} q^{3v²} (a full theta series);
* t = 3s + 1: Σ_{0 < w ≤ s/2, w ≡ s/2 (mod 1)} q^{−w²} + Σ_{y ≥ 0, y ≡ s/2 (mod 1)} q^{3y²};
* t = 3s + 2: Σ_{0 < w ≤ (s−1)/2, w ≡ (s−1)/2 (mod 1)} q^{−w²} − Σ_{x > 0, x ≡ (s−1)/2 (mod 1)} q^{3x²}.

So H₃ is an indefinite (cone) sum with form (t² − 1)/12 − w² plus positive-definite pieces. I have
not found it in the literature and have not proved it.

**The elimination.** With ζ = e^{2πi/7}, the triple product gives
j(ζ^k; q) = S₀(1 − ζ^k) + S₂(ζ^{2k} − ζ^{−k}) + S₃(ζ^{3k} − ζ^{−2k}), where S_a = Σ_{n ≡ a (7)} (−1)^n q^{n(n−1)/2}
(S₁ = −S₀, S₆ = −S₂, S₅ = −S₃, S₄ = 0), with exponents ≡ 0, 1, 3 (mod 7). Since F_k(ζ)(1 − ζ) =
j(ζ^k; q) R(ζ; q), the combination with α₁ = −ζ⁴ − ζ⁵, α₂ = ζ³ + ζ⁴ + ζ⁵, α₃ = 1 gives
Σ α_k (1 − ζ) H_k(ζ) = (const) · S₃ · R(ζ; q), so **Dyson's mod 7 conjecture is equivalent to the
vanishing of the exponent-≡ 1 (mod 7) part of (ζ⁴ + ζ⁵)H₁₈ − (ζ³ + ζ⁴ + ζ⁵)H₂₀ − H₃** (given the
conjectured H₃). Checked to q⁹⁰ (`runs/mod7.py`; the other two choices of kept class work too).
This supplies the extra equation that Garvan's method lacked for mod 7 (his Problem 1). Unlike
mod 5, the cancellation is **not** term by term within one lattice: the three residue parts are
not proportional, they span a two-dimensional space and satisfy exactly this one relation. A
proof would need closed forms for each residue part (theta-function work), or a correspondence
between the lattice points of H₃ and those of H₁₈, H₂₀.

## 35. An elementary proof of Dyson's mod 5 conjecture (functional equations)

Garvan's Problem 2 asks for simple proofs of his Hecke–Rogers identities, which "would lead to a
truly elementary proof" of the rank conjectures. For mod 5 this can now be done: (2.18) and (2.20)
follow from one functional equation, by term-by-term lattice checks, and §33 does the rest.
Checks: `runs/feq12.py`, `runs/fe_maps.py` (and `runs/hr.py` for the identities themselves).

**Step 1 (classical).** R(z; q) = (1 − z) A(z)/(q)∞ with A(z) = Σ_{n∈ℤ} (−1)^n q^{n(3n+1)/2}/(1 − zq^n)
(the Lambert form of the rank generating function; Dyson gave a combinatorial argument for the
equivalent formula for N(m, n)).

**Step 2. A(zq) = −q z³ A(z) + (q)∞ (1 − q z²).** Shift n ↦ n − 1 in A(zq) to get
−q Σ (−1)^n q^{n(3n+1)/2} q^{−3n}/(1 − zq^n), and write q^{−3n} = z³ (zq^n)^{−3} with
x^{−3}/(1 − x) = 1/(1 − x) + x^{−3} + x^{−2} + x^{−1}. The three extra sums are
Σ (−1)^n q^{n(3n+1)/2 − an}: (q)∞ for a = 1 (Euler), 0 for a = 2 (n ↦ 1 − n) and −q^{−1}(q)∞ for a = 3
(triple product).

**Step 3. Functional equations.** F_k := (1 + z + … + z^{k−1})(z^k q)∞(z^{−k} q)∞(q)∞ R(z; q) = j(z^k; q) A(z)/(q)∞
is holomorphic on ℂ* (the zeros of j(z^k; q) cancel the poles of A), and with
j(xq^k; q) = (−1)^k x^{−k} q^{−k(k−1)/2} j(x; q):

  F_k(zq) = (−1)^{k+1} z^{3−k²} q^{1−k(k−1)/2} F_k(z) + (−1)^k z^{−k²} q^{−k(k−1)/2} (1 − q z²) j(z^k; q).

**Step 4. (2.18).** For k = 1 the homogeneous equation Y(zq) = q z² Y(z) says y_i = q^{1−i} y_{i−2} for
the z-coefficients, so y_{2s+ε} = q^{−s²−εs} y_ε; since the coefficients are power series in q this
forces Y = 0. So F₁ is the unique solution, and it suffices that H₁₈ satisfies FE₁. It does, term by
term: in 2H₁₈ the monomials z^{n−3j} and z^{n−3j+1} at (n, j) match those at (n + 1, j + 1), and
z^{3j−n}, z^{3j−n−1} those at (n − 1, j − 1) (signs and exponents agree identically). What is left
lies on the edges j = 0, j = n/2 (A) and j = 1, j = n/2 (B); summing them gives
2 Σ_{u≥0} (−1)^u z^{−u} q^{u(u−1)/2} − 2 Σ_{u≥0} (−1)^u z^{u+2} q^{u(u+1)/2+1}
+ 2 Σ_{u≥1} (−1)^u z^{1−u} q^{u(u+1)/2+1} + 2 Σ_{n≥2} (−1)^n z^n q^{n(n+1)/2}, which is exactly
−2 z^{−1}(1 − q z²) j(z; q).

**Step 5. (2.20).** For k = 2 the homogeneous equation Y(zq) = −z^{−1} Y(z) gives y_{i+1} = −q^i y_i,
so Y = c · j(z; q). H₂₀ satisfies FE₂ term by term: z^{n+1} at (n, j) matches z^{n+2} at (n + 1, j),
and z^{−n} at (n, j) matches z^{1−n} at (n − 1, j); the unmatched terms on the edges |j| = n/2 sum to
Σ_{w∈ℤ} (−1)^w z^{2w} (q^{w(w+3)/2} + q^{w(w+1)/2}) = z^{−4} q^{−1} (1 − q z²) j(z²; q). So
F₂ − H₂₀ = c · j(z; q). At z = −1: F₂(−1) = 0 (factor 1 + z), H₂₀(−1) = 0 term by term
((−1)^{n+1} + (−1)^{−n} = 0), and j(−1; q) = Σ q^{i(i−1)/2} ≠ 0, so c = 0. (H₂₀ also vanishes at ±q^{1/2},
by pairing (n, j) with (n + 1, j).) This is purely formal.

**Step 6.** Lemma 3.1 (triple product) and §33: (1 + ζ)H₁₈ − H₂₀ = (1 + ζ)(ζ² + ζ³ − ζ − ζ⁴) q J₂₅,₅ R(ζ; q),
and the exponent-≡ 0 (mod 5) part of the left side vanishes term by term (`hecke_orbit_cancel`,
proved in Lean). Hence R₄ = 0, i.e. N(0, 5, 5n + 4) = … = N(4, 5, 5n + 4).

**Formalised (`OPAC001/HeckeFE.lean`, standard axioms only).** With Garvan's double sums written
exactly as in his paper (coefficients `K` of 2H₁₈ and `L` of H₂₀):

* `fe1_K`: K satisfies (FE₁) coefficientwise, K i (E − i) = K (i − 2) (E − 1) − 2·inh1 i E, where
  inh1 is the coefficient of z^i q^E in z⁻¹(1 − qz²) j(z; q) (four monomial types, translations
  (n, j) ↦ (n ± 1, j ± 1), explicit boundary points);
* `fe2_L`: L satisfies (FE₂), L i (E − i) = −L (i + 1) E + inh2 i E; `alt_L`: H₂₀(−1) = 0;
* `eq_H18_of_fe1`: every family of power series in q satisfying (FE₁) equals H₁₈ (uniqueness);
* `eq_H20_of_fe2`: every family of power series satisfying (FE₂) and vanishing at z = −1 equals H₂₀.

So (2.18) and (2.20) are proved in Lean *from* (FE₁), (FE₂) and F₂(−1) = 0. Not formalised: the
Lambert form of R (Step 1) and the derivation of (FE_k) for F_k (Steps 2–3). The algebra of
Step 6 linking `hecke_orbit_cancel` to the rank counts is now formalised (§36), and Lemma 3.1 is
not needed there.

So the whole mod 5 proof is: the Lambert form of R, the triple product, Euler's pentagonal theorem,
partial fractions, and explicit lattice matchings (translations, two involutions, boundary sums).
Garvan's proofs of (2.18) and (2.20) use Bailey pairs and Hickerson–Mortenson's Appell–Lerch
machinery; I have not seen this functional-equation route in the literature. It is still not a
bijection (it divides by J₂₅,₅ and works in ℤ[ζ]), but every step is an explicit identity between
signed sets, so it is the natural skeleton for an involution-principle bijection.

**Mod 7 status in the same language.** The conjectured H₃ (§34) satisfies FE₃ (checked for |i| ≤ 30
to q⁵⁰; for t ≥ 6 the three families shift s ↦ s − 2 and the one boundary term is exactly the
inhomogeneous term, q^{s(s+1)/2} resp. q^{s(s+3)/2}). The homogeneous space for k = 3 is 6-dimensional
(y_i = q^{i−4} y_{i−6}); a nonzero element has 6 zeros in a fundamental annulus, while F₃ vanishes at
ω, ω², ω^a q^{1/3}, ω^a q^{2/3} (8 points). So H₃ = F₃ follows from H₃(ω) = 0 and H₃(ω^a q^{1/3}) = 0
(the others follow by the symmetry H₃(z) = z² H₃(1/z) and FE₃). These four hold numerically to q⁵⁰
(`runs/feq.py`) but are **not** term by term: at each point the cone part is minus the definite
part (`runs/zeros2.py`). Proving them, and the mod 7 residue vanishing of §34, remain open.

## 36. Dyson mod 5 in Lean from the two functional equations

**Formalised (`OPAC001/DysonFive.lean`, standard axioms only).** With G(c, e) = #{partitions of e
with rank ≤ c}, T(m) = m(m − 1)/2 and

  F_k(i, e) = Σ_m (−1)^m G(i − km, e − T(m))

(the coefficient of z^i q^e in j(z^k; q) R(z; q)/(1 − z), which by the triple product is
F₁ = (zq)∞(z⁻¹q)∞(q)∞R and F₂ = (1 + z)(z²q)∞(z⁻²q)∞(q)∞R), Lean now proves:

* `dysonRank5_of_garvan`: if 2F₁ = K and F₂ = L (Garvan's (2.18), (2.20), with K, L his double
  sums as in §35), then `DysonRank5`, the project's statement N(a, 5, 5k + 4) = N(b, 5, 5k + 4);
* `dysonRank5_of_fe`: if F₁ satisfies (FE₁) and F₂ satisfies (FE₂) coefficientwise (the exact
  forms in `HeckeFE`), then `DysonRank5`. F₂(−1) = 0 and the vanishing in negative q-degree are
  proved from the definition of F_k (`alt_Fk2`, `Fk_neg`), so these two equations are the only
  hypotheses.

The proof steps, all elementary:

1. (1 − z)F_k = j(z^k)R term by term (`Fk_sub`).
2. Residue sums mod 5 over a window: Σ_{i ≡ r} N(i − a, n) = N(r − a, 5, n) (`red_Nr'`). Garvan's
   double sums reduce to `HeckeOrbit.c18`, `c20` (`red_K`, `red_L`), so `hecke_orbit_cancel` gives,
   for 5 | e, Σ_m (−1)^m [N(r − m) + N(r − 1 − m) − N(r − 2m)](e − T(m)) = 0 (`garvan_red`, `star`).
3. Pairing m ↔ 1 − m (sign flips, T fixed) collapses this to
   Σ_{m ≡ 2 (5)} (−1)^m Φ(e − T(m), r) = 0 with Φ(n, ·) = (z² + 2z³ − 2z⁴ − 1)·N(·, 5, n)
   (`pair_pt`, `sum_pair`, `H_of_star`).
4. For m ≡ 2 (mod 5), m ≠ 2: T(m) ≥ 6 and T(m) ≡ 1 (mod 5) (`T_mod`). Strong induction on k from
   e = 5k + 5 gives Φ(5k + 4, ·) = 0 (`phi_zero`).
5. (z² + 2z³ − 2z⁴ − 1)X = 0 in ℤ[z]/(z⁵ − 1) forces X constant: five linear equations, `omega`
   (`const_of_phi`). (Independently, P = −(z − 1)²(2z² + 2z + 1) and
   (1 + 6z − 14z² + 16z³ − 4z⁴)(2z² + 2z + 1) = 25 + (24 − 8z)(z⁵ − 1).)

**Check that the hypotheses are not vacuous.** (FE₁) and (FE₂) for F_k exactly as defined in Lean
(same window, same integer division) hold in all 2,590 tested cases (E ≤ 29, |i| ≤ 45, q-degrees
≤ 40). They are true in general: they follow from the Lambert form of R and the triple product
(§35, Steps 1–3).

**Status.** This is a machine-checked derivation of Dyson's mod 5 equidistribution from two
classical functional equations that are not themselves formalised. It is analytic in spirit (it
works in ℤ[z]/(z⁵ − 1) and uses induction on k), not a natural bijection, so it does **not** solve
OPAC-001. Mod 7 is not covered (§34–35). OPAC-001 remains OPEN.

## 37. Dyson mod 5 is proved in Lean (unconditional)

`OPAC001/DysonMap.lean` (standard axioms only) removes the two hypotheses of §36.

* `dyson_card`: for N + m + 1 = n, #{σ ⊢ N : rank σ ≤ m + 2} = #{π ⊢ n : rank π ≥ m}. The bijection
  is Dyson's map: delete the first column of σ (ℓ parts) and insert a new largest part ℓ + m + 1
  (nothing if it is 0). The inverse removes the largest part L, adds 1 to the other parts and pads
  with ones to N.
* `dyson_G`: the same identity as G(c, E − c) + G(c − 3, E − 1) = p(E − 1) + [c = 0, E = 0] − [c = 2, E = 1]
  for all integers c, E, which is the coefficient form of the functional equation of R(z; q)/(1 − z).
* `fe_gen`: convolving with j(z^k; q) (shift m ↦ m + k, T(m + k) = T(m) + T(k) + mk) gives, for every k,
  F_k(i, E − i) = −(−1)^k F_k(i − 3 + k², E − 1 + T(k)) + boundary terms; the p-terms cancel by
  m ↔ 1 − m.
* `fe1_Fk`, `fe2_Fk`: the cases k = 1, 2, with the boundary terms evaluated to `inh1`, `inh2`.
* `dysonRank5 : DysonRank5`, from `dysonRank5_of_fe`.

So Dyson's mod 5 conjecture (Atkin–Swinnerton-Dyer) is now machine-checked from the definition of
rank. The proof is: Dyson's map, a convolution, Garvan's double sums (§35 lattice translations and
uniqueness), the orbit cancellation (§33), the pairing and induction of §36, and a 5 × 5 linear
system. It is not a natural bijection between rank classes, so OPAC-001 remains OPEN, and the mod 7
statement is not proved.

## 38. The one non-bijective step, and why it is forced

Every step of the §33–37 proof is a signed-set identity (Dyson's map, lattice translations, the
involutions ψ, φ, the pairing m ↔ 1 − m, recursion on k), except the last: from
P·X = 0 (P = z² + 2z³ − 2z⁴ − 1, X the rank counts of 5k + 4 in ℤ[z]/(z⁵ − 1)) to (1 − z)X = 0.
That step cancels a factor 5: `HeckeObstruction.five_mul` gives (−z + 2z² − z³)P = 5(1 − z), and
`not_dvd` shows 1 − z ∉ (P).

Recombining the families does not help. In exponents ≡ 0 (mod 5), j(z^k; q) contributes
u_k = 1 − z^k on the n ≡ 0 counts and v_k = z^{2k} − z^{4k} on the n ≡ 4 counts. For every
choice of α_k with Σ α_k u_k = 0, Lean proves Σ α_k v_k = (z³α₃ − α₂)P (`coeff_mem`). The reason is
that (ζ^k q)∞(ζ^{−k} q)∞ depends only on k up to sign, so the two dissections differ by √5.

So an involution-principle bijection from this proof needs one bijective division by 5. Such
divisions exist (Feldman–Propp; Schwartz's Pan Galactic Division), so an **explicit but unnatural**
mod 5 bijection can be built this way. A **natural** bijection needs an identity in which the
n ≡ 4 counts appear with coefficient 1 − z, which no Hecke–Rogers family at ζ₅ provides.

## Suggested next steps

1. Prove the core identity of section 6 bijectively. This is the whole remaining gap.
2. Combine the Durfee block rule (section 5) with a natural matching of its leftovers. The leftovers are a vanishing fraction, and section 5 describes their structure exactly.
3. Find a canonical rule for single-cell strings (section 4). Promising handles: A-moves from the highest removable row, the near-canonical choice of B-moves, conjugation symmetry, and agreement with the hook-block rule of section 2. Then look for a pattern that is stable across n.
4. Study the leftover set from section 2 recursively. Check whether it is in bijection with a known family, such as one defined by a smaller instance.
5. If a candidate rule appears, test it far beyond n = 40 before attempting any Lean proof. A Lean proof for all n would then need its own combinatorial argument. The project proves Dyson mod 5 (§37) but not mod 7.
6. Done (§37): mod 5 is proved in Lean. Each step (Dyson's map, lattice translations, the involutions ψ, φ, the pairing m ↔ 1 − m) is a signed-set identity; composing them with the involution principle would give an explicit, though not natural, mod 5 bijection.
