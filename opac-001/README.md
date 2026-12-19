# OPAC-001 · Ranks and cranks: the missing bijections

**Status: open.** This repository does **not** solve OPAC-001. It contains:

- a Lean 4 formal statement of the problem;
- kernel-checked small cases;
- one theorem, valid for all sizes, about how "local" a solution must be;
- a computer-verified conjecture (single-cell strings), which I could not find in the literature, that would give a local, dihedral answer if a natural rule for it were found;
- an explicit natural rule (Durfee blocks) that cycles most partitions, **proved in Lean for every n**, with the leftovers described exactly;
- a second explicit rule (crystal strings) on the block rule's leftovers, also **proved in Lean for every n**;
- a third explicit rule (Glaisher groups: two parts i ↔ one part 2i, and three parts i ↔ one part 3i) across families, **proved in Lean for every n** (mod 5 and mod 7 tables checked by the kernel);
- a stronger form of it (string pairing across Glaisher groups, followed by a reordered crystal rule), also **proved in Lean for every n**: it leaves 0.23% of the partitions of 44 unmatched (mod 5) and 2.6% of 33 (mod 7);
- the first explicit cycles **between Durfee sizes** (the top hooks and their partners), **proved in Lean for every n = 5k + 4 and every n = 7k + 5** and combined with the rules above;
- a growing family of **carry cycles** for mod 5 (Durfee size 3 to 4 or 5, about k/6 cycles for n = 5k + 4), **proved in Lean for every n = 5k + 4** and combined with all of the above, plus a second family (Durfee size 5 to 6, for n = 44 + 30t), also proved in Lean;
- for mod 5, a much larger rule from a separate session (boundary splitting, merged as pull request #1), now completed through Durfee size 8: an inert-multiplicity lemma, the exact criterion for being left alone by `starPerm`, 16,682 same-size cycles (Durfee sizes 3–8) and 61 cross-size families, combined into one rule `casAll8`, **proved in Lean for every n = 5k + 4**. By computer check, `casAll8` matches **every** partition of every n = 5k + 4 up to 79 (p(79) ≈ 3.6 million), so for these sizes it is a complete explicit rank bijection; the first partitions it leaves are at n = 84;
- for mod 7, three carry families across Durfee sizes 2 and 3 (one cycle for every odd k, two for every even k ≥ 4), **proved in Lean for every n = 7k + 5** and combined with `starPerm` and the top cycle;
- for mod 7, the region method of pull request #1: the exact criterion for being left alone by `starPerm7`, whole-region invariance, and 5,761 same-size cycles of regions (Durfee size ≤ 5), combined with the top cycle and family M1 into one rule `full7S`, **proved in Lean for every n = 7k + 5**. It matches every partition of 12 and leaves 7 of 19, 7 of 26, 21 of 33 and 49 of 40; from n = 47 on most of what is left has Durfee size 6 or more;
- for mod 7, the cross-size framework of pull request #1 ported to m = 7, with six families (the boundary-splitting cascade at Durfee sizes 2–5), combined into one rule `casc7`, **proved in Lean for every n = 7k + 5**. `casc7` matches **every** partition of 5, 12, 19, 26 and 33 (now **proved in Lean**, `casc7_total`), so for these sizes it is a complete explicit rank bijection; from n = 40 on the partitions left are mostly Durfee size 6 or more;
- a research log.

## The problem

[Dennis Stanton's OPAC-001](https://realopacblog.wordpress.com/2019/09/02/rankcrank/) asks for an explicit bijection on the partitions of 5k + 4 that cycles them through the five rank classes modulo 5. It asks for the same with 7k + 5 and modulo 7. Dyson's rank is the largest part minus the number of parts.

Atkin and Swinnerton-Dyer proved in 1954 that the rank classes have equal sizes. Their proof uses q-series, and no natural bijection is known.

## What is proved

The project builds with Lean 4.19.0 and Mathlib v4.19.0.

| Result | Lean name | File |
| --- | --- | --- |
| A rank cycle of order m exists on the partitions of n exactly when the m rank classes have equal size | `nonempty_rankCycle_iff` | [Rank.lean](OPAC001/Rank.lean) |
| A rank cycle on every 5k + 4 (or 7k + 5) exists exactly when Dyson's equidistribution holds | `dysonRank5_iff`, `dysonRank7_iff` | [Rank.lean](OPAC001/Rank.lean) |
| A verified enumeration of partitions: sound, complete and duplicate-free | `valid_of_mem_gen`, `mem_gen_of_valid`, `nodup_gen` | [Enumerate.lean](OPAC001/Enumerate.lean) |
| Equal rank classes for 4, 9, 14, 19, 24, 29 (mod 5) and 5, 12, 19, 26 (mod 7), so rank cycles exist there | `dysonRank5_upTo`, `rankCycle5_upTo`, `dysonRank7_upTo`, `rankCycle7_upTo` | [SmallCases.lean](OPAC001/SmallCases.lean) |
| Definition of single-cell string certificates, with a sound Boolean checker | `IsStringCert`, `isStringCert_of_checks` | [Strings.lean](OPAC001/Strings.lean) |
| Explicit dihedral single-cell string decompositions for n = 4, 9, 14 (mod 5) and 5, 12 (mod 7) | `stringCert_5_14`, `stringCert_7_12`, … | [Certificates.lean](OPAC001/Certificates.lean) |
| Durfee decomposition of partitions, with both round trips (data → partition → data and partition → data → partition) | `dlist_data`, `durf_dlist`, `armOf_dlist`, `legOf_dlist` | [Durfee.lean](OPAC001/Durfee.lean) |
| **Durfee block rule, for every n and every odd m:** an explicit permutation of the partitions of n whose m-th power is the identity, which raises Dyson's rank by 1 mod m on its domain and fixes everything else | `blockPerm`, `blockPerm_pow`, `rank_blockPerm`, `blockPerm_of_not` | [DurfeeBlocks.lean](OPAC001/DurfeeBlocks.lean) |
| **Equidistribution on the domain, for every n:** the partitions moved by the rule are split equally among the m rank classes, so all of the difficulty of OPAC-001 lies in the partitions it fixes | `blockDomain_equidistributed` | [DurfeeBlocks.lean](OPAC001/DurfeeBlocks.lean) |
| **Density, for every n:** (K+1)·(number fixed by the rule) ≤ p(n) + (K+1)·(p(n) − p(n−mK)); assuming the classical limit p(n−c)/p(n) → 1 (Hardy–Ramanujan, stated as the hypothesis `PartitionRatioLimit`), the fixed share tends to 0 | `card_fixed_le`, `fixed_density_zero` | [Density.lean](OPAC001/Density.lean) |
| **Crystal-string rule, for every n and every odd m:** on the partitions the block rule fixes, read the leftover arm positions as a tensor product of sl₂ strings (signature rule), and rotate the position along the string inside complete blocks of m. An explicit permutation of order m that raises Dyson's rank by 1 mod m on its domain | `crystalPerm`, `crystalPerm_pow`, `rank_crystalPerm`, `scan_cmove`, `cmove_cmove` | [Crystal.lean](OPAC001/Crystal.lean) |
| **Both rules together, for every n:** one explicit permutation of order m, rank +1 mod m on the union of the two domains, so the rank classes are equidistributed there. At n = 44 (mod 5) it leaves 5.3% of the partitions fixed; at n = 33 (mod 7), 22.3% | `stage2Perm`, `stage2Perm_pow`, `rank_stage2Perm`, `stage2Domain_equidistributed` | [Crystal.lean](OPAC001/Crystal.lean) |
| **Glaisher layers, for every n and every m:** across families, using "c parts i ↔ one part c·i" (c = 2 and c = 3). The partitions of a Glaisher group (block-fixed, with M = s_i + c(s_{ci} mod m) in the right set) form S′ × U(M). A rank-raising m-cycle structure on the finite set U(M) rotates the U-coordinate. The generic theory covers any layer (`GLayer`). The tables for m = 5 and m = 7 are checked by `decide +kernel` | `GLayer`, `gPerm`, `gPerm_pow`, `rank_gPerm`, `tabOK5_2`, `tabOK5_3`, `tabOK7_2`, `tabOK7_3` | [Glaisher.lean](OPAC001/Glaisher.lean), [GlaisherFive.lean](OPAC001/GlaisherFive.lean), [GlaisherSeven.lean](OPAC001/GlaisherSeven.lean) |
| **Block rule, doubling, tripling and crystal rule together, for every n:** one explicit permutation of order 5 (or 7) that raises the rank by 1 on the union of the four domains, so the rank classes are equidistributed there. It leaves 0.65% of the partitions of 44 fixed (mod 5), 0.24% of 64, and 4.1% of 47 (mod 7) | `glaisherPerm`, `glaisherPerm_pow`, `rank_glaisherPerm`, `glaisher_five_equidistributed`, `glaisher_seven_equidistributed` | [Glaisher.lean](OPAC001/Glaisher.lean) |
| **String pairing across Glaisher groups, for every n:** every pair (i, c·i) defines a group of families for any M. The pair boxes split into sl₂ strings, and a kernel-checked table cycles the strings of length ≡ 0 and complementary pairs of strings. The rest goes to the crystal rule with every pair adjacent, which provably never enters a cycled string (adjacent factors keep their local cancellation, `cmove_block`) | `STable`, `gPermS`, `cmove_block`, `crystalPermO`, `gsAny_crystalPermO_iff`, `starOrder` | [GlaisherStar.lean](OPAC001/GlaisherStar.lean), [CrystalOrd.lean](OPAC001/CrystalOrd.lean), [CrystalBlock.lean](OPAC001/CrystalBlock.lean) |
| **Block rule, string pairing and reordered crystal rule together, for every n:** one explicit permutation of order 5 (or 7) that raises the rank by 1 on its whole domain, so the rank classes are equidistributed there. It leaves 0.23% of the partitions of 44 fixed (mod 5), 0.08% of 64, and 2.6% of 33, 1.0% of 47 (mod 7) | `starPerm`, `starPerm_pow`, `rank_starPerm`, `star_five_equidistributed`, `star_seven_equidistributed` | [GlaisherStarFive.lean](OPAC001/GlaisherStarFive.lean), [GlaisherStarSeven.lean](OPAC001/GlaisherStarSeven.lean) |
| **Top cycles between Durfee sizes, for every n = 5k + 4 and every n = 7k + 5:** the top hooks (n − j, 1ʲ) and one partner (mod 5) or two partners (mod 7) with Durfee size 2 or 3 form an explicit rank 5-cycle (7-cycle). None of them is moved by `starPerm`, so the two combine into one explicit permutation of order 5 (7) with rank +1 on the union of the domains | `topPerm`, `topPerm7`, `fullPerm5`, `fullPerm7`, `full_five_equidistributed`, `full_seven_equidistributed` | [TopCycleFive.lean](OPAC001/TopCycleFive.lean), [TopCycleSeven.lean](OPAC001/TopCycleSeven.lean) |
| **Carry cycles, for every n = 5k + 4:** for each B ≥ 1 with 2A + 3B = k − 1, the partition with Durfee size 3 and arm data (0, 5A, 5B) and an explicit string of four partitions with Durfee size 4 (A even) or 5 (A odd) form a rank 5-cycle. None of these is moved by `starPerm` or lies in the top cycle, and the cycles for different B are disjoint. Their product, with `starPerm` and the top cycle, is one explicit permutation of order 5 with rank +1 on the union of the domains | `carryPerm`, `fullPermC`, `fullPermC_pow`, `rank_fullPermC`, `fullC_five_equidistributed` | [CarryFive.lean](OPAC001/CarryFive.lean) |
| **Second carry family and a cycle combinator:** for n = 44 + 30t, a Durfee-5 partition and a Durfee-6 string of four form a rank 5-cycle that is disjoint from everything above. `RankPerm5.addCycle` adds any disjoint 5-cycle with ranks 0, …, 4 to a rank-raising permutation of order 5 | `RankPerm5`, `RankPerm5.addCycle`, `fullB5`, `fullB5_equidistributed` | [Combine.lean](OPAC001/Combine.lean), [CarryFiveB.lean](OPAC001/CarryFiveB.lean) |
| **Boundary splitting for mod 5 (pull request #1, completed through Durfee size 8), for every n = 5k + 4:** `not_sd5_iff` (exactly which partitions `starPerm` leaves alone), `res5_region` (a whole lattice region is left alone if its corner is), 259 same-size cycles at Durfee sizes 3–6, 1,599 at Durfee size 7 and 14,824 at Durfee size 8, and 61 cross-size families, combined into one permutation `casAll8 k` of order 5 with rank +1 on its domain. That it matches every partition for n ≤ 79 is checked by computer | `not_sd5_iff`, `res5_region`, `casAll8`, `cascade_equidistributed`, `cascade_pow` | [InertFive.lean](OPAC001/InertFive.lean), [InertFiveSD.lean](OPAC001/InertFiveSD.lean), [CrossFam.lean](OPAC001/CrossFam.lean), `CrossFamsA`–`C`, [CrossFams.lean](OPAC001/CrossFams.lean), `SameTable8*`, [SameCycles8.lean](OPAC001/SameCycles8.lean); notes in [BOUNDARY_SPLITTING.md](research/BOUNDARY_SPLITTING.md) |
| **Carry cycles for mod 7, for every n = 7k + 5:** for odd k, a 7-cycle across Durfee sizes 2 and 3 (from (4,3,3,2), (4,4,4), (2⁵,1,1), (6,5,1), (3,3,2,2,1,1), (7,5), (3⁴) at n = 12); for even k ≥ 4, two 7-cycles at Durfee size 3. None is moved by `starPerm7` or in the top cycle; with `RankPermM.addCycle` (the cycle combinator for any modulus) they give one permutation of order 7 with rank +1 on its domain | `RankPermM`, `full7M`, `full7M_equidistributed`, `full7M_pow` | [CombineM.lean](OPAC001/CombineM.lean), [FamSeven.lean](OPAC001/FamSeven.lean) |
| **Same-size cycles for mod 7, for every n = 7k + 5:** `not_sd7_iff` (exactly which partitions `starPerm7` leaves alone), `res7_region` (whole regions), `frozen72`/`frozen73` (lower Glaisher coordinates are frozen at 0, by kernel checks), a kernel-checked table of 5,761 cycles of regions with Durfee size ≤ 5, and `RankPermM.union`. Combined with the top cycle and family M1 into one permutation `full7S k` of order 7 with rank +1 on its domain | `not_sd7_iff`, `res7_region`, `sameRP`, `full7S`, `full7S_equidistributed`, `full7S_pow` | [InertSeven.lean](OPAC001/InertSeven.lean), [SevenEnc.lean](OPAC001/SevenEnc.lean), [SevenCycles.lean](OPAC001/SevenCycles.lean), [FullSeven.lean](OPAC001/FullSeven.lean) |
| **Cross-size families for mod 7, for every n = 7k + 5:** the framework `Fam` (seven region keys with linear parameter maps) ported to m = 7, and six families: M1 as a `Fam`, `G(t₁ + 1, t₂)` with `T₃(t₁, t₂ + 1)`, `G(0, t₂)` with `T₄(t₂)`, and the Durfee-4/Durfee-5 defects of corner sizes 26 and 33. With `starPerm7`, the top cycle and the same-size cycles they form one permutation `casc7 k` of order 7 with rank +1 on its domain. That it matches every partition for n ≤ 33 is proved in Lean by a kernel check over all partitions | `Fam`, `famRP`, `casc7`, `casc7_equidistributed`, `casc7_pow`, `casc7_total` | [CrossFamSeven.lean](OPAC001/CrossFamSeven.lean), [CascSeven.lean](OPAC001/CascSeven.lean), [CoverSeven.lean](OPAC001/CoverSeven.lean) |
| **Conjugation and the reduction to two (mod 5) or three (mod 7) bijections, for every n:** conjugation on partitions negates the rank; from any rank-cycling rule σ, `viaConj` builds another that uses σ only on rank classes 0–1 (mod 5) or 0–2 (mod 7) and conjugation for the rest, and moves every partition whenever σ does. So a natural rule is needed only for class 0 → 1 → 2 (mod 5) or 0 → 1 → 2 → 3 (mod 7) | `conjP_conjP`, `rank_conjP`, `RankPerm5.viaConj_total`, `RankPermM.viaConj_total` | [Conjugate.lean](OPAC001/Conjugate.lean); notes in [RESEARCH.md](research/RESEARCH.md) §25 |
| **Locality bound, for every n:** any map raising the rank by 1 mod m sends 1ⁿ to a partition with at most n − ⌈(m+1)/2⌉ parts. So some partition must move at least 3 cells for mod 5, and 4 cells for mod 7 | `lower_bound_ones`, `lower_bound_ones_five`, `lower_bound_ones_seven` | [Locality.lean](OPAC001/Locality.lean) |

The [axiom audit](audit.txt) shows that every result depends only on `propext`, `Classical.choice` and `Quot.sound`. The project uses no `sorry`, no `native_decide` and no new axioms. The small cases are evaluated by the Lean kernel with `decide +kernel`.

## Why Lean cannot settle OPAC-001 as stated

OPAC-001 asks for a *natural*, *explicit* rule, and Lean has no way to define "natural". `nonempty_rankCycle_iff` makes the gap precise. Once the rank classes are known to be equal, a rank cycle always exists, for example by sorting each class and matching the k-th member to the k-th. A Lean proof of that construction would be correct but would not answer the question.

Dyson's equidistribution theorem itself (`DysonRank5`, `DysonRank7`) is stated but **not** formalised here.

## Research log

[research/RESEARCH.md](research/RESEARCH.md) records the computer experiments. They are evidence, not proofs. The main observations:

- None of 16 natural statistics can be preserved by a rank cycle. These include Durfee square size, the 5-core, BG-rank and the Andrews–Garvan crank.
- The hook decomposition gives a natural cycle on about two thirds of the partitions for mod 5, and about half for mod 7. The leftovers are where the difficulty sits.
- Rank shifts with every move at most 3 cells (mod 5) or 4 cells (mod 7) exist for every size tested, up to n = 39 and 40. Genuine rank cycles with the same bound were found up to n = 19. This matches the Lean lower bound exactly.
- **Durfee block rule (now proved in Lean for every n):** an explicit, search-free rule that is a genuine rank 5-cycle (or 7-cycle) on a large and growing share of partitions: 88% at n = 39, 98% at n = 104 and over 99.99% at n = 404. Lean proves the share tends to 100%, assuming only the classical Hardy–Ramanujan limit p(n−c)/p(n) → 1. It moves groups of equal parts between the arm and the leg of the Durfee square. A symmetric version gives a dihedral action on 79% at n = 44. The leftovers have an exact description, and matching them is where the difficulty of OPAC-001 now sits.
- **String conjecture (not found in the literature):** Stanton's strings, five partitions with consecutive modified ranks, can be chosen so that every step moves a *single cell*, and so that the set of strings is closed under conjugation. Verified for 5k + 4 ≤ 34 and 7k + 5 ≤ 26. Each such decomposition gives an explicit dihedral rank cycle. The missing piece is a natural rule that produces the strings for every n.

## Replay

```sh
lake exe cache get
lake build
lake env lean CheckAll.lean
```

The kernel checks of the larger small cases need about 5 GB of memory and a few minutes. The boundary-splitting files are heavier: the eight `SameTable7F*` files take about 2 minutes each, the 75 `SameTable8F*` files about 3 minutes and 4 GB each, and the four `CrossFams*` files several minutes each with up to about 6.5 GB. The mod 7 table (`SevenTableBase` and the 24 `SevenTableF*` files) takes about an hour in all. On a machine with 8 GB, build the heavy files one at a time (the CI workflow in `.github/workflows/lean.yml` shows one order). The project imports only the parts of Mathlib it uses.

## Provenance

Simon Watts selected the problem and directed the work. The Lean code, experiments and text were prepared with Claude (Anthropic). Independent human review is welcome.

The Lean code is under the MIT licence.
