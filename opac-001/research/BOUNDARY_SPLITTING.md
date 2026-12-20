# Boundary splitting: explicit rank-5 cycles through Durfee size 7 (OPAC-001 remains OPEN)

This note records work on OPAC-001 using canonical boundary splitting. It does **not** solve
OPAC-001. It gives an explicit, Lean-checked permutation that cycles Dyson's rank mod 5 on a
large, growing set of partitions of 5k + 4, and explains what is still missing.

## Lean status (what compiles in `OPAC001/`)

| File | Content |
|---|---|
| `InertFive.lean`, `InertFiveSD.lean` | bump lemmas, `Res5`, `res5_region` (a region is starPerm-fixed iff its corner is), `not_sd5_iff` |
| `SameEnc.lean`, `SameTable.lean`, `SameCycles.lean`, `SameStar.lean` | 259 same-size cycles (Durfee 3–6) as a `RankPerm5`, joined with starPerm |
| `SameTable7Base.lean`, `SameTable7F0..7.lean`, `SameTable7.lean`, `SameCycles7.lean` | 1,599 same-size cycles at Durfee 7 |
| `CrossFam.lean` | general framework: a `Fam` of five region keys with affine maps gives a `RankPerm5` |
| `CrossFams.lean` | 29 cross-size families (steps (i)–(xiii), A–E, G1–G6) and the final rule `casAll k` |

Main theorems (for every k, n = 5k + 4): `cascade_equidistributed k x y` and `cascade_pow k` in
`OPAC001/CrossFams.lean`. No `sorry`; `#print axioms` gives only `propext`, `Classical.choice`,
`Quot.sound`. Build with `lake build OPAC001.CrossFams` (the tables take roughly 10 minutes and
up to about 4.5 GB of memory per file).

What Lean does **not** prove: that the rule moves every partition. Coverage of every partition
with Durfee size at most 6 is checked by computer only (n ≤ 104). The Durfee 7 remainder S_7 is
not covered by the compiled rule; the Durfee 8 step that handles it is in
`research/durfee8-draft/` and is not fully compiled.

Why this cannot finish OPAC-001 by itself: the table of same-size cycles grows about ten times
per Durfee level (259, 1,599, 14,824), and the remainder coefficients stop being 0/±1 from
Durfee 11 on (see §5). A full solution needs a uniform rule for all Durfee sizes, which is the
bijective content of Dyson's mod-5 rank identity.

---

# OPAC-001: canonical boundary splitting of the m = 5 starPerm residual (working results)

Status: OPAC-001 stays OPEN. Nothing here was pushed to the repository or the website.
Repository read: SimonRJ/opac-001 at 1029ff1 (Lean 4.19.0, Mathlib v4.19.0), built locally.

Notation. Durfee data (d, a, b), index j < d is part size j+1, s_j = a_j + b_j.
Block-fixed at j: s_j = 5 t_j + r_j, a_j = 5 t_j + c_j, 0 ≤ c_j ≤ r_j ≤ 3.
Rank ≡ Σ (2 c_j − r_j) (mod 5), independent of t. Res5 d a b = the hypotheses of `not_sd5_of`
(block-fixed everywhere, no doubling/tripling candidate pair is cycled, not reordered-crystal).
Weights below use x = z^5 and n = 5c + 4.

## 1. Inert extension (COMPILED in Lean: OPAC001/InertFive.lean)

* `rr_bump`, `cc_bump`, `inBlock_bump`, `crystalAtO_bump`, `gE0_bump`: adding 5 to a_j changes none
  of block eligibility, crystal data, reordered crystal signature, Glaisher U-coordinates.
* `gMs_bump`: a Glaisher key moves only through its LOWER index p, by exactly 5. Upper index enters
  only through s_q mod 5.
* `res5_bump_iff`: if j is not a lower index of a cand2/cand3 pair, Res5 is invariant (both ways).
* `res5_bump_iff_lower`, `cm52_add`, `cm53_add`: at a lower index, invariant once key ≥ 6 (doubling)
  or ≥ 9 (tripling).
* `cycled52`, `cycled53` (finite kernel check + induction): every block-fixed local state with
  lower quotient t_p ≥ 1 is cycled.
* `frozen2`, `frozen3`: **Frozen lower coordinates.** Res5 d a b and p a lower index ⇒ s_p < 5.
  So the strongest stabilisation threshold is t_p = 0: no lower coordinate survives past 0.
(mod 7: thresholds computed in Python, same conclusion: patterns only 111111 / 011111.)

## 2. Lattice-region decomposition (proved from §1 + finite local analysis; Python-verified)

Residual at Durfee d = disjoint union over admissible local states (r, c) of
{ t : t_p = 0 for lower p, t_j ∈ ℕ free for the other j }, GF z^C ∏_{i ∈ Free(d)} 1/(1 − z^{5i}),
C = d² + Σ (j+1) r_j, rank ≡ Σ(2c_j − r_j). No translated tails are needed.
Free(d) (part sizes): 1:{1} 2:{2} 3:{2,3} 4:{3,4} 5:{3,4,5} 6:{1,4,5,6} 7:{1,4,5,6,7} 8:{1,2,5,6,7,8}.
Checked against brute-force starPerm fixedness for every (n, d, rank class): mod 5 n ≤ 44,
mod 7 n ≤ 36 (only the empty partition differs). Not compiled: the converse of `not_sd5_of`.

## 3. Same-size local cycling (explicit; Python-verified)

All regions at one Durfee size share one free set, so regions with the same (d, C) and ranks
0,…,4 form 5-cycles by keeping t fixed and changing only the local state. After this, the
defect at each (d, C) is tiny and conjugation-symmetric: a e0 + b e1 with e0 = [rank 0],
e1 = [ranks 1,4], e2 = [ranks 2,3] (e0+e1+e2 = one full cycle). For n ≡ 4 the e0-defects for
d ≤ 4 are exactly RESEARCH.md's Ê_1..Ê_4.

## 4. Explicit cross-Durfee cascade (explicit 5-cycles, Python-verified n ≤ 104)

Q = ranks 1–4 region set, R = one rank-0 region, P = ranks {1,4}, N = ranks {0,2,3}.
(i)  R2(u) + Q1(t=2u)                      [top cycle]
(ii) R3(u,0) + Q1(t=2u+1)                  [top cycle]
(iii) R3(2w, u3≥1) + Q4(u3−1, w)           [CarryFive, A even]
(v)  R3(2w+1, u3≥1) + Q5(u3−1, w, 0)       [CarryFive, A odd]
(vi) Q5(y5≥1) + R5(y3+1, y4, y5−1)
(vii) R5(0, z4, z5) + Q6(0, z4, z5, 0)
(viii) P5(2k, y4, y5) + N6(0, y4, y5, k);  (ix) N5(2k, y4, y5) + P6a(0, y4, y5, k)
(x) P6b(w) + N6(w1+1, …); (xi) N6c(w) + P6a(w1+1, …); (xii) R6c(w) + Q6(w1+3, …);
(xiii) R6f(w) + Q6e(w1+2, …)
Check (cyc6.py, n ≤ 104): 6600 cycles, all same n, ranks 0,1,2,3,4 in order, all starPerm-fixed,
pairwise disjoint; of 33,142 residual partitions with Durfee ≤ 6 exactly the predicted 142 remain:
Q6(w1∈{1,2}), Q6(w1=0, w6≥1), Q6e(w1∈{0,1}), P5/N5 with y3 odd.
Top cycle = (i)+(ii); CarryFive = (iii)+(v) exactly (source R3 = arm (0,5A,5B)).
CarryFiveB = the one-parameter doubling R5(z3=2t) ↔ Q6(w6=t), an alternative to (vi)/(vii).

## 5. Remainders (CORRECTED Dec 18 20:30: the ±1 pattern fails from d = 11)

Running remainder after Durfee d, S_d = (α_d e0 + β_d e1)/(x^{⌊d/2⌋+1}; x)_{⌈d/2⌉}:
d=1 α=−1; d=2 α=−x; d=3 α=x⁴; d=4 α=x⁶; d=5 α=x⁸−x¹¹, β=x⁹−x¹⁰;
d=6 α=−(x⁹+x¹⁰+x¹²+x¹³+x¹⁴), β=x¹²−x¹³;
d=7 α=−x¹²−x¹³−x¹⁸+x¹⁹+x²⁰+x²¹, β=x¹⁵−x¹⁷−x¹⁹+x²⁰;
d=8 α=x¹⁸+x¹⁹+x²⁰−x²²+x²³+x²⁴+x²⁵, β=x¹⁹−x²¹−x²³+x²⁴.
For d ≤ 10 all coefficients are 0 or ±1; from d = 11 they grow (2, 3, … up to about 70 at d = 22,
computed with scripts/partial.py). The numerators stay polynomials. Conjectured uniform rule (Priority 4), verified to d ≤ 8 for GFs
and realised by explicit maps to d ≤ 6:
 * even d → d+1: boundary splitting at the new top coordinate (t_{d+1} = 0 stratum);
 * odd d → d+1: the size-(d+1)/2 coordinate becomes a frozen lower Glaisher index at d+1, so it is
   parity-split, even part ↔ new top size d+1 (the doubling partner); odd part carried;
 * inside d ≥ 6: telescoping by the size-1 coordinate (shifts w1 ↦ w1 + k).
Not proved: that the rule continues for all d, and the d = 7, 8 explicit maps are not written.

## mod 7
Decomposition and frozen lower coordinates verified; d = 1, 2 give the top-cycle analogue; from
d = 4 the remainder numerators have coefficients up to 9, so the clean ±1 pattern is m = 5 only so far.

## 6. Update, Dec 18 evening

COMPILED in Lean (local files InertFive.lean, InertFiveSD.lean; lake build OK):
* `not_sd5_iff`: ¬SD5 p ↔ Res5 d a b (exact residual criterion, both directions).
* `res5_region`: with arm data 5 t_j + c_j, t zero on lower indices and supported below d,
  Res5 does not depend on t. So a whole lattice region is starPerm-fixed iff its corner is.
  Every infinite region family therefore reduces to one finite check.

Structural reduction (honest scope). Every move used (block, Glaisher, crystal, same-size
matching) is rank-cyclic and keeps the Durfee size, so the rank-weighted defect left at Durfee
size d is exactly the rank-mod-5 generating function of ALL partitions with Durfee size d,
z^{d²}/((ζz;z)_d (ζ⁻¹z;z)_d) (checked against the region data for d ≤ 8). Cancelling these across
Durfee sizes by explicit maps is the same as a bijective proof of Dyson's mod-5 rank identity
(Atkin–Swinnerton-Dyer proved it analytically in 1954; no explicit bijection is known).
So a full solution of OPAC-001 needs a genuinely new idea at that step; the cascade in §4 is an
explicit start that covers Durfee ≤ 6.

## 7. Lean proof of the same-size cycles (2026-12-18)

Files (in `OPAC001/`):

- `SameEnc.lean`: region codes `d + 10 Σ_j 10^j idx(r_j, c_j)`, decoding `decA`/`decB`, a
  `Decidable (Res5 d a b)` instance.
- `SameTable.lean`: the 259 same-size cycles (Durfee 3: 2, 4: 6, 5: 56, 6: 195; all with
  `C ≡ 4 mod 5`), in 26 chunks; for each cycle the kernel checks (`decide +kernel`, no
  `native_decide`) that every corner is residual and reads back, and that consecutive regions
  have equal `d` and `Σ (j+1) r_j` and corner rank one higher mod 5. Build: about 4–5 min,
  about 4.5 GB peak. (One unchunked `decide` ran out of memory.)
- `SameCycles.lean`: the move on lists (`sameMove`), the permutation `samePerm n` of
  `Nat.Partition n`, and `sameRP n : RankPerm5 n` (order 5, rank +1 mod 5 on its domain,
  fixes the rest), plus `not_sd5_of_sameDom` (disjoint from starPerm's domain).
- `SameStar.lean`: `RankPerm5.union` (two rank-raising permutations with disjoint domains),
  `starRP k`, `starSameRP k`, and `starSame_equidistributed k x y` for `n = 5k + 4`.

Axioms: only `propext`, `Classical.choice`, `Quot.sound` (`#print axioms`). No `sorry`.

Cross-checks: Lean `#eval` of the domain size at n = 24, 29, 34, 39 gives 10, 30, 50, 105,
equal to the Python count; and for n = 24, 29, 34 every partition in the domain satisfies
image in domain, same size, rank +1 mod 5, fifth power identity, and actually moves.

Not yet in Lean: the cross-size cascade steps (i)–(xiii), so the starPerm residual is not yet
fully covered even at Durfee ≤ 6, and nothing at Durfee ≥ 7. OPAC-001 remains open.

## 8. Lean proof of the cross-size cascade (2026-12-18 evening)

Files (in `OPAC001/`):

- `CrossFam.lean`: a general `Fam` (five region keys in rank order, a parameter count `np`,
  maps `phi i` from parameters to the quotient vector `t` at position `i`, inverses `psi i`)
  and `Fam.Good` (keys good and distinct, corner ranks step +1 mod 5, `psi ∘ phi = id`,
  supports, zero on frozen low indices, equal size at all five positions). From any good
  family: `famRP : RankPerm5 n` for every `n`, and lemmas for disjointness from starPerm,
  from the same-size cycles, and between families.
- `CrossFams.lean` (generated by `scripts/gen_fams.py`): the 12 families of §4 as `famI`,
  `famII`, `famIII`, `famV`, `famVI`, `famVII`, `famVIII`, `famIX`, `famX`, `famXI`, `famXII`,
  `famXIII`, each with a `Good` proof; all pairwise domain disjointness proofs; the chain
  `cas0 … cas11` (starPerm ∪ same-size ∪ families); and
  `cascade_equidistributed k x y` and `cascade_pow k` for every `n = 5k + 4`.

Build: `lake build OPAC001.CrossFams` OK in about 1 min 40 s. No `sorry`. Axioms: only
`propext`, `Classical.choice`, `Quot.sound`.

Cross-check: Lean `#eval` of each family's domain size at n = 24, 29, 34, 39, 44, 49, 54 equals the Python
count from `cyc6.py` (`scripts/famcount.py`).

Honest scope: this proves an explicit rank-cycling permutation on starPerm's domain plus every
residual partition covered by the same-size cycles and the 12 cross-size families. It does NOT
cover all partitions: residual partitions with Durfee size 7 or more, and the 142 Durfee ≤ 6
leftovers named in §4, are not handled. OPAC-001 stays OPEN.

## 9. Durfee 6 leftovers and the Durfee 7 stage (2026-12-19, Perth time)

New explicit families (keys = region codes in rank order 0..4; `t` indices are part size − 1):

Durfee 6/5 leftovers paired with Durfee 7 (free sizes at d = 7: 1, 4, 5, 6, 7):
- A (t1 = 0, 1): `R7(t1, t4, t5, t6, 0)` + `Q6a(t1 + 1, t4, t5, t6)`
- B: `R7c(0, t4, t5, t6, 0)` + `Q6a(0, t4, t5, t6 + 1)`
- C (t1 = 0, 1): `R7(t1 + 3, t4, t5, t6, 0)` + `Q6e(t1, t4, t5, t6)`
- D: `P5(2k + 1, y4, y5)` + `N7(0, y4, y5, k, 0)`
- E: `N5(2k + 1, y4, y5)` + `P7a(0, y4, y5, k, 0)`
Inside Durfee 7 (shift of the size-1 coordinate s = t1; t4..t7 shared):
- G1 (t7 ≥ 1): R7(s+2), Q7(s).  G1' (t7 = 0): R7(s+5), Q7(s+3).  G1'' (t7 = 0): R7(2), Q7(0).
- G2 (t7 ≥ 1): N7(s+1), P7a(s).  G2' (t7 = 0): N7(s+2), P7a(s+1).
- G3 (t7 ≥ 1): R7c(s), P7b(s+1), E74(s).  G3' (t7 = 0): R7c(s+1), P7b(s+2), E74(s+1).
- G4: R7c'(s+1), Q79(s).  G5: N89(s), P79(s+2), E84(s+1).  G6: R99(s), P94(s+1), N89(s+2).
Plus the 1,599 same-size cycles at Durfee 7.

Python check (`scripts/cyc7g.py`, n ≤ 104): 17,133 cycles, all valid, all distinct. Every
residual partition with Durfee size ≤ 6 is covered. At Durfee 7 the uncovered points are finite
pieces in each (t4, t5, t6, t7) fibre, and their rank generating function equals the predicted
remainder S_7 (α = −x¹²−x¹³−x¹⁸+x¹⁹+x²⁰+x²¹, β = x¹⁵−x¹⁷−x¹⁹+x²⁰), checked by hand algebra.
These pieces have to be paired with Durfee 8 regions next.

Lean: `CrossFam` now allows Durfee size up to 9 (`GoodKey9`; `rep` needs only d ≤ 9).
New files `SameTable7Base`, `SameTable7F0..F7`, `SameTable7` (namespace `InertFive.Seven`, pairs
in 97 buckets, 160 kernel `decide` chunks, about 3 min on 4 cores) and `SameCycles7`.
`CrossFams` now has 29 families and `casAll k` (starPerm ∪ same-size d ≤ 6 ∪ 29 families ∪
same-size d = 7).

Build of the whole chain (2026-12-19): `lake build OPAC001.CrossFams` OK (about 11 min);
no `sorry` in any new file; `#print axioms cascade_equidistributed` gives only `propext`,
`Classical.choice`, `Quot.sound`. Spot checks: each G family's first cycle has sizes 59–109 as
expected, all five points in the family, ranks 0..4; first three Durfee 7 table cycles at n = 54
are in the domain with ranks 0..4.
What Lean does NOT prove: coverage. "Every Durfee ≤ 6 residual is moved" is checked by Python only
(n ≤ 104). The Durfee 7 remainder pieces (S_7) are not handled; they need Durfee 8. OPAC-001 OPEN.

## 10. Durfee 8 stage (2026-12-19 morning, Perth time)

Durfee 8: low indices {2, 3} (sizes 3, 4 frozen), free sizes 1, 2, 5, 6, 7, 8. Regions with
C ≡ 4: 14,824 same-size cycles and 46 leftover regions (10 per rank).
Design (`scripts/d8design.py`, all automatic):
- H0–H9: greedy in the size-1 coordinate (t1 = s + offset), t2 and t5..t8 shared.
- K0–K5: what H leaves (finite in t1) is matched by a greedy in the size-2 coordinate inside
  each parity class of the start (t2 = s + offset).
- F (11 families for t7 = 0 fibres, 5 for t7 ≥ 1): in each fibre (t5, t6, t7, t8) the finite
  pieces left by K and the Durfee 7 remainder pieces (S_7; the Durfee 7 size-4 coordinate is
  split as t4 = 2 t8 + e, e ∈ {0, 1}) are matched at equal size.
What is left has rank generating function exactly the predicted S_8
(α = x¹⁸+x¹⁹+x²⁰−x²²+x²³+x²⁴+x²⁵, β = x¹⁹−x²¹−x²³+x²⁴ over (x⁵;x)₄), checked by sympy.
Python point check (`d8check.py`, `d8cover.py`): n ≤ 159, 1,768 new cycles, all valid and
distinct, all inside the Durfee 7 pieces ∪ Durfee 8 leftover regions, and the uncovered points
match S_8 term by term.
Lean: the 32 new families (`famH*`, `famK*`, `famFz*`, `famFp*`) prove `Good` (checked in a
scratch file); the Durfee 8 table (`SameTable8C0..7`, `SameTable8Base`, `SameTable8F0..23`,
`SameTable8`, `SameCycles8`) is being built.

## 11. Durfee 8 stage completed (2026-12-19 afternoon)

The draft of §10 is finished. The Durfee 8 design was regenerated from the repository scripts
(`lo8.py`, `d8design.py`, `gen_d8fams.py`; the 32 families and the S₈ remainder came out the
same). All 14,824 Durfee 8 same-size cycles are kernel-checked (75 files, about 3 minutes and
4 GB each, built one at a time). `gen_fams.py` writes all 61 families and the union chain; the
output is split into four files (`CrossFamsA`–`C`, `CrossFams`) so that each compiles within
8 GB. The final rule is `casAll8 k` (starPerm, same-size cycles at Durfee sizes 3–8, 61
families); `cascade_equidistributed` and `cascade_pow` are now stated for `casAll8`.

Coverage (`d8check.py 104`, `d8cover.py 104`, with `cyc7g.py`): every partition of every
n = 5k + 4 ≤ 79 is moved. The first partitions left are at n = 84 (one full set of five Durfee 7
points, and Durfee 9 partitions start at n = 81). OPAC-001 remains OPEN.
