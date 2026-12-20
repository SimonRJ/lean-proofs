# A disproof of OPAC-038 by blocks of equal parts

Simon Watts · 15 December 2026

## Scope

For every sufficiently large n, there is a partition row whose raw and nonzero-normalized negative fractions both exceed the corresponding sign fractions by more than 59/1000. The same construction gives length asymptotic to (4/5)n^(1/4), zero fraction tending to zero and both negative fractions tending to

    θ = 1 − exp(−16π/(25√6)) = 0.559934584… .

The count is over conjugacy classes, with each class counted once. The theorem excludes eventual maximality of sign under both statistics. The identity of a maximizing row in Miller’s question remains open.

The construction above uses fitted integer rows. The full comparison for the particular Section 2 rows at every fixed 0 < γ < 1 remains open in Lean. The implication to the two lower bounds 1 − 1/e has been checked. Its antecedent is explicit. The all-degree fixed-parameter result gives unconditional lower bounds θ for both lower limits.

## Final declarations

Add the namespace OPAC038 to each name in the table.

| Declaration | Meaning | File in Proof |
| --- | --- | --- |
| Limit.every_degree_comparison | One family of rows, with rank squared divided by √n tending to 16/25, and coefficient errors controlled off a set of vanishing relative size | AllDegrees.lean |
| Limit.every_degree_limits | Length, two negative fractions and zero fraction for the same rows | AllDegrees.lean |
| Limit.every_degree_liminfs | Both lower limits are at least θ | AllDegrees.lean |
| Limit.boundary_nonvanishing | Standalone all-degree nonvanishing theorem for length constant 4/5 | AllDegrees.lean |
| eventual_trace_limits | Every tolerance is attained at all sufficiently large degrees by a simple finite-dimensional representation, using actual traces | AllTraceLimits.lean |
| eventual_raw_and_miller | One simple representation beats sign under both statistics at each sufficiently large degree | AllCorollaries.lean |
| eventual_nonlinear_parity | Nonlinear representation with E⁻ − O⁺ − O⁰ > 59p/1000, also retaining q/2 in the weak inequality | AllCorollaries.lean |
| disproof | The original unbounded disproof via winning_of_padded padded_estimates | QuantRateConclusion.lean |
| Limit.full_consequences | **Conditional on Limit.PropositionTwo**. Both 1 − 1/e lower bounds and limits for all prescribed families | AllParameters.lean |

## Audit

The release contains 726 Lean modules. The final audit replayed 17,574 distinct safe constants, including 13,664 theorem entries, against an independently imported upstream environment. The theorem count includes generated specializations of proofs. The replay excluded 2,226 partial or unsafe declarations. Each of the 43 dependency reports in types.txt lists exactly propext, Classical.choice and Quot.sound. The checker also verifies that seven representation statements use only upstream symbols in their types.

The absence of extra axioms does not rule out theorem premises. Inspect the type as well as the axiom report. ScanAll checks direct definitional matches for five types. The four matches are the original contour, padded estimates, disproof and coefficient refutation. There is no direct match for Limit.PropositionTwo. A scan of declaration types cannot establish that a conjecture is unprovable.

## Reproduction

Extract to a short path. The toolchain and manifest pin Lean and Mathlib to version 4.19.0 and the corresponding dependencies. Git and elan are needed to fetch and build them. The project objects used for the audit are excluded from the source archive. From its root, run

```sh
lake exe cache get
lake build
lake env lean CheckAll.lean
lake env lean ScanAll.lean
lake env lean --run CheckReplay.lean modules.txt
```

A smaller inspection file after building is

```lean
import AllCorollaries
import AllTraceLimits
import AllParameters
import AllLocalExterior

#check @OPAC038.Limit.every_degree_limits
#print axioms OPAC038.Limit.every_degree_limits
#check @OPAC038.eventual_trace_limits
#print axioms OPAC038.eventual_trace_limits
#check @OPAC038.eventual_raw_and_miller
#print axioms OPAC038.eventual_raw_and_miller
#check @OPAC038.eventual_nonlinear_parity
#print axioms OPAC038.eventual_nonlinear_parity
#check @OPAC038.AllScale.exterior_low
#print OPAC038.Limit.PropositionTwo
#check @OPAC038.Limit.full_consequences
```

CheckAll.lean produces types.txt and ScanAll.lean produces scan.txt. The final command produces kernel-replay.txt. SHA256SUMS covers every other archive entry.

## How the quantifiers change

1. AllIntegralErrors proves estimates at an arbitrary positive tolerance, with a common positive reference mass. AllIntegralLift and AllIntegralFree remove the singleton cutoff for the analytic comparison. AllIntegralBand replaces joint sampling by the needed degree conditions. AllIntegralVariable transports the proof to a variable tilt schedule, with separate arithmetic proofs where the previous proof terms no longer apply. The metaprograms submit their generated definitions, inductive types and theorem terms using Lean.addDecl. The kernel replay independently checks those safe declarations.
2. AllFlexColumns proves that one fixed exceptional family has relative size tending to zero. Outside this set, the estimates apply to each matching schedule. AllFlexSelect and AllFlexSelectSampling let the threshold depend on the entire schedule. A schedule selecting a failing degree in every interval that contains one would contradict that result. The intervals overlap for all sufficiently large scale indices.
3. AllFlexBridge applies this argument at fixed tolerance. AllFlexDiagonal selects a row at tolerances tending to zero. AllFlexRank squeezes the normalized rank. AllFlexPayoff uses the partition ratio law and the two-sided sign window. The new endpoints concern the full sequence of degrees.
4. The coefficient counts are related to traces of genuine irreducible representations. The final simple-module statements for both normalizations, parity and the joint trace limits use ordinary Mathlib symbols in their types.

## Precise remaining work

The predicate Limit.SectionTwo specifies the integer construction in the manuscript. Limit.boundary_rows and Limit.section_unique give existence and eventual uniqueness for each fixed 0 < γ < 1. Limit.prescribed_iff connects existence of a successful family to the statement for every such family. Neither the 4/5 fitted family nor a single successful parameter suffices to discharge Limit.PropositionTwo.

Theorem Limit.obstruction_realized exhibits the family at γ = 9/10. Its rank eventually exceeds the fixed hypothesis 200r² ≤ 129M for every admissible nearest square. This rules out reusing that cap, without disproving the comparison.

AllTypical provides the uniform column bounds. AllProfileDeformedPower identifies the actual reference powers. AllLocalTrace proves sharp trace ceilings. AllLocalReserve and AllLocalChord give the variable local payment at the actual displaced nodes and the chord estimate with the actual block widths. AllLocalExterior combines them into AllScale.exterior_low, retaining half the angular reserve. Its hypotheses specify the allowed support, displacements and assignment of cross-block pairs. It covers the low-frequency product.

A sufficient next target is Limit.SequentialCharts for every fixed γ and prescribed row family. Limit.ChartAt specifies the integral bounds. A full proof still requires central control and all the remaining exterior contributions at the same normalization. AllChartTransfer gives the implication to Limit.PropositionTwo. For just the 1 − 1/e lower bounds, Limit.maxima_of_approach permits arbitrary valid families with normalized squared-rank constants approaching 1/α.

The manuscript is main.pdf and its self-contained source is main.tex. Independent review of the interpretation of the formal statements and of the full parameter argument is invited.
