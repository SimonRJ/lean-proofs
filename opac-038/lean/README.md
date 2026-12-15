# A disproof of OPAC-038 by blocks of equal parts

Simon Watts · 15 December 2026

For every lower bound on the degree there exists an irreducible complex character of a symmetric group with strictly more negative entries than sign. The quantitative theorem gives at least 534 negative classes per 1,000 of all conjugacy classes in arbitrarily large degrees. Each class has weight one. Zeros are excluded from the negative count.

The consequences on page 2 for Miller’s statistic and the parity count are mathematical deductions from Theorem A. They are not separate Lean declarations. The nonvanishing result and the two lower limits on page 25 require Proposition 2. All 545 Lean modules are unchanged from the preceding disproof release.

This is Theorem A of main.pdf. The all-degree limit in Theorem 1 and the corresponding uniform comparison in Proposition 2 are paper arguments. Those stronger statements are outside the formal conclusion.

## Start with the final declarations

| Declaration | What to inspect |
| --- | --- |
| OPAC038.disproof | The closed proof is the application of winning_of_padded to padded_estimates. It proves both unbounded strict victories and the negation of eventual sign maximality. |
| OPAC038.unbounded_irreducible | The comparison is stated using only Lean and Mathlib symbols. It quantifies a finite-dimensional complex representation, requires a simple module, verifies real-valued traces and counts strict negatives over conjugacy classes. |
| OPAC038.not_eventual_maximum | This is the direct negation of the coefficient formulation of the conjecture. |
| OPAC038.unbounded_margin | A second statement using only standard symbols proves the 534/1000 bound on actual negative traces. |

The first three declarations are in Proof/QuantRateConclusion.lean. The last is in Proof/QuantRateCount.lean. The full logical definitions appear in Proof/SchurCount.lean and Proof/Reduction.lean. The proof of class counting is in Proof/SignCharacter.lean. A comment about outstanding estimates in an earlier module refers to the stage reached in that module. The closing proofs import the earlier statements without changing them.

## Reproduce the verification

Install Git and elan and open a shell at the root of this extracted archive. The toolchain file selects Lean 4.19.0. The manifest pins Mathlib and its dependencies. A first build needs access to those dependencies and enough disk space for their cache. The proof modules are all in Proof/. No precompiled project objects are distributed.

```sh
lake exe cache get
lake build
lake env lean CheckDecay.lean
lake env lean ScanDecay.lean
lake env lean --run CheckReplay.lean modules.txt
```

For a short check after building, use the following Lean file.

```lean
import QuantRateCount
#print OPAC038.disproof
#print axioms OPAC038.disproof
#check @OPAC038.unbounded_irreducible
#print axioms OPAC038.unbounded_irreducible
#check @OPAC038.unbounded_margin
#print axioms OPAC038.unbounded_margin
```

The kernel reports exactly propext, Classical.choice and Quot.sound on the closed results. CheckDecay.lean also checks the types by applying the results directly in empty contexts. The three transcripts are types.txt, scan.txt and kernel-replay.txt. The scan compares full declaration types by definitional equality. Its four matches are the uniform contour, padded estimates, disproof and direct negation. Kernel replay checks the safe project declarations against a separate environment containing upstream imports. It rejects a project axiom or a reference to sorryAx and checks the two public representation statements for project-specific symbols in their types.

The completed run covered 545 modules, with 10,772 unique safe declarations, 8,290 theorem entries and 1,738 skipped partial or unsafe entries. All 74 recorded axiom reports gave only the standard three axioms. The original 411 proof sources were preserved byte for byte. The 134 additional sources were compiled against the existing pinned prerequisites. A separate clean installation from the network was not tested.

## Guide to the analytic argument

The main namespace for the following declarations is OPAC038.Torus.Iterated.Fitted.Outside.

| Files in Proof/ | Role |
| --- | --- |
| QuantNumerical, QuantVerified, QuantRateField | Uniform gradient and secant estimates, existence of the fitted solution, decay of its first field and control of later blocks. |
| QuantRateCentral, QuantRateAction, QuantRateSeries | The real reference action, physical quotient including the Jacobian, and one uniform Spin.SeriesJet. |
| QuantRatePaddedSlices, QuantRateSavedAction, QuantRateSavedEstimate | Exact retained trace square and imaginary affine term. The modified density costs at most exp(3 U / 50) against the uncentred reference times the padded product. |
| QuantRateRestoreBase, QuantRateRestore, QuantRateQuiet | Retain both angular differences when the later point stays and the earlier point is neither severe nor far. This avoids paying the full reference deficit on all changed pairs. |
| QuantRateExteriorDriftSum, QuantRateRadial, QuantRateDeficit | Cancellation of the height and radial first variations and control of the reference deficits. |
| QuantRateEdges, QuantRateExteriorJac, QuantRateAbsorb | Control of changed later pairs and the Jacobian, then restoration of all factors with the exterior savings. |
| QuantRateConclusion | At the fixed radius 10^15, fitted_suppression proves the exp(-8 U) comparison. equation29_uniform supplies the central slices and the almost-everywhere exterior bound with exp(-7 U) at one scalar. uniform_contour and padded_estimates are closed proofs. |
| OutsidePadded, OutsideTransfer, IteratedCriterion, QuantRateCount | Integration, the two-coefficient comparison, negativity in the selected window and the explicit count. |

The proof builds Spin.SeriesJet directly and proves the actual padded expansion in Solution.expanded. It uses a signed comparison of changed angular terms. The earlier alternative requirements Spin.AnalyticJet, Saved.Expansion and PreparedColumn.Remaining are not inputs to the final theorem.

## Manuscript and integrity

The manuscript is main.pdf. Its self-contained source is main.tex. Compile with Tectonic or a LaTeX distribution containing the listed standard packages. SHA256SUMS covers all other archive entries. The audit records local Lean verification. Independent review of both the statement and the separate all-degree argument is invited.
