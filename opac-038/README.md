# A disproof of OPAC-038 by blocks of equal parts

**Simon Watts** · 15 December 2026  
[Read the paper](paper/main.pdf) · [Slides](explainer/slides.pdf) · [Silent film](explainer/explainer.mp4) · [Interactive guide](https://simonrj.github.io/#guide-038) · [Lean verification](lean/README.md)

**Cite the preprint** · Simon Watts (2026). *A disproof of OPAC-038 by blocks of equal parts*. Version 1.0.0. Zenodo. [10.5281/zenodo.25224583](https://doi.org/10.5281/zenodo.25224583)

The [archived release](https://zenodo.org/records/25224583) includes the paper, LaTeX source, Lean project, verification logs, slides and film. Use the [all-versions DOI](https://doi.org/10.5281/zenodo.25224582) to follow the work across editions.

## Can another row beat the sign row?

Think of all the ways to shuffle a set of objects. Group the shuffles by their cycle structure. Each group gets one column in a character table. Count each column once, whatever the number of shuffles it represents.

[Sam Hopkins’s OPAC-038](https://realopacblog.wordpress.com/2025/05/02/maximizing-negative-entries-in-symmetric-group-character-tables/) asks whether, once the set is large enough, the sign row always has the most negative entries. Sign is negative in at most half the columns.

Theorem A gives a competing irreducible row with **at least 55.9% negative entries for every sufficiently large degree**. Its partition has repeated blocks and a final singleton. The limiting negative fraction is 1 − exp(−16π/(25√6)), approximately 55.99346%. The fraction of zeros tends to zero.

## What is verified?

| Result | Formal source |
| --- | --- |
| One family with length asymptotic to (4/5)n^(1/4), both negative fractions approaching the stated limit and a vanishing zero fraction | [AllDegrees.lean](lean/Proof/AllDegrees.lean) |
| Strict victories over sign by more than 5.9 percentage points with and without zeros, plus the nonlinear parity inequality | [AllCorollaries.lean](lean/Proof/AllCorollaries.lean) |
| Limiting statements in standard representation-theoretic terms | [AllTraceLimits.lean](lean/Proof/AllTraceLimits.lean) |
| Conditional implication giving both 1 − 1/e lower bounds, assuming the full-parameter comparison | [AllParameters.lean](lean/Proof/AllParameters.lean) |

The 55.9% bound does not require the full-parameter estimate in Proposition 2. Identifying a maximising row in Miller’s question remains open. The [audit](AUDIT.txt) includes 43 axiom reports, each listing only `propext`, `Classical.choice` and `Quot.sound`.

## Replay the proof

Install [Lean using elan](https://lean-lang.org/install/) and Git. The toolchain and manifest inside `lean/` pin Lean 4.19.0 and its dependencies. Run from the repository root.

```sh
cd lean
lake exe cache get
lake build
lake env lean CheckAll.lean
lake env lean ScanAll.lean
lake env lean --run CheckReplay.lean modules.txt
```

The [recorded run](lean/kernel-replay.txt) lists 726 modules, 17,574 safe declarations and 13,664 theorem entries. It skipped 2,226 partial or unsafe declarations. See the [type checks](lean/types.txt), [scan](lean/scan.txt) and [original file manifest](lean/SHA256SUMS). The verification package includes the same paper and LaTeX source as the paper directory. The checksums cover every file in the Lean supplement except its manifest. Use [paper/main.pdf](paper/main.pdf) when citing the paper.

## Read, present or reproduce

- [Paper source](paper/main.tex) and [slide source](explainer/slides.tex) are self-contained. Run pdfLaTeX twice in the respective directory.
- The 76-second visual explanation includes a [transcript and diagram descriptions](explainer/transcript.txt). The [renderer](explainer/render.py) documents its Python, Pillow and FFmpeg requirements.
- The [release metadata](.zenodo.json) describes the preprint and its accompanying files. [CITATION.cff](CITATION.cff) describes the Lean software. The top-level manifest contains SHA-256 hashes for the files in this edition.

## Provenance and permissions

Simon Watts selected the problem, conducted and directed the research, and verified the work. He used OpenAI’s ChatGPT to generate and refine the mathematical constructions, proofs, Lean source, manuscript and explanatory materials. Independent human review is welcome, particularly of the formal statement and the separate all-degree argument.

The Lean code uses the MIT licence. The manuscript and explainers use CC BY 4.0. See [rights and attribution](RIGHTS.md).
