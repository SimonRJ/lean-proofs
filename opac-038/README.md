# A disproof of OPAC-038 by blocks of equal parts

**Simon Watts** · 15 December 2026  
[Read the paper](paper/main.pdf) · [Slides](explainer/slides.pdf) · [Silent film](explainer/explainer.mp4) · [Interactive guide](https://simonrj.github.io/#guide-038) · [Lean verification](lean/README.md)

## Can another row beat the sign row?

Think of all the ways to shuffle a set of objects. Group the shuffles by their cycle structure. Each group gets one column in a character table. Count each column once, whatever the number of shuffles it represents.

[Sam Hopkins’s OPAC-038](https://realopacblog.wordpress.com/2025/05/02/maximizing-negative-entries-in-symmetric-group-character-tables/) asks whether, once the set is large enough, the sign row always has the most negative entries. Sign is negative in at most half the columns.

Theorem A gives a different irreducible row that is negative in **at least 53.4% of all columns** for arbitrarily large degrees. Its partition has repeated blocks of equal parts and a final singleton. Every proposed cutoff has a counterexample at or beyond it.

## What is verified?

| Result | Evidence |
| --- | --- |
| Strict victory and the negation of eventual sign maximality | [OPAC038.disproof and OPAC038.unbounded_irreducible](lean/Proof/QuantRateConclusion.lean) |
| At least 53.4% negative for arbitrarily large degrees | [OPAC038.unbounded_margin](lean/Proof/QuantRateCount.lean) |
| Miller’s nonzero fraction and the parity comparison | Paper deductions from Theorem A on page 2 |
| Stronger all-degree consequences | Conditional on Proposition 2, outside the archived formal proof |

The two declarations expressed entirely in standard Lean and Mathlib symbols are `OPAC038.unbounded_irreducible` and `OPAC038.unbounded_margin`. The recorded axiom checks list only `propext`, `Classical.choice` and `Quot.sound`.

## Replay the proof

Install [Lean using elan](https://lean-lang.org/install/) and Git. The toolchain and manifest inside `lean/` pin Lean 4.19.0 and its dependencies. Run from the repository root.

```sh
cd lean
lake exe cache get
lake build
lake env lean CheckDecay.lean
lake env lean ScanDecay.lean
lake env lean --run CheckReplay.lean modules.txt
```

The [recorded run](lean/kernel-replay.txt) lists 545 modules, 10,772 safe declarations and 8,290 theorem entries. It skipped 1,738 partial or unsafe declarations. See the [type checks](lean/types.txt), [scan](lean/scan.txt) and [original file manifest](lean/SHA256SUMS). The original verification package retains its own manuscript copy and checksums. Use [paper/main.pdf](paper/main.pdf) when citing the paper.

## Read, present or reproduce

- [Paper source](paper/main.tex) and [slide source](explainer/slides.tex) are self-contained. Run pdfLaTeX twice in the respective directory.
- The 76-second visual explanation includes a [transcript and diagram descriptions](explainer/transcript.txt). The [renderer](explainer/render.py) documents its Python, Pillow and FFmpeg requirements.
- [CITATION.cff](CITATION.cff) describes the software. Cite the paper and media separately when using those works.

## Provenance and permissions

Simon Watts selected the problem, conducted and directed the research, and verified the work. He used OpenAI’s ChatGPT to generate and refine the mathematical constructions, proofs, Lean source, manuscript and explanatory materials. Independent human review is welcome, particularly of the formal statement and the separate all-degree argument.

The Lean code uses the MIT licence. The manuscript and explainers use CC BY 4.0. See [rights and attribution](RIGHTS.md).
