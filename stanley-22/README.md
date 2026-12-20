# Two negative Schur coefficients for claw-free graphs

Part of [Simon Watts’s programme in algebraic combinatorics](https://simonrj.github.io/problems/). This project formalises **two published counterexamples** to [Richard Stanley’s Problem 22](https://math.mit.edu/~rstan/papers/problems.pdf) in Lean 4.19.0.

[Illustrated note](paper/main.pdf) · [Film and interactive example](https://simonrj.github.io/problems/stanley-22.html) · [Lean theorem](lean/Stable.lean) · [Verification log](lean/kernel-replay.txt) · [Independent Python check](checks/verify.py)

## Why a count can give a negative number

Every proper colouring contributes a positive monomial. The signs enter when changing from monomials to Schur functions. Multiply the four-variable chromatic symmetric polynomial by the Vandermonde determinant and look for the exponents (6,5,4,3). Only the partition (3,3,3,3) can contribute this term in the Schur expansion.

| Line graph | Proper colourings using four labelled colours | Signed contributions | Schur coefficient |
| --- | ---: | --- | ---: |
| G₁ | 5,376 | 768 − 3 × 320 + 128 | −64 |
| G₂ | 7,680 | 1,056 − 3 × 440 + 176 + 2 × 24 | −40 |

Both graphs are claw-free. A central edge has only two ends, so three other edges meeting it must include two that meet each other. A negative coefficient refutes the proposed Schur positivity. This verification does not test minimality.

## Reproduce the proof

The [Lean toolchain](lean/lean-toolchain) is pinned. The only imports outside this project are from Lean and its standard library. With [elan](https://lean-lang.org/install/) installed, start at the repository root and run the following commands.

```sh
cd lean
lake build
lake env lean -s131072 Build.lean
lake env lean -s131072 --run Replay.lean modules.txt
```

The finite reductions can take several minutes. The stack size in the build and replay commands accommodates the literal enumeration. The compiler may print warnings for the experimental `grind` tactic in Lean 4.19.0. The kernel checks its output. [Axiom checks](lean/axioms.txt) record only standard Lean axioms or subsets of them. The replay checks the safe declarations in the [nine listed modules](lean/modules.txt) against a fresh upstream environment. Compiler-generated partial and unsafe declarations are skipped and counted in the replay report.

## What the Lean statement means

- [Colourings](lean/Colourings.lean) defines simple adjacency on pair-labelled vertices, forbids induced claws and proves the proper colouring list complete and duplicate-free.
- [Schur](lean/Schur.lean) and [Permutations](lean/Permutations.lean) prove the coefficient test and check the 24-term expansion against all signed permutations of four columns.
- [Count](lean/Count.lean) and [Totals](lean/Totals.lean) evaluate the two colouring totals. [Stanley22](lean/Stanley22.lean) and [Second](lean/Second.lean) evaluate the signed coefficients using `decide +kernel`.
- [Stable](lean/Stable.lean) defines Schur positivity by requiring a common nonnegative integral expansion on every finite alphabet, using the bialternant formula. The theorem `Stanley22.full_implies_four` specialises this definition to four variables. The final theorems are `Stanley22.stanley_22` and `Stanley22.disproof`. The definitions are self-contained. No equivalence to a separate Mathlib interface is claimed.

## Cross-checks and materials

From the repository root run `python3 checks/verify.py` for a second enumeration using only the Python standard library. Add `--csv` to reproduce [all 48 signed terms](checks/terms.csv). The first graph is relabelled between the figure and Lean. The correspondence appears on page 4 of the note.

The [LaTeX source](paper/main.tex) includes all diagrams. Compile twice using pdfLaTeX. The [98-second silent film](explainer/explainer.mp4) has a [transcript](explainer/transcript.txt) and [renderer with font licences](explainer/film-source.zip).

## Attribution

The counterexamples were found independently by [Jitendra Prajapati](https://arxiv.org/abs/2607.26364) and by [Jacob P. Matherne and Alejandro H. Morales](https://arxiv.org/abs/2607.21508), Examples 2.1 and 2.2. Please cite those original works for the mathematics.

Simon Watts selected this problem for his programme. OpenAI’s ChatGPT generated this formalisation, verification scripts, illustrated note and film. Independent review of the formal statement and correspondence with the literature is welcome. The [Lean](lean/LICENSE) and [Python verification code](checks/LICENSE) use the MIT licence. The note and explanatory material are © 2026 Simon Watts, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
