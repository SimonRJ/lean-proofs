# OPAC-021: localized Greene theorem in Lean 4

Formalisation of Frank Y. Lu, *A Generalization of the
Greene–Kleitman Duality Theorem*, [arXiv:2101.11078](https://arxiv.org/abs/2101.11078),
Corollary 7.1: for a permutation `σ`, the gains of `A*` (ascent
scores of disjoint subsequences) and `D*` (longest descending
subsequences in consecutive blocks) are conjugate partitions of `n`
(theorem `opac021_localized_greene` in `OPAC021.lean`).

> **Repository structure.** This is a thin repository. The shared
> development proving both OPAC-021 and OPAC-022 (Lu Theorem 2.1)
> lives in [SimonRJ/opac-022](https://github.com/SimonRJ/opac-022),
> which this project depends on via Lake; see that repository's
> README for statement fidelity, the proof outline, and repairs to
> gaps in Lu's paper. Proof code lives in exactly one place.

**Status: fully Lean-verified (2026-12-19)** on Lean/Mathlib
v4.37.1: clean build, no `sorry`/`admit`/`native_decide`, and
`opac021_localized_greene` depends only on the standard axioms
`propext`, `Classical.choice`, `Quot.sound` (see `AxiomCheck.lean`).

OPAC-021 originally asked for a *direct* proof avoiding the
box–ball system. That is a proof-route property, not part of the
proposition: the formalised proof follows Lu's combinatorial
min-cost-flow argument and uses no box–ball dynamics.

Formalisation written by Muse (Meta) for Simon Watts's problem
programme, December 2026. Independent review is welcome.
