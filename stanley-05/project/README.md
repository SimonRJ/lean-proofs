# Stanley's Problem 5 in Lean 4: a 2-fold acyclic complex with no rank-two partition

Stanley's Problem 5 (Kalai's conjecture for k = 2) asks whether every 2-fold
acyclic simplicial complex can be partitioned into Boolean intervals [Fᵢ, Gᵢ]
of rank two whose lower ends Fᵢ form a subcomplex. A complex is 2-fold acyclic
when it and the link of every vertex have vanishing reduced homology.

Joseph Doolittle and Bennet Goeckner answered no ("Partitionability and
acyclicity of simplicial complexes", arXiv 1811.08518). Their smallest example,
Ω₃, glues three copies of a 3-dimensional complex Δ along a 3-ball Γ. It has 20
vertices and 99 facets. In the paper, the failure for Ω₃ was checked by a linear
program. Please cite their work for the mathematics.

This project proves, in Lean 4.19.0 with Mathlib, that Ω₃ is a counterexample.

## What is proved

* `Stanley05.omega_two_fold K`: Ω₃ is 2-fold acyclic over **every** commutative
  ring `K`, including ℤ and every field.
* `Stanley05.no_rank_two_partition`: the faces of Ω₃ have no partition into
  rank-two Boolean intervals at all, whether or not the lower ends form a
  subcomplex.
* `Stanley05.disproof K`: `¬ Problem5 K` for every commutative ring `K`.

The definitions are in `Stanley05/Core.lean`. Faces are finite sets of
vertices, and the chain complex is the augmented simplicial chain complex with
the usual signs. `Acyclic` says every cycle is a boundary.

## How the proof works

1. **Acyclicity by collapsing.** `acyclic_step` proves that one elementary
   collapse (remove a free face σ together with the only face τ containing
   it) preserves acyclicity over any commutative ring. Ω₃ and each of its 20
   vertex links collapse to nothing. Lean checks the 236 steps for Ω₃ and 717
   steps for the links, in chunks of 15 with the face list written out at the
   end of each chunk.
2. **No partition, by weights.** Each of the 472 faces gets weight +1 or −1.
   Every rank-two interval [F, G] has total weight at least 0, but all faces
   together weigh −2. Summing over the intervals of a partition would give a
   number that is both at least 0 and equal to −2. This is a Farkas certificate
   for the linear-programming relaxation, so even fractional partitions are
   ruled out.

Computation runs on sorted lists of natural numbers. The lemmas
`facesCheck_sound` and `acyclic_of_validTo` connect the list checks to the
statements about finite sets.

## Vertex labels

The vertices A–H of Γ are 0–7. Copy c ∈ {0, 1, 2} of Δ adds the vertices I, J,
K, L as 8 + c, 11 + c, 14 + c and 17 + c.

## Reproduce

With elan installed:

```sh
lake exe cache get
lake build
```

The kernel checks take several minutes. The build ends by printing that
`Stanley05.disproof` depends only on `propext`, `Classical.choice` and
`Quot.sound`.

## Attribution

Formalisation written by Claude (Anthropic) for Simon Watts's problem
programme, December 2026. Independent review is welcome.
