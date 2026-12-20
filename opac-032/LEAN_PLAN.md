# OPAC-032: a plan for Lean 4 + Mathlib

The computer work gives two kinds of facts that can be turned into Lean proofs without any
new theory: "these two algebras are NOT isomorphic" and "these two algebras ARE isomorphic".
Both reduce to finite polynomial identities, which Lean checks well (`ring`,
`linear_combination`, `decide`).  General theorems (Nenashev's conjecture itself) need
commutative algebra that Mathlib only partly has, so they come last.

## Stage 0: definitions (small, do first)
* Multigraph on `Fin (n+1)` as a `List (Fin (n+1) × Fin (n+1))` (repeats allowed, no loops).
* `cutSize G I` for `I : Finset (Fin n)` (vertex 0 is the root, never in `I`).
* `zonoIdeal G k : Ideal (MvPolynomial (Fin n) ℚ)` spanned by
  `(∑ i ∈ I, X i) ^ (cutSize G I + k)` over nonempty `I`.
* `zonoAlg G k := MvPolynomial (Fin n) ℚ ⧸ zonoIdeal G k`.
* A graded isomorphism given by a matrix `φ : Matrix (Fin n) (Fin n) ℚ` acting by `MvPolynomial.aeval`.

## Stage 1: isomorphism certificates (easy, mechanical)
For each isomorphism found by the computer (internal case, files `data/internal_isos.json`):
1. Show `φ(J_A) ≤ J_B`: for every generator `g` of `J_A`, Python prints polynomials
   `c_j` with `φ(g) = ∑ c_j * h_j` (the `h_j` generators of `J_B`); Lean checks each line with
   `linear_combination`.
2. Show `φ⁻¹(J_B) ≤ J_A` the same way.  Then `φ` induces an isomorphism of quotients
   (`Ideal.quotientEquiv`), with no dimension counting needed.
First target: the two 7-vertex simple graphs (two "diamonds" joined in a ring, versus two K4's
sharing a vertex) whose internal algebras are isomorphic.

## Stage 2: non-isomorphism certificates (medium)
For the hardest central pair (classes 756 and 764, `src/certificate_756_764.py`):
1. Membership facts `x2^a x5^b ∈ J_A` (a+b = 4): `linear_combination` certificates.
2. Non-membership `x4^2 x5^2 ∉ J_B`: exhibit a linear functional on degree-4 polynomials that
   kills every degree-4 element of `J_B` but not `x4^2 x5^2` (a finite check with `decide`/`norm_num`).
3. The cube-zero cone is "a line plus two points": prove it with Nullstellensatz-style
   certificates (each coordinate condition is shown to follow from `l^3 ∈ J` by explicit
   polynomial identities).  This is the longest part but still finite.
4. Glue: a graded isomorphism maps the cone to the cone, hence the two isolated points to the
   two isolated points, hence their joining line to the joining line, contradicting 1 and 2.

## Stage 3: general lemmas (harder)
* Bridges: a cut of size 1 gives a linear generator, and the central algebra of `G` equals that
  of `G` with the bridge contracted (the easy half of Nenashev's statement).
* Blocks: the algebra of a graph with a cut vertex is the tensor product of the block algebras.
* Internal case, series edges: contracting one edge of a 2-edge cut does not change the
  internal algebra (the computer says this always holds on our data; a proof would be new).

## Toolchain note
Our earlier projects used Lean 4.19.0 with Mathlib v4.19.0; the Mathlib cache server is blocked
in this sandbox, so building Mathlib from source takes about two hours here.
