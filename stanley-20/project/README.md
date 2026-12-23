# Stanley's Problem 20 in Lean 4: a ten-element counterexample to the poset conjecture

Stanley asked whether, for every labelled poset P on {1,…,p}, the descent
polynomial W(P,t) = Σ t^des(w), summed over the linear extensions w of P,
has only real zeros (the Neggers–Stanley or poset conjecture). Petter
Brändén found the first counterexamples (arXiv math/0408312). John
Stembridge found the smallest ones, on 10 elements (Trans. AMS 359 (2007),
1115–1128; data at https://websites.umich.edu/~jrs/data/pocon/). Please cite
those works for the mathematics.

This project checks one of Stembridge's ten-element examples in Lean 4.19.0
with Mathlib. The example is Family #1, class #1 of his data, relabelled so
that the vertices are their own labels.

## The poset

Cover pairs (a, b) meaning a ≺ b:

    (6,5) (10,6) (9,8) (3,9) (1,4) (4,3) (5,7) (4,5) (6,8) (9,7)
    (2,3) (2,10) (1,10) (10,9)

It has 113 linear extensions and

    W(P,t) = t² + 14t³ + 46t⁴ + 41t⁵ + 11t⁶.

Stembridge's tables use t^(1+des), so they show this polynomial times t.

## How the proof works

1. `W` is defined straight from the definition: a sum of t^des over every
   ordering of 1,…,10 that puts a before b for each cover pair.
2. `mem_lin` proves that a short recursive enumerator lists exactly those
   orderings. Lean's kernel then evaluates the enumerator (113 orderings
   instead of 10! = 3,628,800) and confirms the coefficients.
3. `lag_nonneg` proves the Laguerre inequality f′(x)² − f(x)f″(x) ≥ 0 for
   every real x whenever f is a real constant times a product of real linear
   factors.
4. `lag_negative` shows that the inequality fails for W at x = −42/25 (the
   value is about −181), so W cannot have only real zeros.

The final theorems are `Stanley20.counterexample` and `Stanley20.disproof`.
`RealRooted f` means f = a·Π(X − rᵢ) with real a and rᵢ. For a nonzero
real polynomial this is the same as having only real zeros.

## Reproduce

With elan installed:

```sh
lake exe cache get
lake build
```

The build ends by printing that `Stanley20.disproof` depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Attribution

Formalisation written by Claude (Anthropic) for Simon Watts's problem
programme, December 2026. Independent review is welcome.
