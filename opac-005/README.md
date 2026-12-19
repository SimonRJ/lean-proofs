# OPAC-005: BG-rank-refined five-core crank positivity

A complete Lean 4 / Mathlib formalisation of OPAC-005 (Stanton's
rank/crank problem), following the proof of Huan Xiong,
*Sharp Euler-factor positivity for the BG-rank-refined five-core crank*,
arXiv:2610.28186, §§2–4 (the `M = 8` route). Only §§2–4 are needed for
the statement below; the sharp nine-factor results of §§5–6 are not
formalised.

Formalised by Muse (Meta) for Simon Watts. The formalisation is de
novo: no external formalisation code was copied or built.

## Statement

For a partition `λ ⊢ 5n + 4`, let `BG(λ)` be its BG-rank (the
checkerboard sum `Σ_{(i,j) ∈ λ} (-1)^{i+j}` over 0-indexed cells) and
let `cc(λ) = 1 + 2(R₀ - R₄) + R₁ - R₃` be the five-core crank, where
`R_r` counts cells of `λ` with content `col - row ≡ r (mod 5)`. Let

```
K_{n,j}(z) = Σ_{λ ⊢ 5n+4, BG(λ) = j} z^{cc(λ)},    [5]_z = 1 + z + z² + z³ + z⁴.
```

The headline theorems (`Opac005/Main.lean`) are:

```lean
theorem opac005_fixed_bg_rank (n : ℕ) (j : ℤ) :
    ∃ H : LaurentPolynomial ℤ,
      fiveCyclotomic * H = crankPoly n j ∧ IsNonnegLaurent H

theorem opac005_unrestricted (n : ℕ) :
    ∃ H : LaurentPolynomial ℤ,
      fiveCyclotomic * H
        = ∑ p : Nat.Partition (5 * n + 4),
            LaurentPolynomial.T (partCrank p)
        ∧ IsNonnegLaurent H
```

i.e. for every `n` and every fixed BG-rank `j`, `[5]_z` divides
`K_{n,j}` in `ℤ[z, z⁻¹]` with a coefficientwise nonnegative quotient,
and likewise for the unrestricted crank polynomial (summed over `j`).

### Statement fidelity

- `bgRank`, `contentCount`, `fiveCoreCrank`, `partBgRank`, `partCrank`,
  `crankPoly`, `fiveCyclotomic` and `IsNonnegLaurent` are defined in
  `Opac005/Basic.lean` exactly as above: BG-rank is the checkerboard
  sum with `+1` at the corner cell, and the crank is the prescribed
  integer lift `1 + 2(R₀ - R₄) + R₁ - R₃` (not merely a residue class
  mod 5). The exact lift matters for the statement.
- `IsNonnegLaurent H` means `∀ k, 0 ≤ H.coeff k`.
- The fixed-BG-rank statement is the full assertion; the unrestricted
  corollary is derived by summing the quotients over the finitely many
  possible BG-ranks `|j| ≤ 5n + 4`.

## Proof outline

All steps are coefficientwise; no analytic generating-function
manipulation is used.

1. **Beta sets and runners** (`Beta.lean`, `Diagram.lean`,
   `RunnerStats.lean`). Young diagrams are identified with charge-zero
   beta sets (Maya diagrams). Size, BG-rank and crank are additive
   functionals of the beta set, and each decomposes over the `t`-runner
   (core–quotient) decomposition. For `t = 5` this gives the lattice
   parametrisation: runner charges `s(x)` for `x ∈ ℤ⁵`, `Σxᵢ = 1`, with
   core size `5Q(x) - 1`, crank `cc(x) = x₁ + 2x₂ + 3x₃ + 4x₄`, signs
   `ε_r = (-1)^{s_r + r}` and BG constant `C(x) = k/2 - 1`
   (`Lattice.lean`). For `t = 2`, a quotient diagram `μ` satisfies
   `BG(μ) = a` and `|μ| = 2a² - a + 2(|ν₀| + |ν₁|)`.
2. **Counting** (`Counting.lean`). Hence the coefficient of `z^c` in
   `K_{n,j}` is a lattice sum of coefficients `wCoeff 10 x (n+1-Q(x)) j`
   of `W_x / D(q)^{10}`, where `W_x = u^{C(x)} ∏_r Θ_{ε_r}`,
   `Θ_σ = Σ_a u^a q^{2a²-σa}` and `D(q) = ∏_{d≥1} (1 - q^{2d})`
   (`Series.lean`, `Coeff.lean`).
3. **Theta kernel** (`Kernel.lean`). The paired differences
   `(1 - q^t) Θ_σ Θ_τ / D²` (even `t ≥ 0`),
   `(Θ₊² - q^t u Θ₋²) / D²` and `(u Θ₋² - q^t Θ₊²) / D²` (odd `t > 0`)
   are coefficientwise nonnegative. This uses monotonicity and
   convexity (second differences) of the coloured partition counts
   `partCoeff 2`, i.e. of the coefficients of `D^{-2}`.
4. **Involution pairing** (`Coeff.lean`, `Main.lean`). With
   `P_t(z) = (1 - z^{5t}) / (1 - z^5)` and
   `L(x) = 1 + x₁ + 2x₂ + 3x₃ - x₄`, the lattice sum
   `S = Σ_x P_{x₄}(z) z^{L(x)} q^{Q(x)} W_x / D²` is coefficientwise
   nonnegative: the involution `ι(x) = (x₀, x₁+t, x₂+t, x₃, -t)`,
   `t = x₄`, pairs each `x` with `x₄ > 0` against `ιx`, and the paired
   difference is nonnegative by the theta kernel (the signs `ε₁, ε₃`
   flip exactly when `t` is odd, in which case `ε₁ = ε₃`).
5. **Rotation identity** (`Main.lean`). `[5]_z S` equals the crank
   lattice sum `Σ_x z^{cc(x)} q^{Q(x)} W_x / D²`: comparing
   coefficients of `z^c` and `z^{c-1}` reduces to the rotation
   `ρ(x) = (x₁, x₂, x₃, x₄, x₀)`, which preserves `Q`, `k`, `C` and
   satisfies `L(ρx) = cc(x)`, plus vanishing for `c ≪ 0`.
6. **Assembly** (`Main.lean`). Convolving `S` with `D(q)^{-8}`, whose
   coefficients are nonnegative, gives `H_{n,j}` with
   `[5]_z H_{n,j} = K_{n,j}` (the eight-factor expansion
   `Ψ/[5]_z = D^{-8} · (D^8 Ψ/[5]_z)` of Xiong §2).

## Verification

- Lean / Mathlib `v4.37.1` (`lean-toolchain`, `lakefile.toml`).
- Clean build from a deleted `.lake/build`: `lake build` succeeds.
- No `sorry`, `admit`, `native_decide` or custom axioms in the
  development.
- `AxiomCheck.lean` prints the axioms of both headline theorems;
  only the standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`) occur. Check with `lake env lean AxiomCheck.lean`.

## Licence

MIT; see `LICENSE`. Copyright (c) 2026 Simon Watts.
