# OPAC-035 · Are Banff quivers in class P?

Lean 4 formalisation of Ervin and Jackson’s result that every nonempty Banff quiver belongs to class P.

Formalisation of Ervin–Jackson, *Answering two OPAC problems involving Banff
quivers*, Algebraic Combinatorics 7 (2024), 853–860
([arXiv:2305.17194](https://arxiv.org/abs/2305.17194),
[doi:10.5802/alco.352](https://doi.org/10.5802/alco.352)), answering
Bucher–Machacek's OPAC-035
([OPAC blog post](https://realopacblog.wordpress.com/2021/01/10/banff-louise-and-class-p-quivers/)).

**Status: fully Lean-verified (2026-12-18).** The theorem is
`opac035_banff_subset_classP` in `OPAC035.lean`: every nonempty Banff quiver
is in class `P` (Ervin–Jackson Corollary 3.4). Nonemptiness is explicit: the
empty quiver is Banff (acyclic) but `P` is built from the one-vertex quiver
by mutation and triangular extension, so the empty quiver is not in `P`. The
literature implicitly takes quivers to have `n ≥ 1` vertices.

## Where the proof lives

The shared Banff development (about 1,300 lines) proves both OPAC-034 and
OPAC-035, and lives in exactly one place:
the sibling folder [opac-034](../opac-034). This folder
depends on it via Lake and re-exports the OPAC-035 theorem, so the two
projects cannot drift apart. See the opac-034 README for statement
fidelity, definitions and the proof outline.

`#print axioms` (see `AxiomCheck.lean`) shows the theorem depends only on
the standard axioms:

```
'opac035_banff_subset_classP' depends on axioms: [propext, Classical.choice, Quot.sound]
```

There is no `sorry`/`admit`/`native_decide` or custom axiom in the
development. Toolchain: Lean 4.37.0, Mathlib v4.37.0 (latest stable,
2026-12-15); first verified 2026-12-18 on Lean/Mathlib v4.19.0 and
re-verified the same day on v4.37.0.

## Building

```
lake exe cache get Mathlib.Tactic Mathlib.Order.Extension.Linear
lake build
lake env lean AxiomCheck.lean   # axiom check
```

Note: this project uses the sibling folder `../opac-034` as a Lake path
dependency, so build it from a full checkout of SimonRJ/lean-proofs.

## Attribution

Formalisation written by Muse (Meta) for Simon Watts's problem
programme, December 2026, formalising Ervin–Jackson's published proof;
please cite their paper for the mathematics. Independent review is welcome,
particularly of the formal statement. The Lean code is available under the
[MIT licence](LICENSE).
