module

public import GreeneKleitman.Basic
public import GreeneKleitman.Prelim
public import GreeneKleitman.Inequality
public import GreeneKleitman.Flow
public import GreeneKleitman.Optimality
public import GreeneKleitman.Residual
public import GreeneKleitman.Counting
public import GreeneKleitman.Bridges
public import GreeneKleitman.Step
public import GreeneKleitman.Grid
public import GreeneKleitman.Cor71
public import GreeneKleitman.Trajectory
public import GreeneKleitman.General
public import GreeneKleitman.Main

@[expose] public section

/-!
# OPAC-021/022: generalized Greene–Kleitman duality

A Lean 4 formalisation of Frank Y. Lu, *A Generalization of the
Greene–Kleitman Duality Theorem*, arXiv:2101.11078, resolving
OPAC-022 (Theorem 2.1: the gains of the generalized invariants `A'`
and `D'` are conjugate partitions of `n`) and OPAC-021
(Corollary 7.1: the localized Greene theorem for a permutation, by a
proof avoiding the box–ball system).

The headline theorems are `GreeneKleitman.opac022` and
`GreeneKleitman.opac021`, assembled in `GreeneKleitman.Main`
(also restated there as `lu_theorem_2_1` and `lu_corollary_7_1`),
and `GreeneKleitman.lu_theorem_2_1_general` in
`GreeneKleitman.General`, Lu's theorem in its original generality
(poset on a finite type with bijection `h`).
-/
